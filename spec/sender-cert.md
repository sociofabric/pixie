# Sender Certificate (Phase 2+)

Short-lived, credential-svc-signed binding from a device's libsignal
identity pubkey to its account's `user_id_hash`. Carried **inside** the
sealed payload — visible to the recipient only. The relay never sees it;
it only sees the cert's `cert_id` referenced from the outer envelope.

The sender cert is the wire-side identity primitive in the sealed-sender
model. It replaces the Phase-1 cleartext `from` field at the envelope
layer, and gives the recipient the cryptographic facts it needs to
verify "this envelope was authentically produced by the user behind
this pubkey."

## Wire format

CDDL (also see `envelope.cddl`):

```
SenderCert = {
  cert_id: bytes .size 16
  sender_pubkey: bytes .size 32   ; libsignal identity pubkey
  user_id_hash: bytes .size 32    ; H(user_id || cert_salt)
  issued_at: uint                 ; unix seconds
  expires_at: uint                ; unix seconds (issued_at + ~24h)
  credential_svc_sig: bytes .size 64  ; Ed25519 over the preimage below
  mldsa_sig: bytes .size 3309     ; PQ S4: ML-DSA-65 over the tagged preimage
}
```

### Signature preimage (signed by credential-svc)

Flat byte concatenation, deliberately not CBOR-encoded so verification
is library-independent:

```
  "pixie:sender-cert:v1"          (24 bytes, ASCII)
  || cert_id                          (16 bytes)
  || sender_pubkey                    (32 bytes)
  || user_id_hash                     (32 bytes)
  || issued_at                        (u64 BE, 8 bytes)
  || expires_at                       (u64 BE, 8 bytes)
```

### Hybrid signature (PQ S4, plan §4E)

The cert is dual-signed by ONE logical credential-svc identity with two
keys derived from the same 32-byte seed:

- `credential_svc_sig` — Ed25519 over the preimage above, unchanged.
- `mldsa_sig` — ML-DSA-65 (FIPS 204, **pure** variant, **empty** context)
  over `"pixie:mldsa-hybrid:v1" || <same preimage>`. The ML-DSA
  keypair derives from the Ed25519 seed via
  `xi = SHA-256("pixie:mldsa-seed:v1" || ed_seed)` (KeyGen_internal).

Verification requires **BOTH** signatures to pass against the pinned
hybrid pubkey pair — a missing/invalid either half rejects the cert
(fail-closed, strip-resistant). Cross-language KAT:
`docs/vectors/mldsa65_hybrid_v1.json`.

## `user_id_hash`

Stable, unlinkable identifier for a Pixie account. Computed at
credential-svc as:

```
user_id_hash = SHA256("pixie:user-id-hash:v1\0" || user_id_uuid_bytes)
```

Properties:

- **Stable per-user.** A user that reinstalls under the same passkey gets
  the same `user_id_hash`. This is what makes blocks survive reinstall —
  the recipient keys `BlockedPeer` on `user_id_hash`, not on pubkey.
- **No reversal.** SHA256 over a 128-bit UUID; recipients can recognize
  a known sender but cannot enumerate users.
- **Not used as a routing identifier.** The relay never sees
  `user_id_hash`; it's inside the sealed payload.

The `cert_salt` mentioned in the CDDL comment is folded into the domain
tag above — there is no per-cert salt, on purpose. Per-cert salting
would defeat the survive-reinstall property.

## Issuance

```
POST /v1/sender-cert
Authorization: Bearer <auth-svc session token>
Content-Type: application/cbor

Request:
{
  sender_pubkey: bytes(32)         ; the libsignal identity pubkey to bind
}

Response (200):
{
  cert_id: bytes(16)
  sender_pubkey: bytes(32)
  user_id_hash: bytes(32)
  issued_at: uint
  expires_at: uint                 ; issued_at + 86400 (24h)
  credential_svc_sig: bytes(64)
  mldsa_sig: bytes(3309)           ; PQ S4 hybrid half (hex on the JSON wire)
}

Response (402): subscription lapsed / no active entitlement
Response (403): user_id revoked (see "User-level revocation" below)
```

credential-svc validates:

1. Bearer token → resolves to `user_id` via auth-svc.
2. `sender_pubkey` is registered in identity-svc under `user_id`. (Phase
   2 enforces strict ownership; the Phase-1 pubkey-without-user_id grace
   path is gone.)
3. subscription-svc says `user_id` is entitled.
4. credential-svc's local `user_revocation` table does not have `user_id`
   flagged.

If all pass, credential-svc mints a fresh `cert_id` (random 128-bit),
computes the signature over the preimage, persists
`(cert_id, user_id, sender_pubkey, issued_at, expires_at)` for audit
purposes (NOT for redemption — redemption is anonymous, see
rate-limit-token.md), and returns.

### Rotation cadence

- Cert TTL: 24h.
- Device renews **at the 50% mark** (12h after `issued_at`), not at
  expiry. Drift-tolerant; covers transient credential-svc outages.
- Device caches the active cert in iOS Keychain; on cold start, if the
  cached cert is past its renewal mark or stale, kick a renewal before
  the first send.

### Why short-lived

- **Revocation has a natural ceiling.** A misbehaving cert lands on the
  CRL; the cert expires anyway within ≤24h. The user-level revocation
  flag is the durable signal across cert rotations.
- **Compromise blast radius is bounded.** A stolen device key + a stolen
  cert can impersonate for at most 24h before the cert expires and the
  attacker needs a fresh credential-svc-issued one (which requires the
  passkey-authenticated session).
- **Subscription lapse drains in ≤24h.** Lapse stops minting; existing
  certs expire; outbound stops.

## Recipient verification

After libsignal decrypt yields `InnerPayload`, the recipient:

1. Verifies `credential_svc_sig` against the well-known credential-svc
   Ed25519 pubkey AND `mldsa_sig` against the paired ML-DSA-65 pubkey
   (both halves of the hybrid identity served together via
   `GET /v1/pubkey`; PQ S4 verify-both — either half failing rejects).
2. Checks `now <= expires_at`. Stale certs are rejected even if the
   signature is good.
3. Verifies the sender's `sender_signature` on the inner-payload preimage
   (see `envelope.cddl`) against `sender_pubkey`. This binds the inner
   cert to *this exact outer envelope* — a replay attacker cannot lift a
   valid cert from one envelope and staple it onto another.
4. Checks local `BlockedPeer` table keyed on `user_id_hash`. Reject if
   present.

## User-level revocation (durable)

Independent of the per-cert CRL. credential-svc maintains a
`user_revocation` table keyed on `user_id`. trust-svc populates it when
a user accumulates ≥N CRL-listed certs within a rolling window (N and
window are policy knobs, not protocol).

A revoked user:
- Cannot mint fresh certs (POST /v1/sender-cert returns 403).
- Existing certs continue to function until they expire — there is no
  "revoke active cert" path at the credential-svc layer; that's what
  the per-cert CRL is for.

A user can appeal revocation out-of-band; the appeal path is a product
decision, not a protocol concern.

## Credential-svc signing key

credential-svc holds an Ed25519 signing key for sender-cert issuance.

- **Pinned in the iOS app build.** The recipient verifies cert
  signatures against this pinned pubkey; no out-of-band trust hop.
- **Rotation requires an app release.** Cert signing key rotation is a
  deliberate, app-release-bound event with overlap (both old and new
  pubkeys recognized for a grace period). This is the same trust posture
  as TLS-cert pinning.
- **Stored in an HSM or KMS in prod.** Compromise of this key lets an
  attacker mint arbitrary sender certs and impersonate any user. The
  third-party Phase-2 audit must verify HSM/KMS isolation.

## Test vectors

`test-vectors/sender-cert/` will hold:

- A canonical cert encoding (deterministic CBOR) with a fixed cert_id,
  sender_pubkey, user_id_hash, issued_at, expires_at.
- The corresponding signature preimage bytes (hex).
- A fixed credential-svc signing key (test only) and the resulting
  signature.

This is the same pattern as Phase 1's envelope vectors — cross-language
conformance for the Rust + Swift implementations.
