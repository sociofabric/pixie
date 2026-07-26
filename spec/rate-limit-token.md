# Rate-Limit Token (Phase 2+)

Single-use, unlinkable redeemable token. The wire mechanism that lets the relay
rate-limit traffic from a registered user without learning *which* user — the
second half of the sealed-sender anonymity boundary.

- **credential-svc** issues tokens in batches against an authenticated session.
  Issuance is **free** (messaging is not entitlement-gated from Phase 3); the
  only limit is a per-user, per-class **hourly budget**, and issuance is the
  sole sender-side rate-limit signal in the system.
- **relay-svc** redeems one token per envelope at ingress. It verifies the token
  and marks it spent (double-spend ledger), learning only "*some* registered
  user paid one token of this class."

credential-svc cannot link a token it issued to a token relay-svc redeems.
That unlinkability is **computational, under Ring-LWE** — it holds against a
quantum adversary but *not* against an unbounded one.

Two honest limits on that claim. First, unlinkability at the token layer does
not make the *system* unlinkable: the relay-visible `cert_id` pseudonym and
network-level timing are stronger correlation handles than anything the token
gives up, and neither is closed here. Second, the issuance path currently
exchanges **no proof** — the client does not pin the issuer key (see the note
under "Issuance" below), so a malicious issuer could tag a batch under a swapped
key. That is a known open gap, not a solved problem.

> **Doc status:** rewritten 2026-07-25 for **scheme 2**, the post-quantum
> lattice VOPRF (`pixie-oprf`). Scheme 1 (ristretto255 VOPRF + batched DLEQ) is
> retired and its code deleted (`3c30655d`); the scheme-1 description that used
> to live here has been removed rather than kept as history — `git log` is the
> construction record. Earlier drafts describing a plain OPRF, a 7-day rotation,
> or entitlement-gated issuance were already stale before that.

## Wire format

Inside the envelope (`envelope.cddl`):

```
BlindSigToken = {
  scheme: uint                ; token-scheme tag. 2 = lattice VOPRF (this document)
  bytes: bytes                ; scheme-specific encoding
}
```

The envelope treats the token as opaque so the scheme can evolve without a
`version` bump — which is exactly why scheme 2 shipped without touching
`envelope.cddl`, and how a scheme 3 would. relay-svc rejects unknown tags.

## Scheme 2 — lattice VOPRF (Ring-LWR), oblivious two-round issuance

`TOKEN_SCHEME_LATTICE_VOPRF = 2` (`pixie-proto/src/rate_limit_token.rs:23`).
Same primitive as contact discovery: a Ring-LWR PRF evaluated obliviously so the
issuer never sees the client's input.

```
token = presence_id(s_class, nonce)
      = SHAKE256("pixie-oprf:presence-id:v2" ‖ round_p(hash_to_ring(nonce) · s)[..32])
```
`N = 512`, `q = 2^16`, `p = 2^8` (`pixie-oprf/src/lib.rs:131-191`). The issuer
key `s_class` is a 32-byte seed per (class, epoch); there is no discrete log for
a CRQC to recover.

### Issuance (client ↔ credential-svc)

Two rounds, batched. The oblivious evaluation is the same `disco_client_*` FFI
path discovery uses.

**Round 1 — `POST /v1/rate-limit-tokens/challenge`** (bearer session):

```json
{ "kind": "send", "queries_b64": ["<OprfQuery>", ...] }
```

Each query is a BFV ciphertext of `hash_to_ring(nonce)` under the client's own
ephemeral key, at `M = 4096`, `Q = 2^42` — ~64 KiB per token
(`pixie-oprf/src/he.rs`; parameters and their estimator sign-off in
`protocol/discovery-oprf-params.md`). Max 64 queries per request.

credential-svc checks revocation and the hourly budget, records the count in
`token_issuance_ledger (user_id, hour_bucket, kind, count)`, applies its key
homomorphically, and returns:

```json
{ "key_id_hex": "...", "remaining_budget": 68,
  "sessions": [ { "session_id_hex": "...", "challenge_b64": "..." }, ... ] }
```

**Round 2 — `POST /v1/rate-limit-tokens/respond`** (unauthenticated): the client
returns its OT columns per `session_id`; the server masks the rounding tables and
consumes the session. The 16-byte `session_id` is the capability — the budget was
already spent at round 1. Sessions live 60 s in a process-global map and are
single-use; the KOS consistency check fails closed.

> **No proof is exchanged.** `handlers.rs:351` calls the plain, non-verifiable
> `server.challenge()`. The client does **not** pin the issuer key. The verifiable
> path (`wire::challenge_verifiable_packed` + `disco_client_verify_packed`, a
> ~52 KB packed NIZK against a pinned `Com(s)`) exists and is wired for
> **discovery only** — token keys rotate every 24 h, so there is no stable
> commitment to bake into the client.
>
> The tagging vector this would otherwise leave open is closed elsewhere, by
> [key transparency namespace `K`](key-transparency.md). `key_id` travels in
> cleartext and relay-svc reads it on every message, so an issuer that could
> mint a key for one victim would have a per-user tag the relay could bucket on.
> Namespace K commits the **whole live key set** in the append-only directory;
> the client recomputes the digest of the list it was served and requires it to
> match the value committed at the advertised version, with the version itself
> bound into the lookup and a monotonic floor kept per device. An issuer cannot
> hand one victim a different short list.
>
> What that leaves is per-session rather than per-user: a client does not verify
> that its *own* blind evaluation ran under the committed key. That residual is
> bounded rather than open — relay-svc recomputes `presence_id` under the secret
> it holds for that `key_id`, so a token evaluated under anything else is simply
> refused — which keeps the anonymity set at "everyone issued under this key
> this epoch" rather than something narrower.

**Approval-token path — `POST /v1/approval-tokens/challenge`** (no bearer):
gated instead on a `PhoneOwnershipCert` verified hybrid Ed25519 + ML-DSA-65
against a pinned phone-verify key, fail-closed when unpinned. ≤4 queries per
request, drawn against the shared 100/hour send budget keyed on a UUID derived
from the cert's `phone_id`. Round 2 is the shared endpoint above.

### Storage (client)

The client keeps `(nonce, token, key_id)` in memory only — tokens are **not**
persisted across launches (`CredentialStore.swift`). The BFV key and all OT
randomness live inside the FFI handle and are freed with it; nothing is
serialized. The one on-disk exception is `NSECredentialStash`, which holds up to
64 ack tokens in the shared app group so the notification-service extension can
ack without a session.

### Redemption (client → relay-svc, inside `Envelope.rate_limit_token`)

```
bytes = nonce(32) ‖ token(32) ‖ key_id(8)     ; 72 bytes
```

### Verification (relay-svc)

`admission.rs::admit`:

1. TTL, with one 5-minute bucket of grace for the coarsened `created_at`.
2. Reject `scheme != 2`.
3. Look up the secret by `key_id`; reject past `expires_at + grace`.
4. Recompute `presence_id(PrfKey::from_seed(secret), nonce)` and compare with
   `subtle::ConstantTimeEq`.
5. Ack class: require `wake_class == Ack` and a sealed payload ≤ 4096 bytes.
6. Double-spend: `SETNX tokens:redeemed:<key_id>:<nonce>` + 30 h expiry.
7. CRL check on `cert_id`, rolling back the dedup mark on rejection.

`admit_token_only` serves the discovery-handshake path: same token verification,
no TTL/cert/CRL, and ack-class frames are refused.

## Key schedule (24h epochs + 6h grace)

Per class, credential-svc runs a fresh random key + `key_id` each **24h issuance
epoch** (aligned with the sender-cert TTL). A key stays verifiable for an extra
**6h grace** so tokens minted just before rotation still redeem;
`epoch (24h) + grace (6h) = 30h` = the Redis double-spend TTL, so a key verifies
for *exactly* as long as a spent nonce is remembered (no double-spend gap), and
an abusive or lapsed user's hoarded tokens drain in ≤30h.

- A successor is minted ~1h before the active key expires, so issuance never
  gaps; relay-svc picks up live keys on its next key-dump refresh (300 s).
- Keys past `expires_at + grace` are retired by the background rotation task.
- Three constants move in lockstep if the epoch ever changes: credential-svc
  `OPRF_KEY_EPOCH_HOURS` / `OPRF_REDEMPTION_GRACE_HOURS`, relay-svc
  `OPRF_REDEMPTION_GRACE_SECS`, and the hardcoded 30h Redis TTLs.

Keeping the 24h epoch is a deliberate privacy/abuse trade: a redemption's
anonymity set is "users who minted under this exact key" (per class, per epoch),
so longer epochs give bigger sets — but shorter epochs drain revoked users
faster. Note also that each additional *live* key partitions the set further
(RFC 9576 §6.2), and the send/ack class split doubles the live key count in
exchange for budget isolation — a trade worth revisiting once the distinct-minters
metric exists.

## Metadata hygiene (PQ S6b, §4F)

System-level anonymity is bounded by classical metadata, not by the token
primitive. S6b tightens the on-device and operational surface:

- **Envelope `created_at` bucketing.** Clients coarsen the outer, relay-visible
  `created_at` to the nearest 5 minutes at seal time. relay-svc widens its TTL
  admission window by one bucket to tolerate it (`CREATED_AT_BUCKET_GRACE_SECS`);
  the time a recipient *displays* rides the encrypted inner payload.
- **Refill jitter.** A low pool (watermark 16 of a fixed batch of 32) schedules a
  jittered 0–10 min background mint plus a 50%-probability foreground top-up,
  instead of minting inline on send. An empty pool still forces an inline mint —
  the one remaining path that couples a mint to a send. The batch size is fixed
  deliberately: a variable size would be a per-user fingerprint at credential-svc.
- **Decoy discovery handshakes.** A low-rate (<5/day) stream of token-spending
  cover frames so a relay observer can't read real contact resolutions off
  send-count and timing. Decoys spend a **real** send-class token — otherwise
  they would be distinguishable by token absence.
- **Ledger retention.** credential-svc purges `token_issuance_ledger` and
  `cert_audit_ledger` rows past **30 days** (`retention.rs`). Note
  `cert_audit_ledger` no longer stores a raw `user_id` at all: migration
  `0003_pseudonymize_cert_audit.sql` dropped the column in favour of
  `user_id_hash`, which superseded the earlier "encrypt under a break-glass key"
  plan.

## Budget tuning

- Defaults: **100 send / 1000 ack** tokens per hour per user
  (`CREDENTIAL_HOURLY_TOKEN_BUDGET` / `CREDENTIAL_HOURLY_ACK_TOKEN_BUDGET`).
- Approval-token path: ≤4 queries **per request**, against that same 100/hour
  send budget keyed on the cert's `phone_id` — not a ≤4 lifetime cap.

These are credential-svc policy knobs, not protocol — bumping them is a config
change, not a wire change.

## Why a VOPRF (and not Privacy Pass / BBS+ / a blind signature)

- **A VOPRF is the only shape that fits the budget.** The token is embedded in
  every envelope, not shown at an endpoint, so redemption has a 72-byte budget.
  Every construction offering stronger anonymity properties — pairing dispensers,
  statistically blind lattice signatures, a zkDilithium/STARK show — costs
  kilobytes to megabytes at show time.
- **Lattice, not ristretto.** A lattice VOPRF was initially rejected (multi-MB
  proofs, no standard, and unlinkability was already unconditional under
  ristretto). What changed was proof size: the from-scratch verifiable lattice
  OPRF brought a token to a size the wire tolerates, at which point the
  discrete-log issuer key was the last classical assumption in the token path.
  The trade taken with it: under scheme 1 the blinding scalar was a one-time pad
  in the exponent, so unlinkability was information-theoretic — good against an
  unbounded adversary. Scheme 2 buys post-quantum unforgeability and pays for it
  with unlinkability that is computational under Ring-LWE. For a 30-hour token
  that is the right way round, since a token that outlives its key is worthless
  while a forged one is not.
- **Privacy Pass** is over-spec'd here (challenge tokens + attestation we don't
  need; issuance is already session-authenticated). Its architecture document
  (RFC 9576 §6.2–6.3) is still the right reference for anonymity-set reasoning.
- **BBS+ / ARC** would batch redemption behind pairings — not post-quantum, and
  not worth the complexity for a per-envelope token.

## Test vectors

**None exist for scheme 2.** The envelope vectors embed a fixed
`BlindSigToken::new_lattice(...)` as CBOR framing only — that is not a crypto
KAT. Two things are missing and should be added together:

- A cross-language (Rust + Swift) KAT pinning the scheme-2 derivation: fixed
  seed, fixed nonce, expected `presence_id` and the assembled 72-byte token.
- A hygiene invariant test asserting nonces are 32 OS-random bytes with no
  derivation from device or user state, and that no blinding/BFV state has a
  serialization path. These guard the assumptions the unlinkability argument
  rests on against refactors.
