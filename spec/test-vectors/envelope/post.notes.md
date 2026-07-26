# `post` envelope vector (v2)

A v2 sealed-sender envelope carrying a `Post` payload.

Inputs:
- `sender_signing_seed.hex` — 32-byte Ed25519 seed for the sender's identity key.
- `credential_signing_seed.hex` — 32-byte Ed25519 seed for credential-svc's well-known signing key.
- `sender_cert.cbor` — shared across all three vectors; the same cert is used to sign `post`, `ack`, and `consent_update`.

Files:
- `post.payload.cbor` — CBOR encoding of the bare `Payload::Post`.
- `post.inner.cbor` — CBOR encoding of `InnerPayload` (sender_cert + sender_mac + payload).
- `post.envelope.cbor` — CBOR encoding of the outer `Envelope`. Its `sealed_payload` field is the bytes of `post.inner.cbor` verbatim (libsignal sealing is NOT applied — vectors stay deterministic; see `examples/gen_vectors.rs`).

Outer envelope:
- `version`: 2
- `envelope_id`: 16 × 0x11
- `to`: 32 × 0x42
- `type_tag`: `"post"`
- `created_at`: 1_731_700_000
- `ttl_secs`: 86_400
- `cert_id`: 16 × 0xc0
- `rate_limit_token`: scheme 2 (lattice VOPRF), nonce 32×0xa1, token 32×0xa2, key_id 8×0xa3 — CBOR framing fixture only, NOT a crypto KAT

`SenderCert`:
- `cert_id`: 16 × 0xc0
- `sender_pubkey`: derived from `sender_signing_seed.hex`
- `user_id_hash`: 32 × 0x77
- `issued_at`: 1_731_699_900
- `expires_at`: 1_731_786_300 (24h after issued)
- `credential_svc_sig`: Ed25519 over the cert preimage with `credential_signing_seed.hex`

`Post`:
- `content`: `"got married 🎉"`
- `media`: one `MediaRef` (`blob_abc`, `image/jpeg`, 2_341_000 bytes, sha256 = 32 × 0xab, blob_key = 32 × 0xcc, blob_nonce = 12 × 0xdd)
- `topic_tags`: `["wedding", "life-event"]`
- `posted_at`: 1_731_700_000

Conformance: decode `post.envelope.cbor`, decode `sealed_payload` as `InnerPayload`, verify `credential_svc_sig` against the credential-svc pubkey, verify `sender_mac` (HMAC-SHA256 under `channel_key.hex`) over the v4 inner-MAC preimage, and check `payload.tag() == TypeTag::Post`.
