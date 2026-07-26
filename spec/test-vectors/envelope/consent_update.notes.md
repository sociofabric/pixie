# `consent_update` envelope vector (v2)

A v2 sealed-sender envelope carrying a `ConsentUpdate { action: block }`.

Files: `consent_update.payload.cbor`, `consent_update.inner.cbor`, `consent_update.envelope.cbor`.

Outer envelope:
- `version`: 2
- `envelope_id`: 16 × 0x33
- `to`: 32 × 0x42
- `type_tag`: `"consent_update"`
- `created_at`: 1_731_700_100
- `ttl_secs`: 604_800

`ConsentUpdate`:
- `action`: `block`
- `effective_at`: 1_731_700_100
- `offending_cert_id`: 16 × 0xc0 (the cert_id of the sender being blocked; recipient also forwards this to trust-svc out-of-band)

Conformance: same as `post`, with `payload.tag() == TypeTag::ConsentUpdate` and `offending_cert_id` decoded as 16 × 0xc0.
