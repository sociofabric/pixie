# `call_end` envelope vector (v2)

Terminates the call; same `call_id` 16 × 0xca.

Files: `call_end.payload.cbor`, `call_end.inner.cbor`, `call_end.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0x88, `type_tag` `"call_end"`, `created_at` 1_731_700_420, `ttl_secs` 120.

`CallEnd`:
- `call_id`: 16 × 0xca
- `reason`: `hangup`
- `ended_at`: 1_731_700_420

Conformance: `payload.tag() == TypeTag::CallEnd`; `reason == CallEndReason::Hangup`.
