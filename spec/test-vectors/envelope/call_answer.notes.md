# `call_answer` envelope vector (v2)

Answer to the `call_offer` vector; same `call_id` 16 × 0xca.

Files: `call_answer.payload.cbor`, `call_answer.inner.cbor`, `call_answer.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0x66, `type_tag` `"call_answer"`, `created_at` 1_731_700_305, `ttl_secs` 120.

`CallAnswer`:
- `call_id`: 16 × 0xca
- `sdp`: a minimal audio SDP answer (`a=setup:active`)
- `answered_at`: 1_731_700_305

Conformance: `payload.tag() == TypeTag::CallAnswer`; `call_id == 16 × 0xca`.
