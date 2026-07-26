# `reaction` envelope vector (v2)

A v2 sealed-sender envelope carrying a `Reaction` — a ❤️ tapback on the
1:1 `message` vector.

Files: `reaction.payload.cbor`, `reaction.inner.cbor`, `reaction.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0xbb, `type_tag` `"reaction"`, `created_at` 1_731_700_700, `ttl_secs` 86_400.

`Reaction`:
- `target_message_id`: 16 × 0x4d — the `message` vector's stable `message_id` (NOT its envelope_id), so the reaction correlates on every recipient's copy of that message.
- `group_id`: omitted (1:1)
- `emoji`: `"❤️"`
- `removed`: false
- `posted_at`: 1_731_700_700

The reactor is the envelope's `SenderCert.user_id_hash` — one reaction per person per message. Conformance: `payload.tag() == TypeTag::Reaction`; `target_message_id == 16 × 0x4d`; `emoji == "❤️"`; `!removed`.
