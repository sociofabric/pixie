# `group_message` envelope vector (v2)

A v2 sealed-sender envelope carrying a group `Message` — i.e. a `Message`
with `group_id` set. Exercises the sealed group thread key; the 1:1
`message` vector covers the `group_id`-absent case.

Files: `group_message.payload.cbor`, `group_message.inner.cbor`, `group_message.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0x99, `type_tag` `"message"`, `created_at` 1_731_700_500, `ttl_secs` 86_400.

`Message`:
- `group_id`: 16 × 0x6e (sealed in the payload — the relay never sees it; group sends fan out client-side as N pairwise envelopes)
- `body`: `"dinner at 7 work for everyone?"`
- `attachments`: none
- `posted_at`: 1_731_700_500

Conformance: `payload.tag() == TypeTag::Message`; `group_id == Some(16 × 0x6e)`. Note the type_tag is `"message"` (a group message is a `Message`, not a distinct type).
