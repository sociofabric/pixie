# `post_comment` envelope vector (v2, Phase 4)

A `Message` in a **feed post's comment thread** — a conversation whose
`conversation_id == Post.post_id`. Membership in that thread (not a dedicated
field) is what makes it a comment; the poster consolidates by grouping every
message with that `conversation_id` into the post's comment section. There is
NO `post_id` field on `Message`.

Files: `post_comment.payload.cbor`, `post_comment.inner.cbor`, `post_comment.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0xcd, `type_tag` `"message"`, `created_at` 1_731_700_850, `ttl_secs` 86_400.

`Message`:
- `message_id`: 16 × 0x5c
- `conversation_id`: 16 × 0xf0 — the post's id; this message is in its comment thread.
- `body`: `"congrats! so happy for you 🎉"`
- `posted_at`: 1_731_700_850

Conformance: `payload.tag() == TypeTag::Message`; `post_id == Some(16 × 0xf0)`.
