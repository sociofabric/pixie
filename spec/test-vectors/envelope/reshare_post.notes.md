# `reshare_post` envelope vector (v2, Phase 4)

A reshare delivered **as a post**: a `Post` carrying its own new
`post_id` plus `reshared_from` provenance to the original author. It rides
the normal post path and renders tier-appropriately like any other post.

Files: `reshare_post.payload.cbor`, `reshare_post.inner.cbor`, `reshare_post.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0xce, `type_tag` `"post"`, `created_at` 1_731_700_900, `ttl_secs` 86_400.

`Post`:
- `content`: `"got married 🎉"` (copied from the original)
- `topic_tags`: `["wedding"]`
- `posted_at`: 1_731_700_900
- `post_id`: 16 × 0xf1 — the reshare is a *new* post with its own id.
- `reshared_from`: `{ author_label: "Aarav", posted_at: 1_731_700_000 }`

Conformance: `payload.tag() == TypeTag::Post`; `post_id == Some(16 × 0xf1)`; `reshared_from.author_label == "Aarav"`.
