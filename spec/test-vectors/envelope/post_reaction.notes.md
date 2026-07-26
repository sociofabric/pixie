# `post_reaction` envelope vector (v2, Phase 4)

A v2 sealed-sender envelope carrying a `PostReaction` — a ❤️ on a feed
post, addressed back to the poster. The post analogue of `reaction`:
keyed on `post_id` instead of `target_message_id`.

Files: `post_reaction.payload.cbor`, `post_reaction.inner.cbor`, `post_reaction.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0xcc, `type_tag` `"post_reaction"`, `created_at` 1_731_700_800, `ttl_secs` 86_400.

`PostReaction`:
- `post_id`: 16 × 0xf0 — the feed post's stable id (`Post.post_id`).
- `emoji`: `"❤️"`
- `removed`: false
- `posted_at`: 1_731_700_800

One reaction per reactor (`SenderCert.user_id_hash`) per post. Conformance: `payload.tag() == TypeTag::PostReaction`; `post_id == 16 × 0xf0`; `emoji == "❤️"`; `!removed`.
