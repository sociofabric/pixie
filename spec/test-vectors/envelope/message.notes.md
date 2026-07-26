# `message` envelope vector (v2)

A v2 sealed-sender envelope carrying a `Message` — the Phase-3 human-to-human channel.

Files: `message.payload.cbor`, `message.inner.cbor`, `message.envelope.cbor`. Same shape rules as the `post` vector.

Outer envelope:
- `version`: 2
- `envelope_id`: 16 × 0x44
- `to`: 32 × 0x42
- `type_tag`: `"message"`
- `created_at`: 1_731_700_200
- `ttl_secs`: 86_400

`Message`:
- `body`: `"running late, 10 min 🙏"`
- `attachments`: one `MediaRef` (`blob_msg1`, `image/png`, 51_200 bytes, sha256 = 32 × 0xbe, blob_key = 32 × 0xef, blob_nonce = 12 × 0x01)
- `posted_at`: 1_731_700_200

No thread key is on the wire: for 1:1, the recipient derives it from `sender_cert.user_id_hash`. Conformance: same as `post`, with `payload.tag() == TypeTag::Message`.
