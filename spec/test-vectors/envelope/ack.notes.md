# `ack` envelope vector (v2)

A v2 sealed-sender envelope carrying an `Ack` that references the `post` vector's `envelope_id`.

Files: `ack.payload.cbor`, `ack.inner.cbor`, `ack.envelope.cbor`. Same shape rules as the `post` vector.

Outer envelope:
- `version`: 2
- `envelope_id`: 16 × 0x22
- `to`: 32 × 0x42
- `type_tag`: `"ack"`
- `created_at`: 1_731_700_005
- `ttl_secs`: 3_600

`Ack`:
- `envelope_id`: 16 × 0x11

For vector simplicity, the ack reuses the same `SenderCert` as the post — in production it would carry the cert of the user emitting the ack (typically the original recipient).

Conformance: same as `post`, with `payload.tag() == TypeTag::Ack`.
