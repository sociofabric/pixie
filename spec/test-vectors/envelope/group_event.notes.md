# `group_event` envelope vector (v2)

A v2 sealed-sender envelope carrying a `GroupEvent` — a member-removed
(kick) delta on the same group as the `group_message` vector.

Files: `group_event.payload.cbor`, `group_event.inner.cbor`, `group_event.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0xaa, `type_tag` `"group_event"`, `created_at` 1_731_700_600, `ttl_secs` 86_400.

`GroupEvent`:
- `group_id`: 16 × 0x6e
- `change`: `member_removed { user_id_hash: 32 × 0x55 }` (externally tagged: a single-key map)
- `effective_at`: 1_731_700_600

The actor (admin doing the kick) is the envelope's `SenderCert.user_id_hash`; the removed member is named by `user_id_hash`. Conformance: `payload.tag() == TypeTag::GroupEvent`; `change` decodes to `MemberRemoved` with `user_id_hash == 32 × 0x55`.
