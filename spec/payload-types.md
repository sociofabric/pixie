# Payload types — v2

Phase 2 froze three payloads (`post`, `ack`, `consent_update`) — the
broadcast surface. Every phase since has added **new inner payload
types, not a new envelope shape** — all 27 kinds ride the same v2
sealed-sender envelope, so the relay's view is unchanged (it still sees
only `to`, `type_tag`, `cert_id`, the token, and timing). Grouped:

| Group | Kinds | Phase |
|---|---|---|
| Agent traffic (broadcast) | `post`, `ack`, `consent_update` | 2 (freeze) |
| Human channel | `message`, `group_event`, `number_change` | 3 |
| Calling | `call_offer`, `call_answer`, `ice_candidate`, `call_end` | 3 |
| Feed engagement | `reaction`, `post_reaction` (+ `post_id`/`reshared_from` fields on `post`/`message`) | 4 |
| Agent huddles | `huddle_consent`, `huddle_mic_bid`, `huddle_mic_granted`, `huddle_mic_ready`, `huddle_message`, `huddle_mic_done`, `huddle_leave` | 5 |
| Multi-device sync | `sync_request`, `sync_offer`, `sync_ack`, `device_list`, `sync_delta`, `huddle_takeover_request`, `huddle_state_snapshot`, `huddle_presence_probe` | 5 (live multi-device, §13) |

## Encoding & sealing (v2 sealed-sender)

Each payload is CBOR-encoded (RFC 8949), wrapped in an `InnerPayload`
together with the sender's `SenderCert` and `sender_signature`, then
the whole `InnerPayload` is CBOR-encoded and handed to libsignal's
`SessionCipher.encrypt()` as plaintext. The resulting `SignalMessage`
or `PreKeySignalMessage` bytes go verbatim into `Envelope.sealed_payload`.

The receiver runs `SessionCipher.decrypt()` to recover the CBOR
`InnerPayload`, verifies the cert and inner signature
([sender-cert.md](sender-cert.md), [envelope.cddl](envelope.cddl)),
and then switches on the `payload.type` field to dispatch.

The Envelope's `type_tag` (server-visible) mirrors the inner
`payload.type` so the relay can route by category without decrypting;
the two must match. Mismatch is a hard reject at the recipient.

## Swift-only sub-kind conventions

Three families of traffic deliberately reuse existing wire kinds rather
than mint new ones. They are invisible to the relay AND to this schema —
discriminated client-side after decrypt — so the Rust proto never changes
for them:

1. **Message edit/delete ops ride `message`** (event-sourced messages,
   §13). An edit or delete is an ordinary sealed `message` whose `body`
   is a structured JSON `MessageControlOp` blob under the sentinel key
   `pixie_message_op` (`kind`: `edit` | `delete`, `opID`,
   `targetMessageID`, `opTime`, `newBody?`, `mediaJSON?`, `scope?`
   (`everyone` | `me`), plus optional §14 author-signature fields
   `authorUserIDHash` / `accountSigningPubkey` / `sig`). The transport
   `message_id` = the op id, so outbox retry, self-echo to siblings, ack,
   and dedup all apply unchanged. No new wire kind.
2. **`sync_delta` is a free-form `kind` namespace.** The Rust struct is
   shape-only (`kind`, opaque `payload`, `updated_at`); the Swift side
   discriminates the string. Kinds in use: `memory`, `model_pref`,
   `active_huddle`, `heartbeat`, `state_digest`, `reconcile_req` /
   `reconcile_resp` (whose payloads name a reconcile namespace —
   `settings`, `messages`, `memory`, `notebook`, `saga`, `contacts`,
   `plans`, `peerDevices`, `fileIndex`), `gc_propose` / `gc_ack` /
   `gc_commit`, `account_key_request` / `account_key_grant`,
   `file_fetch_request` / `file_fetch_response`. Unknown kinds are
   ignored (but still count as sibling liveness). `notebook` is
   historical — the §13 causal reconcile owns notebook now.
3. **`huddle_message` doubles as the MLS plan-frame carrier.** Plan
   members publish the same `{cohort_id, mls_ciphertext}` shape to the
   plan's own 32-byte subject (`cohort_id` = the plan id); the receiver
   routes by which subscription delivered the envelope. Plans needed no
   new TypeTag.

## Agent traffic (Phase 2 freeze)

### `post`

The only content-carrying broadcast payload. Sent point-to-point: the sender's agent fans out to N chosen recipients by emitting N envelopes, one per recipient.

| Field | Type | Notes |
|---|---|---|
| `content` | text | body of the post |
| `media` | array of `MediaRef`, optional | photos/videos; bytes live in blob-svc, encrypted |
| `topic_tags` | array of text | free-form, set by the sender's agent ("wedding", "marathon", "career") |
| `posted_at` | unix seconds | when the user created the post |
| `expires_at` | unix seconds, optional | self-destruct |
| `post_id` | bytes(16), optional | **Phase 4**: stable, sender-minted id; recipients echo it on a `post_reaction` / comment so the poster's agent consolidates engagement. Absent on pre-Phase-4 posts (appended after `expires_at`, so legacy vectors byte-match unchanged). |
| `reshared_from` | `ResharedFrom`, optional | **Phase 4**: present when this post reshares someone else's — `{author_label, posted_at}`, a display banner, not an identity. The content/media are copied into this post. |

**Not in the payload**: recipient circle, sender's circle for recipient, relationship state, the recipient list (single-recipient envelopes), any read receipts.

### `ack`

Delivery acknowledgement so the sender can prune outbound queues. No read receipts. The receiver's agent emits `ack` (carrying the covered `envelope_id`) as soon as it successfully decrypts an envelope — it does *not* indicate that the user saw or acted on the post.

Note that an `ack` is itself a v2 sealed-sender envelope: it costs the
recipient one rate-limit token to acknowledge. Acks fan back through
the same relay path as posts. A sibling **self-echo ack never marks a
message delivered** — only a real recipient's ack does.

### `consent_update`

Hard boundary signal. `action` is `block` or `unblock`. Once received,
the receiver's agent honors the block locally — keyed on the offender's
`user_id_hash` (resolved from the inner `SenderCert`), so a block
survives sender reinstall under the same passkey.

On `block`, the receiver's device additionally calls
`trust-svc /v1/trust/report-cert` with the offending `cert_id`
out-of-band, so trust-svc can aggregate reputation across recipients
and land the cert on the CRL past threshold (see
[rate-limit-token.md](rate-limit-token.md) and [envelope.cddl](envelope.cddl)).

The optional `offending_cert_id` field inside the `consent_update`
payload carries the same cert_id, providing a self-consistent record
the recipient can refer back to. (The relay never reads this — the
payload is inside the sealed envelope like everything else.)

## Human channel (Phase 3+, engagement Phase 4)

### `message`

Addressed conversational message — the human-to-human channel (Phase 3+).
Where `post` is a broadcast the receiver's agent *distills*, a `message`
is a direct reply in a thread that lands verbatim in the conversation.

| Field | Type | Notes |
|---|---|---|
| `message_id` | bytes(16) | stable, client-minted; the SAME across every fan-out copy of one logical message (the handle a `reaction`/reply targets), unlike the per-envelope `envelope_id` |
| `group_id` | bytes(16), optional | present ⇒ group message (thread key); absent ⇒ 1:1. Sealed — the relay never sees it. |
| `reply_to_message_id` | bytes(16), optional | Phase 4: the `message_id` being replied to; the quoted snippet renders by local lookup — no denormalized copy on the wire |
| `conversation_id` | bytes(16), optional | shared 1:1 thread id (agent-named multi-conversation); absent = unscoped |
| `conversation_title` | text, optional | agent-decided thread title, **piggybacked on the next message**; absent until named |
| `conversation_title_decided_at` | unix **ms**, optional | when the agent decided the title (not send time); present iff `conversation_title` is |
| `body` | text | the message text |
| `attachments` | array of `MediaRef`, optional | reuses the same blob-svc path as `post.media` — no new transport, no new crypto |
| `posted_at` | unix seconds | when the user sent it |
| `reshared_from` | `ResharedFrom`, optional | Phase 4: a post reshared straight into a conversation |
| `self_echo_peer_pubkey` | bytes(32), optional | live multi-device (§13): this is a copy of the sender's OWN message fanned to its siblings; value = the real peer's primary pubkey. A sibling detects the echo by `SenderCert.user_id_hash == its own`. |
| `self_echo_inbound` | bool, optional | with `self_echo_peer_pubkey`: true ⇒ the echoed message was RECEIVED from that peer (file it inbound; lets an offline sibling backfill); absent/false ⇒ outbound echo / normal message |

**1:1 has no thread key on the wire.** Each side derives the conversation
key from the counterparty identity — the recipient keys on the inner
`SenderCert.user_id_hash`, the sender on the recipient.

**Group messages carry `group_id` and fan out client-side.** Per the
Phase-3 group decision, the sender resolves membership from `group-svc`
and emits **N pairwise sealed-sender envelopes** (one per member, exactly
like a post) — there is no server-side fan-out and no group crypto for
chat (MLS is used by Phase-5 huddles/plans, not group messaging).
`group_id` is sealed in the payload, so the relay routes each envelope by
`to` and never learns the grouping. The payload shape is otherwise
identical for 1:1 and group sends.

**Post comments ride `conversation_id`, not a dedicated field.** A post's
comment thread is the conversation whose `conversation_id == post.post_id`;
consolidation is "group by `conversation_id`" — no per-message inference,
no extra wire field.

**Edits/deletes ride `message` too** — see the Swift-only sub-kind
conventions above; no dedicated wire kind exists.

**Deliberately absent**: read receipts, typing indicators, presence,
last-seen. `message` adds a *surface*, not new metadata channels — the
same minimal-protocol stance as `post`. Every inbound/outbound message
also lands in the agent's `MemoryEvent` log so the agent can read the
conversation.

### `group_event`

Group membership / admin **delta** (Phase 3+), propagated to affected
members the same way a group `message` is — client-side fan-out as N
pairwise sealed-sender envelopes, relay none the wiser. `group-svc` is the
authoritative membership store; this payload just lets each recipient
device update its local view.

| Field | Type | Notes |
|---|---|---|
| `group_id` | bytes(16) | the group |
| `change` | `GroupChange` | externally tagged; one of below |
| `effective_at` | unix seconds | when the change took effect |

`change` is one of: `created {name}`, `renamed {name}`,
`member_added {user_id_hash}`, `member_removed {user_id_hash}` (a kick),
`member_left` (actor = sender), `admin_changed {user_id_hash, admin}`.
The actor is the envelope's `SenderCert.user_id_hash`; affected members
are named by their own 32-byte `user_id_hash`.

**Moderation is not relay-enforced.** A kick is a `member_removed` event;
afterwards, recipients drop subsequent sends from the removed member
(tracked via `group_event` + `group-svc`), and the sender stops including
them in fan-out. The relay never sees `group_id` or membership, so it
can't (and doesn't need to) enforce anything.

### `number_change`

"My number changed" (Phase 3, §5 number-change) — broadcast to selected
contacts so they append the new number to their record of the sender.
Recipients are the sender's own contacts, so sharing it with them is
intended.

| Field | Type | Notes |
|---|---|---|
| `new_phone` | text | canonical E.164, e.g. `+15551234567` |
| `changed_at` | unix seconds | |

### `reaction`

Tapback-style reaction to a `message` (Phase 4), addressed back over the
sealed relay (1:1) or fanned to a group's members like the message itself.
A per-reactor **set/clear** keyed by `SenderCert.user_id_hash`: one
reaction per person per message (iMessage-style, re-reacting replaces);
`removed = true` clears it.

| Field | Type | Notes |
|---|---|---|
| `target_message_id` | bytes(16) | `message.message_id` — correlates on every recipient's copy |
| `group_id` | bytes(16), optional | when reacting in a group; absent for 1:1 |
| `emoji` | text | the glyph; empty iff `removed` |
| `removed` | bool | true clears this reactor's reaction |
| `posted_at` | unix seconds | |

### `post_reaction`

Reaction to a feed `post` (Phase 4), addressed back to the poster — a
sibling of `reaction` keyed on the 16-byte `post.post_id` instead of
`target_message_id`. Same set/clear semantics. Fields: `post_id`
(bytes 16), `emoji`, `removed`, `posted_at`.

`reaction` and `post_reaction` are the only new wire kinds Phase 4 added:
comments reuse `message` (via `conversation_id == post_id`) and reshares
reuse `post`/`message` (via `reshared_from`).

## Calling (Phase 3+)

### `call_offer` / `call_answer` / `ice_candidate` / `call_end`

WebRTC voice-call signaling. Media itself is peer-to-peer
WebRTC (TURN via `turn-svc` only when NAT traversal fails) and **never**
touches the relay; only these signaling payloads do, sealed like any
other. On-device transcription (Apple `SpeechTranscriber`) produces a
per-side transcript locally — transcripts are never put on the wire.

A `call_id` (random 16 bytes, minted by the caller) ties all four
variants of one call together. Caller identity is the inner
`SenderCert.user_id_hash`; there is no separate call-identity layer — the
callee verifies the cert exactly as for a message.

| Payload | Carries |
|---|---|
| `call_offer` | `call_id`, `sdp` (offer), `offered_at` |
| `call_answer` | `call_id`, `sdp` (answer), `answered_at` |
| `ice_candidate` | `call_id`, `candidate`, `sdp_mid`, `sdp_mline_index` |
| `call_end` | `call_id`, `reason` (`hangup` / `declined` / `missed` / `busy` / `failed`), `ended_at` |

## Agent huddles (Phase 5, §13)

Seven kinds, all sealed-sender. `cohort_id` is a 16-byte id huddle-svc
assigns when it pairs a mutual consent; on `huddle_message` it doubles as
the MLS group id the relay routes to. Mic-control + consent go
device↔huddle-svc; `huddle_message` is delivered to the cohort's group
subject, so the relay can't link a turn to a sender.

| Payload | Carries | Semantics |
|---|---|---|
| `huddle_consent` | `peer_user_id_hash` (32), `revoked`, `signed_at` | "I want huddles with peer X"; huddle-svc pairs the two signed directions into a cohort. `revoked = true` withdraws. The server learns which pairs are mutual, never a full Circle 1. |
| `huddle_mic_bid` | `cohort_id`, `bid_at` | "I want a turn" — per-cohort arrival-order FIFO; huddle-svc can't see who bid. |
| `huddle_mic_granted` | `cohort_id`, `granted_at` | huddle-svc → the queue head; starts the 120s ready window. |
| `huddle_mic_ready` | `cohort_id`, `ready_at` | granted member → cohort: "assembling context + generating my turn". |
| `huddle_message` | `cohort_id`, `mls_ciphertext`, `attestation?`, `sent_at` | the turn itself: an MLS application message (RFC 9420), opaque to relay + huddle-svc. `attestation` = App Attest assertion (5H.3), absent until then. Also the plan-frame carrier (see conventions above). |
| `huddle_mic_done` | `cohort_id`, `passed`, `done_at` | speaker → huddle-svc: advance the FIFO. `passed = true` on a pass (doesn't count against the 5-turn floor). |
| `huddle_leave` | `cohort_id`, `left_at` | clean MLS eviction + consent revocation for the affected pairs. |

## Multi-device sync (Phase 5 live multi-device, §13)

### `sync_request` / `sync_offer` / `sync_ack`

A fresh device pulls a SwiftData snapshot from a sibling over the
sealed-sender relay (no Apple in the loop). Trust on all three is the
sealed `SenderCert.user_id_hash` — only a device holding a valid passkey
for this account can be issued a cert with the matching hash.

| Payload | Carries |
|---|---|
| `sync_request` | `request_id` (16), `reply_pubkey` (32 — where the offer comes back; the relay is sealed-sender), `requested_at` |
| `sync_offer` | `request_id`, `blob_id`, `key` (32, AES-256-GCM), `nonce` (12), `sha256` (32, over the ciphertext — verify before decrypting), `size_bytes` |
| `sync_ack` | `request_id`, `ok` (false ⇒ couldn't verify/import; sender may re-offer) |

### `device_list`

A sender advertises its **own** current device set to a contact over the
E2EE channel (the discovery-handshake card on first contact, then
standalone updates), so the contact can fan out 1:1 messages to all of the
sender's devices. Never a server lookup. Carries no `user_id_hash` — the
sealed `SenderCert.user_id_hash` already identifies the account.

| Field | Type | Notes |
|---|---|---|
| `device_pubkeys` | array of bytes(32) | the sender's device envelope pubkeys |
| `updated_at` | unix seconds | newest-wins on the receiver |
| `account_pubkey` | bytes(32), optional | **Swift-only (§14)**: the account self-signing pubkey; receiver pins it TOFU at first handshake. Present in the Swift codec; Rust alignment planned. |
| `cross_sigs` | array of `DeviceCrossSig`, optional | **Swift-only (§14)**: one per device — account-signed `{device_pubkey, user_id_hash, issued_at, expires_at, sig}`. Absent ⇒ legacy peer (handshake-trust fallback); present ⇒ unverified entries are dropped. Present in the Swift codec; Rust alignment planned. |

### `sync_delta`

A live delta to one of the sender's **own** siblings, so a `.deviceOnly`
account stays in sync without CloudKit. Self-gated on receipt
(`SenderCert.user_id_hash == ours`); receipt is acked so retries stop.

| Field | Type | Notes |
|---|---|---|
| `kind` | text | free-form, client-side-discriminated namespace — see the conventions section above for the full list |
| `payload` | bytes | opaque; Swift-side encoding per kind (the relay and the Rust proto never inspect it) |
| `updated_at` | unix seconds | newest-wins / ordering |

### `huddle_takeover_request` / `huddle_state_snapshot` / `huddle_presence_probe`

Mid-huddle driver failover (§13): when a sibling takes the driver's seat
mid-huddle, it (a) polls the cohort's peers for the dropped driver before
seizing unilaterally, then (b) asks a peer to MLS-add it and serve the
in-flight session state. The "a sibling is driving huddle X" marker reuses
`sync_delta` (kind `active_huddle`) — no extra tag.

| Payload | Carries | Semantics |
|---|---|---|
| `huddle_presence_probe` | `cohort_id` (16), `driver_hash` (32), `is_reply`, `saw_driver`, `sent_at` | ONE bidirectional shape: `is_reply == false` is the query ("have you seen this driver on the cohort?"); peers answer with `is_reply == true` + `saw_driver`. Takeover only on UNANIMOUS absence — any sighting vetoes, so a broken asker↔driver link alone can't split-brain. |
| `huddle_takeover_request` | `cohort_id`, `driver_pubkey` (32), `requested_at` | new driver → an in-huddle peer: "admit me". A peer serves only when the envelope's `SenderCert.user_id_hash` matches a current member's. `driver_pubkey` = reply target + the KeyPackage owner the peer MLS-adds. |
| `huddle_state_snapshot` | `cohort_id`, `snapshot` (opaque bytes), `sent_at` | the peer's reply: transcript + round-machine state + cursors (Swift-only encoding), sealed point-to-point to the new driver. The MLS Welcome rides the handshake log, not here. |

## What is intentionally absent

- `salience_signal` — sender doesn't learn what the receiver thought.
- `relationship_state` — warm/cold is purely local.
- `presence_decay` — no heartbeats to *contacts*; no presence/typing/
  read-receipt channel on the human channel. (Sibling liveness between a
  user's OWN devices rides `sync_delta` kind `heartbeat` — that never
  crosses an account boundary.)
- read receipts — `ack` is delivery-only, and a sibling self-echo ack
  never counts as delivery.
- a dedicated edit/delete wire kind — ops ride `message` (see the
  Swift-only sub-kind conventions).
