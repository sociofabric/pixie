# mid-huddle driver-failover vectors (v2, §13)

Sealed-sender envelopes for driver-level huddle failover: a sibling that took the
driver's seat sends `huddle_takeover_request` (cohort id + its envelope pubkey),
proven by the envelope's `sender_cert.user_id_hash`; an in-huddle peer replies with
`huddle_state_snapshot` (opaque, Swift-only serialized session state). Before seizing,
the sibling runs `huddle_presence_probe` (a query, then per-peer replies carrying
`saw_driver`) — taking over only on unanimous absence. Same v2 shape as every other
payload.
