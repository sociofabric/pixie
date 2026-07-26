# huddle_* envelope vectors (v2, Phase 5)

Sealed-sender envelopes carrying Phase-5 huddle payloads (§13). Same v2 shape as
every other payload: the `.payload.cbor` is the bare `Payload`, `.inner.cbor` adds
the sender_cert + sender_mac, `.envelope.cbor` is the routed envelope.
`huddle_message.mls_ciphertext` is opaque (MLS, RFC 9420); `attestation` (App
Attest) is absent until 5H.3.
