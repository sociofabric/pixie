# sync_* envelope vectors (v2, Phase 5)

Sealed-sender envelopes carrying Phase-5 cross-device P2P sync payloads (§13): a
fresh device's `sync_request`, a sibling's `sync_offer` (blob id + AES-GCM
key/nonce + ciphertext sha256), and the new device's `sync_ack`. Same v2 shape as
every other payload.
