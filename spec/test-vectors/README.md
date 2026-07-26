# Conformance test vectors

Fixed binary inputs and expected outputs. Both the iOS and Rust implementations must round-trip these identically. CI runs the vector suite on every push.

Subdirectories will be added as each part of the protocol is implemented:

- `envelope/` — CBOR encode/decode of `Envelope` + `Payload` variants
- `x3dh/` — handshake inputs/outputs
- `double-ratchet/` — chain-key derivation traces

Each subdirectory contains:
- `<name>.input.cbor` (or `.json` where appropriate)
- `<name>.expected.cbor` / `.expected.json`
- `<name>.notes.md` describing what the vector exercises

## Scope of `envelope/` vectors

The current `envelope/*.envelope.cbor` vectors carry a **plaintext-CBOR stub** in `sealed_payload`, not real libsignal ciphertext. They exist to lock the envelope wire format (CBOR field layout, signature scope, version, TTL) — both halves of the codebase must decode them, verify their signatures, and re-encode them byte-for-byte.

Real session encryption (libsignal `SessionCipher` producing `PreKeySignalMessage` / `SignalMessage` bytes inside `sealed_payload`) is **not** captured as on-disk vectors. libsignal's ciphertext includes ephemeral randomness on every encrypt, so byte-stable vectors aren't possible — even with a fixed seed, the `signature` (computed over those bytes) would drift run-to-run. The full `Payload → seal → envelope → open → Payload` round-trip is exercised in-memory by `PixieTests/EnvelopeSealingTests.swift`.
