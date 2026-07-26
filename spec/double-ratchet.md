# Double Ratchet

Per-session forward-secret ratcheting on top of the X3DH-derived root key. Identical to [Signal's Double Ratchet](https://signal.org/docs/specifications/doubleratchet/) at the cryptographic level.

## Why

- **Forward secrecy**: a key compromise today does not expose past traffic.
- **Post-compromise security (future secrecy)**: traffic recovers after the next DH ratchet step.
- **Out-of-order delivery**: each message carries the chain-key index, so receivers can decrypt messages that arrive late.

## Symmetric ratchet

Each direction maintains a chain key. Sending a message:
1. `MK = KDF(chain_key, "msg")`
2. `chain_key = KDF(chain_key, "next")`
3. Message encrypted with `MK` (ChaCha20-Poly1305).

## DH ratchet

When the receiver replies, they include a new DH public key. Both sides perform a DH and derive a new root key, which seeds the next chain.

## Implementation

Both halves of the codebase wrap a vetted Double Ratchet implementation. No custom ratchet code.

## Test vectors

This layer is libsignal's, so its test vectors are Signal's — we do not
restate them. What Pixie adds on top of the Double Ratchet is the envelope that
carries it, and those vectors are in
[test-vectors/envelope/](test-vectors/envelope/).
