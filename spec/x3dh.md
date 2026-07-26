# X3DH key agreement

Asynchronous initial key agreement between two agents that may not be online at the same time. Identical to [Signal's X3DH](https://signal.org/docs/specifications/x3dh/) at the cryptographic level; this doc records the *deployment* choices for Pixie.

## Keys per device

| Key | Curve | Lifetime | Published to directory |
|---|---|---|---|
| Identity key (`IK`) | Ed25519 | long-lived; rotates via passkey-authenticated session | yes |
| Signed prekey (`SPK`) | X25519 | ~30 days | yes (signed by `IK`) |
| One-time prekeys (`OPK_i`) | X25519 | single-use, pool of ~100 | yes |

## Handshake

Initiator A wants to message B:

1. A fetches B's prekey bundle `(IK_B, SPK_B, OPK_B)` from `identity-svc`.
2. A verifies `Sig(IK_B, SPK_B)`.
3. A generates an ephemeral key `EK_A`.
4. A computes `DH1 = DH(IK_A, SPK_B)`, `DH2 = DH(EK_A, IK_B)`, `DH3 = DH(EK_A, SPK_B)`, `DH4 = DH(EK_A, OPK_B)`.
5. Session key `SK = KDF(DH1 || DH2 || DH3 || DH4)`.
6. A sends an `initial` envelope containing `IK_A`, `EK_A`, and the OPK identifier used.

Subsequent messages use the Double Ratchet seeded with `SK`. See [double-ratchet.md](double-ratchet.md).

## OPK exhaustion

If B's OPK pool is empty when A fetches the bundle, the handshake proceeds with `DH4` omitted. This is documented as a degraded mode and is recoverable once B uploads more OPKs.

## Implementation

- **Rust (backend, directory + verification)**: planned to use the `signal-protocol` crate, or a vetted equivalent. No custom curve arithmetic.
- **iOS (client)**: `CryptoKit` for `Ed25519`/`X25519`; protocol logic wraps a vetted library. No hand-rolled X3DH.

## Test vectors

This layer is libsignal's, so its test vectors are Signal's — we do not
restate them. What Pixie adds on top of X3DH is the envelope that
carries it, and those vectors are in
[test-vectors/envelope/](test-vectors/envelope/).
