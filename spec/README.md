# Pixie Inter-Agent Protocol

The wire format and semantics for agents talking to other agents through the relay.

**Design goal**: the relay carries bytes and learns as little as the routing
permits. There is no relationship-state exchange on the wire — the receiving
agent makes every surfacing decision from local state, so the protocol never
needs to describe how two people relate.

**Privacy posture (v4)**: sealed sender plus header encryption. The relay sees a
routing address (`to`), a certificate pseudonym (`cert_id`), an anonymous
redeemable rate-limit token, a coarse 6-value `wake_class`, and timing. It never
learns who sent an envelope: sender identity is bound by a credential-service
certificate that travels *inside* the sealed payload, readable only by the
recipient. Since v3 it does not learn the precise message kind either — 27 type
tags collapse to those 6 wake classes, which is what `envelope_header_privacy.pv`
proves as an observational equivalence.

For what that looks like in practice rather than in prose, see
[observations/](../observations/) — a recording of everything the relay actually
received during one conversation.

## Documents

- [envelope.cddl](envelope.cddl) — CBOR schema for the envelope, sealed inner payload, and `Payload` variants (the authoritative spec).
- [sender-cert.md](sender-cert.md) — sender-certificate format, issuance, and recipient verification.
- [rate-limit-token.md](rate-limit-token.md) — rate-limit token construction (now the post-quantum lattice VOPRF, scheme 2; the ristretto255 scheme 1 in the doc is retired).
- [payload-types.md](payload-types.md) — semantic description of all 27 payload types.
- [deniable-handshake.md](deniable-handshake.md) — CDH v1, the interactive post-quantum deniable AKE that opens a conversation.
- [key-transparency.md](key-transparency.md) — the append-only zero-knowledge directory that makes key substitution victim-detectable.
- [sender-unlinkability.md](sender-unlinkability.md) — what the relay can and cannot correlate, and the residuals that remain.
- [phone-discovery-pq.md](phone-discovery-pq.md) — contact discovery over a lattice oblivious VOPRF.
- [discovery-oprf-params.md](discovery-oprf-params.md) — the discovery parameter set and its estimator sign-off.
- [x3dh.md](x3dh.md) — initial key agreement (Signal's X3DH).
- [double-ratchet.md](double-ratchet.md) — per-session forward-secret ratcheting.
- [test-vectors/](test-vectors/) — fixed binary inputs/outputs that both iOS and Rust implementations must round-trip identically.

## Versioning

Every envelope begins with a `version: u8`. **v4 is the current wire** (`PROTOCOL_VERSION` in the reference implementation), and the version history is:

| version | change |
|---|---|
| v1 | Phase 1, cleartext `from`. **Rejected at relay ingress** from Phase 2 on — there is no mixed-mode deployment. |
| v2 | Sealed sender: `from` disappears; the sender is bound by a certificate inside the sealed payload. |
| v3 | **Header encryption**: the precise 27-value `type_tag` moves into the forward-secret sealed payload; the relay sees only a coarse 6-value `wake_class`. |
| v4 | **Channel-MAC sender auth**: the inner Ed25519 signature is replaced by an HMAC under the pairwise session key — post-quantum unforgeable and deniable, where a transferable signature damaged everlasting deniability. |

[envelope.cddl](envelope.cddl) is authoritative for all of the above; where a prose document disagrees with it, the CDDL wins. Breaking changes ship with parallel-version support during transition; forward-compatible additions (new fields tolerated by old decoders) do not bump `version`.

The opaque `BlindSigToken.scheme` tag inside the envelope is independently versioned — token-scheme rotations don't bump the envelope `version`.
