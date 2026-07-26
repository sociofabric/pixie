# Pixie Protocol

[![proofs](https://github.com/sociofabric/pixie/actions/workflows/proofs.yml/badge.svg)](https://github.com/sociofabric/pixie/actions/workflows/proofs.yml)
[![vectors](https://github.com/sociofabric/pixie/actions/workflows/vectors.yml/badge.svg)](https://github.com/sociofabric/pixie/actions/workflows/vectors.yml)

This repository contains the wire protocol specification for Pixie, the
machine-checked proofs of its security properties, and the cross-language test
vectors both are validated against. Pixie is a private, on-device AI companion
for personal relationships, published by Sociofabric.

The protocol's security claims concern what leaves a user's device and what a
relay can infer from it. Those are properties of a wire format and its
cryptography rather than of an application, so they are specified and verified
here independently of the client and server implementations.

## Contents

| path | contents |
|---|---|
| [`spec/`](spec/) | the normative protocol: CBOR schema and specification documents |
| [`proofs/`](proofs/) | ProVerif, CryptoVerif, EasyCrypt and EasyPQC developments |
| [`vectors/`](vectors/) | cross-language known-answer tests |
| [`observations/`](observations/) | a recorded relay-side view of one session |

### Specification

[`spec/envelope.cddl`](spec/envelope.cddl) is normative for the wire format;
where a prose document disagrees with it, the schema governs. The accompanying
documents specify the deniable post-quantum handshake, the sender certificate,
the anonymous rate-limit token, key transparency, and contact discovery.
[`spec/README.md`](spec/README.md) is the index and carries the version history.

### Proofs

Three tiers, each verifying different properties under different assumptions:

| tier | tool | properties |
|---|---|---|
| symbolic | ProVerif | Dolev–Yao secrecy, injective agreement, observational equivalence |
| computational | CryptoVerif, EasyCrypt | session-key secrecy and mutual authentication, reduced to standard assumptions |
| quantum | EasyPQC | the load-bearing reduction steps re-proved in pqRHL against a quantum adversary |

Two gating disciplines apply. The ProVerif and CryptoVerif models are checked by
diffing every query's verdict against a pinned expectation in
[`proofs/expected/`](proofs/expected/), so both a security regression and a
vacuity regression fail the build — the latter being a reachability probe that
starts succeeding, which indicates the model has stopped proving anything. The
EasyCrypt and EasyPQC developments require no pinned verdicts, as both engines
exit non-zero on any open goal.

[`proofs/ec-pq/voprf_round2_exact.ec`](proofs/ec-pq/voprf_round2_exact.ec)
establishes that the discovery OPRF's round-2 rounding table cannot be used as a
threshold oracle on a client's secret input: for any two witnesses satisfying the
round-2 clause, the resulting client outputs differ by a constant independent of
the client's share. Its header documents the residual the theorem does not
cover.

### Vectors

Known-answer tests for the handshake, the X-Wing discovery box, key
transparency, hybrid ML-DSA signatures, and the OPRF key set, with envelope
round-trip vectors under [`spec/test-vectors/`](spec/test-vectors/). The key-set
vector is normative for an encoding that clients validate before minting: a
divergence between implementations causes a conforming server to be rejected by
every client, so changes to it are protocol version changes.

### Observations

[`observations/`](observations/) records what the relay received during one
session, printed alongside the conversation that produced it.

## Verifying

```bash
# symbolic + computational gate  (ProVerif 2.05, CryptoVerif 2.12, via opam)
make -C proofs all

# EasyCrypt developments  (see proofs/ec/README.md)
make -C proofs ec

# quantum, pqRHL  (requires the EasyPQC engine; see proofs/ec-pq/README.md)
make -C proofs ec-pq EASYPQC=/path/to/ec.exe

# vector integrity
sha256sum -c vectors/CHECKSUMS.txt
```

Continuous integration runs the first two on every push and weekly, covering 58
of the 68 developments. The `ec-pq` tier requires an engine built from a
non-mainline EasyCrypt branch, which CI does not reproduce; those developments
are verified locally.

## Scope

The Pixie client, relay, implementation crates, and agent runtime are not
published. Three consequences are worth stating explicitly:

- The test vectors cannot be run against the reference implementation. They are
  provided so that an independent implementation of the specification can be
  checked for byte-level agreement.
- The recording in `observations/` demonstrates the behaviour of the relay
  implementation, not that any deployed binary corresponds to it. Establishing
  that requires attested execution, which is not currently in place.
- The proofs bound what the protocol reveals. Timing, message sizes, and
  network-level metadata are outside every model here, and each model states its
  own scope in its header.

## Contributing

This repository is generated from a private monorepo, so pull requests cannot be
merged here. Please open an issue instead, including for specification errors
and typographic corrections; fixes are applied upstream and appear on the next
synchronisation. Commit messages of the form `sync from <sha>` reference the
private history.

## Security

Vulnerability reports go through
[GitHub private vulnerability reporting](https://github.com/sociofabric/pixie/security/advisories/new).
See [SECURITY.md](SECURITY.md) for scope and expectations. Reports concerning
the proofs — an unsound model, or one that does not establish what it claims —
are in scope and particularly welcome.

## Cryptography notice

This distribution includes and describes cryptographic constructions. The
country in which you reside may have restrictions on the import, possession,
use, and re-export of cryptographic software. Before using this material, check
your country's laws, regulations, and policies. See
<https://www.wassenaar.org/> for more information.

## License

[Apache-2.0](LICENSE), except [`vectors/`](vectors/) and
[`observations/`](observations/), which are
[CC0-1.0](LICENSE-CC0-1.0.txt). Files that can carry an SPDX identifier do. See
[LICENSING.md](LICENSING.md) for the rationale.
