# Pixie — protocol, proofs, and evidence

[![proofs](https://github.com/sociofabric/pixie/actions/workflows/proofs.yml/badge.svg)](https://github.com/sociofabric/pixie/actions/workflows/proofs.yml)
[![vectors](https://github.com/sociofabric/pixie/actions/workflows/vectors.yml/badge.svg)](https://github.com/sociofabric/pixie/actions/workflows/vectors.yml)

Pixie is a private, on-device AI companion for staying close to the people who
matter. It makes strong claims about what a server can learn from you. This
repository is where those claims are written down precisely enough to be wrong.

Everything Pixie says in public is a statement about **what leaves your device
and what a relay can infer from it**. That is a property of a wire format and
some cryptography — not of an app — so it can be published and checked without
publishing the product. That is what this is.

## Start here

**If you have five minutes** — read [observations/](observations/). It is a
recording of one conversation as the relay experienced it, printed next to what
the two people were actually doing. No cryptography required to read it.

**If you want the claim stated precisely** —
[spec/envelope.cddl](spec/envelope.cddl) is the authoritative wire format, and
[spec/sender-unlinkability.md](spec/sender-unlinkability.md) says what the relay
can and cannot correlate.

**If you want it proved** — [proofs/](proofs/), and the badge above.

**If you think we are wrong** — [SECURITY.md](SECURITY.md). A break in the
proofs is the most interesting mail we can receive.

## What is here

### `spec/` — the normative protocol

`envelope.cddl` is the authority; where prose disagrees with it, the CDDL wins.
Alongside it: the [deniable post-quantum handshake](spec/deniable-handshake.md)
that opens a conversation, the [sender certificate](spec/sender-cert.md) that
authenticates without identifying, the [rate-limit token](spec/rate-limit-token.md)
that lets a relay throttle a user it cannot name,
[key transparency](spec/key-transparency.md) that makes key substitution
victim-detectable, and [contact discovery](spec/phone-discovery-pq.md) that
answers "which of my friends are here" without an address-book upload.

### `proofs/` — machine-checked, in three tiers

| tier | tool | what it establishes |
|---|---|---|
| symbolic | ProVerif | Dolev–Yao secrecy, injective agreement, and observational equivalence for the handshake, the sealed-sender envelope, header privacy, and key transparency |
| computational | CryptoVerif, EasyCrypt | game-based session-key secrecy and injective mutual authentication, reduced to standard assumptions |
| quantum | EasyPQC | the load-bearing reduction hops re-proved in pqRHL against a quantum (QPT) adversary, rather than lifted by hand |

One of those is worth pointing at directly.
[`proofs/ec-pq/voprf_round2_exact.ec`](proofs/ec-pq/voprf_round2_exact.ec)
closes the discovery OPRF's round-2 "chosen threshold" probe — a server picking
a rounding threshold to turn a client's output into a comparison on a secret
byte, binary-searchable across sessions. The adaptive form of that attack is now
a **theorem** (`no_threshold_leak`): against any accepting server, two witnesses
satisfying the round-2 clause produce outputs differing by a constant that does
not depend on the client's share, so the probe transmits zero bits. Sixteen
lemmas, zero `admit`, zero `axiom`.

The same file states what it does *not* close, in its own header rather than
ours: a **non-adaptive** residual remains, where a server commits in round 1 —
blind to the client's byte — to a table built from a different threshold. That
one still rests on the canary belt and the oblivious lookup, not on a proof. It
is written down there because a development that hides its own boundary is worth
less than one that marks it.

Two different gating disciplines, because the tools fail differently.

The ProVerif and CryptoVerif models are **diff-against-expected, not
grep-for-success**: every query's verdict is pinned in `proofs/expected/`, so two
opposite regressions both fail the build — a security property flipping
true → false, and a reachability probe flipping false → true. The second means
the model went vacuous and stopped proving anything at all, which is the failure
mode worth engineering against, and it is invisible to a gate that only greps for
success.

The EasyCrypt and EasyPQC developments need no pinned verdicts: both engines exit
non-zero on any open goal, so "typechecks and closes every lemma" is already a
real gate. Zero `admit`, zero `axiom` outside the explicitly abstract modules.

### `vectors/` — known-answer tests

Cross-language KATs for the handshake, the X-Wing discovery box, key
transparency, hybrid ML-DSA signatures, and the OPRF key set, plus envelope
round-trip vectors under `spec/test-vectors/`.

The key-set vector is load-bearing in a way the others are not: a client fails
closed when its recomputed digest disagrees with the one committed to the
transparency log, so a drift between two implementations of that encoding makes
an *honest* server fail every client. Treat a change to it as a version bump, not
a vector update.

### `observations/` — what the relay actually received

A recording from the live relay, rendered beside the conversation that produced
it. The only artifact here that needs no cryptography to evaluate.

## What is not here, and why

The iOS app, the relay, the Rust crates, and the agent runtime are not open
source. They are the product.

We are not going to pretend that costs you nothing, so here is the exact shape
of it:

- **You cannot run our code against these vectors.** That is not what they are
  for. They exist so someone who doubts a claim can implement the spec
  independently and check they get the same bytes — the way RFC vectors work.
  A disagreement is a bug report, and an interesting one.
- **The capture proves what our relay code does with a message, not that the
  binary serving you is that code.** Nothing here closes that gap. Only attested
  execution does, and it is not in place yet. When it is, the attestation
  material will be published here beside everything else.
- **The proofs bound what the protocol reveals, not what an operator retains.**
  Timing, sizes, and IP addresses are outside every symbolic model, and the
  models say so in their own headers rather than in a footnote.

## Checking it yourself

```bash
# symbolic + computational gate  (ProVerif 2.05, CryptoVerif 2.12, via opam)
make -C proofs all

# EasyCrypt developments  (heavier toolchain; see proofs/ec/README.md)
make -C proofs ec

# quantum, pqRHL  (needs the EasyPQC engine; recipe in proofs/ec-pq/README.md)
make -C proofs ec-pq EASYPQC=/path/to/ec.exe

# vector integrity
sha256sum -c vectors/CHECKSUMS.txt
```

CI runs the first two on every push, so the badge covers 58 of the 68
developments. The `ec-pq` tier needs an engine built from a non-mainline
EasyCrypt branch, which CI cannot reproduce; it is verified locally and run
manually. A badge should never imply more than it checked.

## This repository is a mirror

It is generated from a private monorepo, so **pull requests cannot be merged
here** — please open an issue instead, including for typos and spec bugs. Fixes
are applied upstream and appear on the next sync. Commits read `sync from
<sha>`; that sha refers to the private history and is there for traceability,
not for you to resolve.

## Licence

[Apache-2.0](LICENSE), except `vectors/` and `observations/`, which are
[CC0-1.0](LICENSE-CC0-1.0.txt) — data is only useful if you can paste it into
your own test suite without a licensing conversation. Files that can carry an
SPDX identifier do. Full reasoning in [LICENSING.md](LICENSING.md).

---

Pixie is built by Sociofabric.
