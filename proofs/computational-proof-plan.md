# Computational proof plan — forward secrecy, deniability, and the "unified" model

**Status:** PLAN. Route decision recorded 2026-07-12 → **EasyCrypt, rigorous** (game-based,
all four properties, composing with the shipped CryptoVerif proof). This doc is the spec
the EasyCrypt effort builds against; it is not itself a proof.

Scope: the deniable discovery handshake (CDH v1, `protocol/deniable-handshake.md`) — a
3-message interactive KEM+MAC deniable AKE over X-Wing (X25519 + ML-KEM-768) + HKDF + HMAC.

---

## 1. Where we are

- **`formal/cdh.cv` (CryptoVerif 2.12) — SHIPPED.** Proves **session-key secrecy** +
  **injective mutual authentication** (both directions) on the full transcript hash, under
  **IND-CCA2 KEM** (X-Wing, abstracted) + **HKDF-as-ROM** + **SUF-CMA MAC** (HMAC), with a
  concrete advantage bound and non-vacuity probes. Wired into `make formal`.
- **Forward secrecy + deniability: symbolic only.** `cdh.pv` (FS via a phase-1 leak of BOTH
  long-term keys), `cdh_secrecy.pv` (hybrid either-half PQ secrecy), `cdh_deniability.pv`
  (deniability as perfect diff-equivalence `Real(A,B) ≈ Sim(B)`).
- **Why FS is absent from `cdh.cv`:** `ss_E` (the KEM secret to the caller's *ephemeral*
  `ek_A`) is deliberately **dropped from the modeled key schedule** — it stays bound in the
  transcript hash `H` but not in the derived key — and there is **no long-term corruption
  oracle**. Without `ss_E` in the key, a thief of both long-term keys recovers everything, so
  FS is not even stateable. That omission is what this plan undoes.

## 2. The "single unified model" reality

The four properties are two different *kinds* of statement:

- **Secrecy, authentication, forward secrecy** are **trace properties** — they co-exist in one
  game / one set of correspondence + secrecy queries.
- **Deniability** is an **indistinguishability** statement — ∃ a simulator whose transcripts
  are indistinguishable from real ones, *without any secret*. That is an `equivalence` / `equiv`
  judgment, structurally distinct from a secrecy query.

**Ceiling:** one shared protocol model + assumption set, with **two query modes** (trace-property
queries for secrecy+auth+FS, one equivalence query for deniability). A literal single-query-covers-
all-four proof exists in **no** mechanized tool. We state this so we don't chase what the science
doesn't offer.

## 3. State of the art (what the field actually does)

- **PQXDH — Bhargavan, Jacomme, Kiefer, Schmidt, USENIX 2024** (Signal's KEM-based PQ handshake;
  our closest analogue). CryptoVerif proved **secrecy + mutual auth + forward secrecy in one
  game**, expressing FS as *timestamped long-term key compromise* ("security for key exchanges
  completed before this point"). Key facts we inherit:
  - They hit **our exact "blowup"** and punted the same way: the CryptoVerif model corrupts
    **long-term keys only, never ephemerals** ("each new compromise implies to completely redo
    the proof"); full ephemeral/session-independence is left to ProVerif.
  - For a PQ-sound proof they **dropped the ROM and used a PRF** for the KDF (CryptoVerif's PQ
    soundness doesn't capture the quantum ROM).
  - They had to invent a KEM binding property (**SH-CR**) and hand-prove it for Kyber to stop a
    re-encapsulation attack that plain IND-CCA permits.
  - **Deniability: left entirely open** ("we do not model or prove anything about deniability").
- **Apple PQ3 — Basin/Linker/Sasse Tamarin (USENIX 2025) + Stebila hand computational proof.**
  Also **split** (symbolic-mechanized + pen-and-paper computational). **No deployed secure
  messenger has a single mechanized computational proof of all four.**
- **Squirrel / PQ-Squirrel** (S&P 2022): a **post-quantum-sound higher-order indistinguishability
  logic** with both reachability (secrecy/auth) *and* equivalence (FS-as-strong-secrecy,
  deniability, unlinkability) in one development; KEM-KEX + PQ-X3DH case studies. Interactive
  (tactics), less automated. The one tool where FS and deniability genuinely share a logic.
- **The X-Wing win:** we **use** X-Wing, and X-Wing satisfies **MAL-BIND-K-CT and MAL-BIND-K-PK**
  (implying the full LEAK-BIND/MAL-BIND family) — which **ML-KEM alone does not**. That is exactly
  the SH-CR/binding gap PQXDH had to hand-prove for Kyber, **closed and published for our KEM**.
  We cite it instead of proving it.

## 4. The concrete FS gap in `cdh.cv` — mandatory changes (any route)

FS in the CDH handshake comes from `ss_E`: an attacker who later steals *both* long-term
discovery keys recovers `ss_H`/`ss_R` but not `ss_E` (the ephemeral secret is erased), so
`k_session = KDF(ss_H, ss_R, ss_E)` survives. To make that stateable and provable:

1. **Put `ss_E` back into the modeled KDF** (currently bound only into `H`).
2. **Add an adaptive, timestamped long-term corruption oracle** for `DK_A`/`DK_B`, plus a
   "quantum break" toggle that leaks the X25519 half — giving the PQXDH two-theorem shape:
   **classical FS** (gapCDH(X25519) + IND-CCA(ML-KEM)) and **PQ-FS** (drop the curve assumption).
3. **Switch HKDF from ROM to a PRF** for PQ-soundness.

Notes: the ephemeral-KEM transform is bounded — `ek_A` receives exactly one ciphertext, so it is
transformed once (**IND-CPA likely suffices** for the honest-session FS argument since auth is
established before `ss_E` is used; IND-CCA if the attacker injects `ct_E`). Modularize (prove
secrecy+auth first, extend to FS reusing lemmas) and lean on X-Wing binding so agreement doesn't
fight the FS transform.

**Scope caveat (honest, matches PQXDH):** computational FS here = **secrecy under long-term
compromise**. Full **ephemeral-compromise / post-compromise security stays symbolic** (`cdh.pv`) —
that is where CryptoVerif *and* PQXDH draw the line, not a corner we cut.

## 5. Deniability — the separate track

An `equivalence` proof: **real protocol ≈ simulator**. CryptoVerif can prove observational
equivalence between two processes; Squirrel/EasyCrypt do it natively. Because **PQXDH has no
computational deniability at all**, and our symbolic diff-equivalence already leads, a
*computational* deniability proof is genuinely novel — ahead of Signal's published work.

## 6. Route decision — EasyCrypt, rigorous

Chosen 2026-07-12. EasyCrypt is fully game-based and the most expressive: all four properties,
including a **simulation-based** deniability argument, machine-checked to the gold standard.

- **EasyPQC** (Barbosa et al., CCS 2021) supplies the post-quantum reasoning.
- **CV2EC** (Blanchet, Boutry et al., CSF 2024) can **export the shipped CryptoVerif proof into
  EasyCrypt** — an independent machine-check and a bootstrap for the secrecy+auth core, so the
  EasyCrypt effort composes with `cdh.cv` rather than restarting it.
- **Cost, stated honestly:** a rigorous EasyCrypt proof of a full AKE with FS + deniability is
  **person-months, heavily manual**. No slice is claimed until `easycrypt` closes it.

## 7. Feasibility / toolchain status (2026-07-12)

**EasyCrypt is NOT installed in this environment.** Present: `z3`, `cryptoverif`, `proverif`.
Missing: `easycrypt`, `why3`, and a solver portfolio (Alt-Ergo at minimum; CVC5 desirable).
The **"rigorously" gate is therefore not yet met** — a rigorous EasyCrypt proof is impossible
without first installing the toolchain (opam-based: `easycrypt` + `why3` + `alt-ergo`, then
`easycrypt why3config`). Installing it + validating on a known-good example is the first real slice.

## 8. First rigorous slice (proposal)

1. **Install + validate** the toolchain (`easycrypt`, `why3`, Alt-Ergo/CVC5); reproduce a
   known-good EasyCrypt example so the install is trustworthy before we build on it.
2. **Model the primitives as EC theories:** KDF-as-PRF, X-Wing KEM (IND-CCA + MAL-BIND), SUF-CMA MAC.
3. **Secrecy first** (parity with `cdh.cv`), then **extend to FS** with the corruption oracle,
   then the **deniability simulator**. Each step machine-checked; nothing claimed until it closes.
4. Keep the CryptoVerif `cdh.cv` as the fast gate; the EasyCrypt development is the deep proof.

## References

- PQXDH — Bhargavan, Jacomme, Kiefer, Schmidt, *Formal verification of the PQXDH post-quantum key
  agreement protocol*, USENIX Security 2024. Artifact: `github.com/Inria-Prosecco/pqxdh-analysis`.
- Apple PQ3 — Linker/Basin/Sasse, *A Formal Analysis of Apple's iMessage PQ3 Protocol*, USENIX
  Security 2025 (ePrint 2024/1395); Stebila, *Security analysis of the iMessage PQ3 protocol*.
- PQ-Squirrel — *A Logic and an Interactive Prover for the Computational Post-Quantum Security of
  Protocols*, IEEE S&P 2022 (ePrint 2022/401). `squirrel-prover.github.io`.
- X-Wing — Barbosa, Connolly, Duarte, Kaiser, Schwabe, Westerbaan, *X-Wing: The hybrid KEM you've
  been looking for* (ePrint 2024/039); `draft-connolly-cfrg-xwing-kem` (binding properties);
  *Binding Security of Combined KEMs* (ePrint 2025/1416).
- EasyPQC — Barbosa et al., *EasyPQC: Verifying Post-Quantum Cryptography*, ACM CCS 2021.
- CV2EC — Blanchet, Boutry, et al., *Getting the Best of Both Worlds* (CryptoVerif → EasyCrypt),
  CSF 2024.
