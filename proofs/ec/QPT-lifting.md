# QPT lifting — why the classical EasyCrypt reductions are a valid post-quantum guarantee

*Formalization artifact for PQFull **W4.0 (P6a-formalize)**. Companion to the 36-file
EasyCrypt corpus gated by `make -C formal ec`. Written against the protocol, the corpus, and
the EasyCrypt standard library — **not** against any prose vision document.*

---

## 0. The claim, in one sentence

Every security reduction in the CDH EasyCrypt corpus is **black-box in the adversary,
straight-line (no rewinding), and standard-model (no random oracle)** — the exact class that
Barbosa, Barthe, Fan, Grégoire, Hwang, Katz, Liao, Roy, Strub *et al.*, *"EasyPQC: Verifying
Post-Quantum Cryptography"* (ACM CCS 2021, ePrint 2021/1253) prove **lifts unchanged to
quantum polynomial-time (QPT) adversaries**. Therefore the classical machine-check that
`make -C formal ec` performs today **is** a post-quantum soundness guarantee for the AKE
reductions, conditional only on the post-quantum hardness of the base primitives (X-Wing
IND-CCA, HKDF-PRF/dual-PRF, HMAC-SUF-CMA, SHA-256 collision resistance) — which are assumed
PQ-hard, not proved here, exactly as in PQXDH (USENIX'24) and the X-Wing analysis.

This document states the argument **per reduction**, with the side-condition that places each
in the liftable class, so the guarantee is auditable rather than asserted.

---

## 1. The lifting theorem and its three side-conditions

**Barbosa et al. (CCS'21), informal.** Let `R` be a classical reduction from a game `G` to an
assumption `H`, expressed in (p)RHL as a probabilistic program that uses the adversary `A` as a
subroutine. If `R`

1. **is black-box in `A`** — `A` appears only as an abstract module invoked through its
   declared oracle interface; `R` never reads `A`'s code, state, or coins; and
2. **is straight-line** — `R` invokes each of `A`'s procedures **at most once** on the path
   that establishes the bound (no rewinding, forking, or re-execution with modified coins); and
3. **is standard-model** — no step reprograms, lazily samples on behalf of, or otherwise
   simulates a **random oracle** queried by `A` (a genuinely-random oracle; a PRF/dual-PRF
   *ideal-world lazy branch* is **not** a random oracle — it is the standard-model PRF game),

then the *same* pRHL derivation is sound when `A` ranges over QPT adversaries querying the
(classical) oracles of `G` and `H`. The quantum adversary's local computation is unconstrained;
what the side-conditions buy is that the reduction never needs to *observe* or *rewind* that
computation, so the classical relational judgement transports verbatim. EasyPQC mechanizes this
as **pqRHL** (pRHL with adversaries annotated `quantum module type`); the demonstration case
studies (PRF-MAC, FDH, GPV08) use the *same tactic vocabulary* — `byequiv; proc; sim`,
`byphoare`, `Pr[mu_split]`, `call`, `/#` — that this corpus uses.

**Why standard-model is the load-bearing condition here.** The one place classical and quantum
proofs genuinely diverge is the ROM/QROM: a classical ROM proof may reprogram the oracle or read
the adversary's query list, moves that a quantum adversary (querying in superposition) can
invalidate. This corpus **models HKDF as a standard-model PRF / dual-PRF, never as a random
oracle** (`kdf_prf.ec`, `hkdf_extract.ec`, `hkdf_expand.ec`), and models HMAC as a
standard-model SUF-CMA MAC (`mac.ec`) — deliberately, and identically to PQXDH's PQ-sound
CryptoVerif proof. So the QROM subtleties never arise: there is nothing to reprogram.

---

## 2. Corpus-wide facts (mechanically checked, not asserted)

The following hold across **all 36** files in `EC_MODELS` (verified by full read + grep;
re-checkable with the commands in §5):

| Property | Result | Evidence |
|---|---|---|
| Contains `admit` / `admitted` | **NONE** | only two comments *asserting the absence* (`cdh_eck.ec:54`, `cdh_fs.ec:23`) |
| Uses a random oracle (`PROM`/`ROM`/lazy oracle `A` queries/`reprogram`) | **NONE** | every `fmap` is a PRF ideal-world lazy branch or game bookkeeping; only "RO" strings are comments naming what is *avoided* (`cdh_fs_mq.ec:14` "no random-oracle reprogramming") |
| Rewinds / forks / re-runs the adversary | **NONE** | one `byphoare` (`cdh_eck_ms_total.ec:139`) discharged by a single-run `hoare` residual; up-to-bad and hybrid steps each run `A` once |
| Inspects adversary internals | **NONE** | every adversary is an abstract `declare module` / `(A <: ...)` used only through its interface, with `={glob A}` init-equality + `{-Mod}` separation (both black-box) |
| Property-hiding axioms | **NONE** | axioms are standard primitives only (see below) |

**The complete axiom inventory** (so "no property-hiding axiom" is checkable, not trusted):

- `kem.ec:31,32,35` — `dkg_ll`, `enc_ll`, `correctness`: standard KEM losslessness + perfect
  correctness.
- `cdh_auth_inj.ec:25` — `transcript_inj`: SHA-256 **collision-resistance**, a standard,
  PQ-standard-model primitive assumption (Grover only halves the preimage margin; SHA-256 is
  sized for it).
- `cdh_fs_hkdf.ec:40` — `ksess_is_hkdf`: a **definitional** RFC-5869 identity (the session key
  *equals* its HKDF expression), not a hiding assumption.
- `declare axiom` hypotheses — `La` (`cdh_eck_nsession.ec:64`) and `A_ll`
  (`cdh_eck_ssh_uptobad.ec:85`, `cdh_eck_ssr_uptobad.ec:40`, `cdh_eck_ss_total.ec:89`): these
  are adversary **losslessness / termination** hypotheses, the direct analogue of the EasyCrypt
  standard library's own `dD_ll` in `PRP.eca`. They constrain *the adversary's well-formedness*,
  not the *security property* — and losslessness is preserved under the QPT lift.

Nothing in the corpus falls outside the liftable class. That is the whole result.

---

## 3. Per-file classification

`ROM? / Rewind? / Admit?` are **NO for all 36 files** (§2), so they are not repeated per row.
"BB" = black-box adversary; "N/A" = the file declares no adversary module. Category ∈
{ASSUMPTION (the base primitives — nothing to lift), REDUCTION (a game-hop that lifts),
AGGREGATE (composes reduction bounds), DENIABILITY (IT-exact, already quantum-sound), MODEL
(definition / plumbing / bridge — no security claim)}.

| # | File | Category | Lifts? | Note |
|---|------|----------|--------|------|
| 1 | `kdf_prf` | ASSUMPTION | base | KDF-as-PRF game; Real vs lazy-map **PRF-ideal** (not RO) |
| 2 | `kem` | ASSUMPTION | base | IND-CCA + CCA-ROR + MAL-BIND-K-CT games |
| 3 | `mac` | ASSUMPTION | base | SUF-CMA + determinism (the deniability lever) |
| 4 | `cdh_proto` | MODEL | n/a | clone+glue of Kem/Kdf/Mac; honest-run correctness |
| 5 | `cdh_deniability` | DENIABILITY | **already QS** | two **perfect** `equiv Real ~ Sim`, probability-0 ⇒ information-theoretic |
| 6 | `hkdf_extract` | ASSUMPTION | base | dual-PRF; single↔multi-query via straight-line `byequiv` |
| 7 | `hkdf_expand` | ASSUMPTION | base | PRF; single↔multi-query via straight-line `byequiv` |
| 8 | `hkdf_decomp` | REDUCTION | ✅ BB | KDF-PRF ≤ dualPRF(Extract)+PRF(Expand); `RedX`/`RedE` call `A` once; `byequiv`+`ler_dist_add` |
| 9 | `cdh_fs_hkdf` | MODEL | n/a | 3 `Hkdf_decomp` clones + RFC-5869 definitional bridge |
| 10 | `xwing_hybrid` | ASSUMPTION | base | X-Wing either-half = 2 dual-PRF clones; component IND-CCA assumed+cited |
| 11 | `kem_stdlib_bridge` | MODEL (link) | ✅ BB | operator-KEM ↔ EC-stdlib KEM theory; straight-line `byequiv` linking |
| 12 | `cdh_fs` | REDUCTION | ✅ BB | FS ≤ positional-PRF; `Red` calls `A` once; `byequiv` |
| 13 | `cdh_fs_cca` | REDUCTION | ✅ BB | IND-CCA hop, challenge at ephemeral, no decaps queries; `byequiv` |
| 14 | `cdh_fs_full` | AGGREGATE | ✅ BB | own PRF hop + imported IND-CCA; triangle |
| 15 | `slot_fs` | REDUCTION | ✅ BB | generic slot: IND-CCA hop + PRF hop + triangle (the P6a spike target) |
| 16 | `cdh_fs_slots` | MODEL | n/a | 3 `Slot_fs` clones (single-key) |
| 17 | `cdh_fs_mq` | MODEL | n/a | 3 `Slot_fs` clones (triple output); header: "no random-oracle reprogramming" |
| 18 | `cdh_auth` | MODEL (soundness) | **already QS** | MAC-determinism soundness; deterministic/IT-exact, no game-hop |
| 19 | `cdh_auth_inj` | ASSUMPTION + soundness | base | `transcript_inj` (CR) + deterministic injectivity lemmas |
| 20 | `cdh_auth_bind` | REDUCTION | ✅ BB | re-encap event → MAL-BIND-K-CT; `RedBind` forwards witness; `byequiv;call(_:true)` |
| 21 | `cdh_eck` | MODEL | n/a | eCK freshness predicate; `eck_fs_slot = exact forward_secrecy` |
| 22 | `cdh_eck_full` | AGGREGATE | ✅ BB | `eck_secure_{E,H,R} = exact SlotX.forward_secrecy` + freshness bridge |
| 23 | `cdh_eck_multi` | REDUCTION | ✅ BB | two-session hybrid (`R2`); `byequiv`; `A` run once |
| 24 | `cdh_eck_nsession` | REDUCTION | ✅ BB | N-session hybrid `IND1_INDn`; `declare axiom La` (loss); `A` run once |
| 25 | `cdh_eck_game` | REDUCTION | ✅ BB | explicit-oracle eCK (ss_E); `byequiv` oracle-eq invariant → SlotE |
| 26 | `cdh_eck_game_hr` | REDUCTION | ✅ BB | eCK ss_H + ss_R cases; `byequiv` → SlotH/SlotR |
| 27 | `cdh_eck_game_full` | MODEL | n/a | the full adaptive multi-session eCK **experiment definition** (target game) |
| 28 | `cdh_eck_ms_reduce` | REDUCTION | ✅ BB | batch-schedule; `RedK` plants KEM challenge; `byequiv;sim`+`ler_dist_add` |
| 29 | `cdh_eck_ms_total` | AGGREGATE | ✅ BB | guess-session via `EventPartitioning`; `byphoare→hoare` residual=0; `ler_sum` |
| 30 | `cdh_eck_adaptive` | REDUCTION | ✅ BB | fully-adaptive session-oracle game; `RedF` plants at `gt`-th `session()`; `byequiv;sim` |
| 31 | `cdh_eck_ssh_planted` | REDUCTION | ✅ BB | ss_H planting coupling `genH_real` (manual relational, `A` not invoked) |
| 32 | `cdh_eck_ssh_uptobad` | REDUCTION (up-to-bad) | ✅ BB | `RedH`; `call(_:bad,inv,badinv)` = **single** `A` run; `declare axiom A_ll` |
| 33 | `cdh_eck_ssr_planted` | REDUCTION | ✅ BB | ss_R analogue `genR_real`; same straight-line coupling |
| 34 | `cdh_eck_ssr_uptobad` | REDUCTION (up-to-bad) | ✅ BB | `RedR`; single `A` run; `declare axiom A_ll` |
| 35 | `cdh_eck_ss_total` | AGGREGATE | ✅ BB | freshness case-split (`Pr[mu_split]`×2) + guess-session; e1/e2/e3 = up-to-bad `byequiv` |
| 36 | `cdh_cv_link` | AGGREGATE (link) | ✅ BB | `cv_secrecy_in_ec = exact eck_secure_R`; re-exposes eCK ss_R as the CryptoVerif-linkage witness |

**Tally.** 15 primary reductions + 5 aggregates + 1 stdlib-link + the 3 assumption files'
internal single↔multi-query `byequiv`s all satisfy the three side-conditions ⇒ **lift**. 6
assumption files (+1 CR axiom) are the **base** (PQ hardness assumed/cited, not lifted). 1
deniability file + 2 deterministic-soundness files are **information-theoretic / already
quantum-sound**. 7 model/definition files carry **no security claim to lift**. No exceptions.

---

## 4. Three constructs a reviewer will flag — and why none breaks lifting

1. **Up-to-bad** (`cdh_eck_ssh_uptobad`, `cdh_eck_ssr_uptobad`, and the `e1/e2/e3` steps of
   `cdh_eck_ss_total`). EasyCrypt's 3-argument `call (_: BAD, INV, SYNC)` — the pattern lifted
   from the standard library's `PRP.eca:450` — runs the adversary **once**, comparing two games
   that agree until a bad event. It is a straight-line relational step, **not** a rewind. Lifts.
2. **Guess-the-session hybrids** (`cdh_eck_nsession`, `cdh_eck_multi`, and the
   `EventPartitioning` totalization in `cdh_eck_ms_total` / `cdh_eck_ss_total`). The reduction
   samples a random target index and runs `A` **once**, embedding the challenge at that index; the
   `1/q` guessing loss is a multiplicative factor on a straight-line, black-box reduction. This
   is exactly the hybrid form EasyPQC lifts (it is standard in the GPV08 case study). Lifts.
3. **`declare axiom La` / `A_ll`.** Adversary **losslessness/termination** hypotheses — the
   analogue of the stdlib `dD_ll`. They are hypotheses *about the adversary's well-formedness*
   (it halts with probability 1), preserved under the QPT lift, **not** assumptions about the
   security property. They hide nothing.

The single genuinely information-theoretic result — **deniability** (`cdh_deniability.ec`, two
probability-0 `equiv Real ~ Sim`) — needs **no** lift at all: a probability-0 equivalence holds
against an *unbounded* judge, hence *a fortiori* a quantum one. This is the tier-1 observation in
the EasyPQC assessment: deniability is quantum-sound today, unconditionally.

---

## 5. How to re-check this artifact

```sh
# 1. The gate still passes (36 files typecheck + all lemmas close):
make -C formal ec

# 2. No admits anywhere:
grep -rniE '\badmit(ted)?\b' formal/ec/*.ec        # only the two "not admitted" comments

# 3. No random oracle. Three COMMENT hits, all benign: two avoidance notes
#    (hkdf_extract.ec:12, cdh_fs_mq.ec:14) + one naming the IND-CCA real-or-
#    random CHALLENGE oracle "KemChal.chal" (cdh_eck_ms_reduce.ec:190) — a
#    standard-model challenge provider, NOT a hash-modeled-as-RO the adversary
#    queries. No `require ... PROM`, no `reprogram`, no lazily-sampled oracle
#    exposed to the adversary anywhere.
grep -rniE '\b(PROM|reprogram|random.?oracle)\b' formal/ec/*.ec

# 4. The full axiom inventory (cross-check against §2):
grep -rnE '^\s*(declare\s+)?axiom' formal/ec/*.ec
```

If any of (2)–(4) grows a new hit, this classification must be re-derived before the QPT claim
is re-asserted — a new `admit`, a real random oracle, or a property-hiding axiom would each be a
genuine exception to the liftable class.

---

## 6. Honest scope — what this artifact does and does not establish

**Does establish.** Conditional on the PQ hardness of the base primitives (X-Wing IND-CCA under
MLWE + DH, HKDF-PRF/dual-PRF, HMAC-SUF-CMA, SHA-256 CR — all standard-model, all sized for
Grover), the classical EasyCrypt machine-check of the CDH AKE reductions (secrecy, forward
secrecy, mutual authentication, the full multi-session eCK bound) is a **valid guarantee against
QPT adversaries**, by the EasyPQC lifting theorem, because every reduction is verified here to be
black-box + straight-line + standard-model. Deniability is unconditionally quantum-sound
(information-theoretic).

**Now machine-checked per hop shape, not paper-argued — ALL eight shapes.** The EasyPQC engine is
built (bespoke OCaml 4.14 / Why3 1.6 switch), and **every distinct reduction hop shape in the corpus
is machine-checked against a QPT adversary** under `make -C formal ec-pq` (8 files in
[`../ec-pq/`](../ec-pq/)): KEM real-or-random (`slot_fs_qpt`), PRF/KDF (`prf_qpt`), MAC SUF-CMA
(`mac_qpt`), signature EUF-CMA (`sig_qpt`), AEAD IND-CPA (`aead_qpt`), Module-SIS+MLWE
(`lattice_qpt`), the guess/hybrid embedding (`hybrid_qpt`), and the **up-to-bad fundamental lemma**
(`uptobad_qpt`). The corpus's ~20 reductions/aggregates each instantiate one of these shapes or
COMPOSE them (the aggregates are telescoping/triangle inequalities — adversary-independent real
arithmetic that lifts trivially), so the class membership this document asserts is now
*machine-verified per shape*, with **nothing left paper-argued**. The up-to-bad shape
(`ssh_uptobad`/`ssr_uptobad`'s 3-argument `call (_: BAD, INV, SYNC)`) was the last to land: it needed
a **goal-visible interactive EasyPQC session** (`ec.exe cli -emacs`) to read the exact subgoals the
tactic generates — see `../ec-pq/README.md` for the reproducible recipe. The honest phrasing is
therefore: *"every reduction hop shape is machine-checked under QPT semantics; the aggregates compose
those bounds by adversary-independent arithmetic; deniability is information-theoretic."* The two
caveats that survive by construction are the usual ones: proofs are of the protocol *models*
(model↔implementation correspondence remains review-based), and the base-primitive PQ hardness is
assumed, not proved.
