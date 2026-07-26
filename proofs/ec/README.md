# EasyCrypt computational track — CDH handshake

Game-based, machine-checked computational proofs of the deniable discovery
handshake (CDH v1, `protocol/deniable-handshake.md`). This is the **deep**
computational proof track chosen 2026-07-12 (see `formal/computational-proof-plan.md`);
it complements — and does not replace — the fast CryptoVerif gate `formal/cdh.cv`
(session-key secrecy + injective mutual auth) and the ProVerif symbolic models.

**Why EasyCrypt and not just CryptoVerif:** the four target properties (secrecy,
authentication, **forward secrecy**, **deniability**) need both trace-property and
indistinguishability reasoning, and FS requires putting the ephemeral secret `ss_E`
back into the modeled key schedule under an adaptive long-term corruption oracle —
the case CryptoVerif's PQXDH-style proof scopes out. EasyCrypt expresses all of it,
including a simulation-based deniability argument, to the reductionist gold standard.

## Status

Every file below is machine-checked (`make ec` green). Nothing is claimed beyond
what `easycrypt` closes; each file's header states its own scope and frontier.

**Primitive assumptions**

| File | What it establishes | Checked |
|---|---|---|
| `kdf_prf.ec` | KDF-as-PRF (real vs ideal, lazy-RO) — the lever computational FS turns on. **No longer a monolithic assumption:** discharged from HKDF's construction by the decomposition below | ✅ |
| `hkdf_extract.ec` | **HKDF-Extract as a DUAL-PRF** — the *swapped* HMAC direction (secret in the IKM, public salt); Bellare / Krawczyk TLS-1.3 assumption. Standard-model ⇒ PQ-sound. Canonical **multi-query** oracle form (`MQIND`) is primary; the single-query challenge form is **derived** from it (`sq_eq_mq`: single-query = the one-query instance) | ✅ |
| `hkdf_expand.ec` | **HKDF-Expand as a PRF** — HMAC keyed on the PRK. Canonical **multi-query** oracle form (`MQEIND`) is primary (captures expanding one PRK at the three purpose labels directly); the single-query challenge form is **derived** from it (`esq_eq_mq`) | ✅ |
| `kem.ec` | Abstract KEM (X-Wing): perfect correctness + **IND-CCA** + **MAL-BIND-K-CT** (the binding X-Wing has, ML-KEM lacks; closes re-encapsulation) | ✅ |
| `mac.ec` | Deterministic MAC (HMAC): **SUF-CMA** + determinism (load-bearing for perfect deniability) | ✅ |

**Protocol model + the four properties**

| File | Property | Result | Checked |
|---|---|---|---|
| `cdh_proto.ec` | Model + correctness | Type-glued KEM/KDF/MAC; key schedule; honest run: both parties agree, `tau_B` verifies | ✅ |
| `cdh_deniability.ec` | **Deniability** | **Mutual PERFECT** (`Sim_A` and `Sim_B` = exact distribution equivalence, accuser's secret in view) ⇒ immune to any judge, classical or quantum | ✅ |
| `cdh_fs.ec` | Forward secrecy — PRF step | Session-key advantage **= positional-PRF advantage** under one hidden secret | ✅ |
| `cdh_fs_cca.ec` | Forward secrecy — IND-CCA step | Honest `ss_E` ~ uniform, **reduced to X-Wing IND-CCA** (challenge planted at the ephemeral, no decaps queries); discharges `cdh_fs`'s uniformity assumption | ✅ |
| `cdh_fs_full.ec` | **Forward secrecy — COMBINED** | `\|Pr[session key real] − Pr[random]\| ≤ IND-CCA + KDF-PRF`, no uniformity assumption; both long-term keys corrupted (handed to the distinguisher), ephemeral erased | ✅ |
| `slot_fs.ec` | FS slot theorem (generalized) | Abstract: for a challenge secret at ANY position (any output type), session-key advantage ≤ IND-CCA + PRF | ✅ |
| `cdh_fs_slots.ec` | **FS — all 3 slots** | Instantiates `SlotE`/`SlotH`/`SlotR`: whichever secret survives (`ss_E`, `ss_H`, or `ss_R`), advantage ≤ IND-CCA + PRF — the complete AND-structure | ✅ |
| `cdh_fs_mq.ec` | **Multi-query FS** | Triple `(k_confA, k_confB, k_sess)` jointly pseudorandom ⇒ `k_sess` random even when `tau_A`/`tau_B` revealed | ✅ |
| `hkdf_decomp.ec` | **HKDF decomposition** | The positional KDF-PRF advantage (surviving secret uniform ⇒ session key ~ random) `≤ dual-PRF(Extract) + PRF(Expand)` — HKDF's two HMAC halves, no monolithic KDF (`fs_decomp`); `fs_decomp_canonical` restates it with BOTH halves in their **canonical multi-query** form (Extract dual-PRF + Expand PRF) | ✅ |
| `cdh_fs_hkdf.ec` | **FS via HKDF, all 3 slots** | Instantiates `hkdf_decomp` for ss_E/ss_H/ss_R; each slot's session-key FS `≤ dual-PRF(Extract) + PRF(Expand)`, bridged to the real `k_sess` by HKDF's definition | ✅ |
| `xwing_hybrid.ec` | **X-Wing classical/PQ split** | The SHA3 combiner as a dual-PRF, cloned per half: `xwing_classical` (X25519 slot) / `xwing_pq` (ML-KEM slot) — the combined secret is pseudorandom if EITHER component is (PQXDH Thm 2/Thm 3 shape); component IND-CCA inherited from the X-Wing paper | ✅ |
| `kem_stdlib_bridge.ec` | **Peer-trust bridge** | Our operator KEM instantiates the EC-stdlib `KeyEncapsulationMechanisms.Scheme`; `kemscheme_correct` (stdlib Correctness) + `cca_ror_is_stdlib` (our CCA_ROR advantage = stdlib `IND_CCA_P` advantage) — the abstract game we reduce to IS the recognized stdlib game | ✅ |
| `cdh_eck.ec` | eCK model | Freshness predicate `fresh = !(getH ∧ getR ∧ getE)`; `fresh ⇒ surviving secret` | ✅ |
| `cdh_eck_full.ec` | **eCK — all cases** | `eck_secure_E/H/R`: each surviving-secret case bounded by IND-CCA + PRF; freshness ⇒ one applies | ✅ |
| `cdh_eck_multi.ec` | Multi-session — step | Hybrid step: one session's key replaced ≤ single-session `forward_secrecy` | ✅ |
| `cdh_eck_nsession.ec` | **Multi-session — closed form** | Via `Hybrid.ec` `IND1_INDn`: **N-session FS advantage = q × single-session hybrid**, ∀q ⇒ ≤ q·(IND-CCA + PRF) | ✅ |
| `cdh_eck_game.ec` | **eCK oracle game — ss_E** | Explicit-oracle experiment: `corruptH`/`corruptR` (both long-term stolen) + real/random `test`; `eck_secure_E` reduces it to `SlotE.forward_secrecy` | ✅ |
| `cdh_eck_game_hr.ec` | **eCK oracle game — ss_H/ss_R + freshness** | `corruptR`/`corruptH` + `revealE` cases → `SlotH`/`SlotR.forward_secrecy`; `fresh = !(gotH∧gotR∧gotE)` with `fresh_has_surviving_case` selecting the applicable case | ✅ |
| `cdh_eck_game_full.ec` | **FULL adaptive multi-session eCK game (MODEL)** | The comprehensive experiment: a party set with SHARED long-term keys, a session store, adaptive `session`/`corrupt`/`revealEph`/`revealKey`/`test` oracles, and the runtime freshness predicate `ms_fresh`; advantage over `b ∧ fresh`. `ms_fresh_survivor` + `ms_fresh_honest` anchor it | ✅ |
| `cdh_eck_ms_reduce.ec` | **Multi-session eCK FS — PROVED, all 3 cases** | The batch-schedule multi-session game (shared long-term keys, adaptive corrupt/revealEph/revealKey/Test, both long-term keys corruptible) with `eck_ms_ssE`/`eck_ms_ssH`/`eck_ms_ssR`: for each surviving secret, the tested-session advantage `≤ KEM-real-or-random(RedK, KemIdeal{E,H,R}) + KDF-PRF hop`, both concrete reduction advantages (as `SlotE.forward_secrecy` leaves IND-CCA + PRF). Proof spine `build_eq`/`plant_gen`/`red_real` — the interactive reduction, **eager/lazy sampling wall dissolved by a lazy side-effecting oracle**. Every secret is caller-encapsulated ⇒ no decapsulation oracle. Multi-session analogue of `cdh_fs_slots.ec` | ✅ |
| `cdh_eck_ms_total.ec` | **Total advantage over ALL test sessions** | Aggregates the per-session bounds into ONE whole-game theorem `eck_ms_total`: the eCK advantage where the adversary tests any session is `≤ Σ_{t∈[0,q)} (KEM-real-or-random_t + KDF-PRF-hop_t)` — the standard guess-the-session q factor, mechanized over the batch game via `EventPartitioning` (`partition_main`: `Pr[main:res] = Σ_t Pr[main:res∧tsid=t]`, residual killed by `tsid_in_range` — a win tests a session in `[0,q)`; `genall_pres`/`build_pres` supporting invariants). No admits, no new assumptions | ✅ |
| `cdh_auth.ec` | Authentication — soundness | A verifying tag is *uniquely* the honest tag (MAC determinism), pinning the peer's transcript | ✅ |
| `cdh_auth_inj.ec` | **Injective agreement** | Transcript CR + `correlation_id` freshness ⇒ distinct sessions, distinct tags; caller-accept ⇒ unique callee-run; unforgeability = SUF-CMA | ✅ |
| `cdh_auth_bind.ec` | **Re-encapsulation resistance (2nd-order, optional)** | `reenc_reduces_to_binding`: a re-encapsulation collision ⇒ MAL-BIND-K-CT win. **Defense-in-depth, NOT required** — transcript CR (cdh_auth_inj) already closes this path; binding is a belt-and-suspenders backstop so it doesn't rest on SHA-256 CR alone | ✅ |
| `cdh_cv_link.ec` | **CV ↔ EC linkage** | `cv_secrecy_in_ec`: cdh.cv's conservative (ss_E-dropped, ROM) secrecy IS the EC ss_R-surviving case with ss_E revealed — EC subsumes + strengthens it. Full map: `formal/CV-EC-correspondence.md` | ✅ |

**Status — all four properties, single- and multi-session** (no admits anywhere):

- **Deniability — COMPLETE**, strongest notion: mutual, perfect, quantum-immune (`cdh_deniability.ec`).
- **Forward secrecy — COMPLETE**: reduced to **X-Wing IND-CCA + KDF-PRF** for *every* surviving-secret
  slot (`cdh_fs_slots.ec`, the full eCK AND-structure), multi-query (revealed tags, `cdh_fs_mq.ec`),
  and **∀N sessions** in closed form (`cdh_eck_nsession.ec` via the Hybrid argument). The KDF-PRF
  lever is itself **decomposed into HKDF's construction** — `dual-PRF(Extract) + PRF(Expand)` for all
  three slots (`hkdf_decomp.ec`, `cdh_fs_hkdf.ec`) — so FS rests only on the two HMAC-level assumptions
  HKDF is defined from, not a monolithic KDF-PRF (the TLS-1.3 / MLS key-schedule bar; standard-model,
  PQ-sound).
- **eCK security — COMPLETE**: freshness ⇒ session key ≈ random, all three cases (`cdh_eck_full.ec`),
  now also as an **explicit-oracle eCK GAME** — `corrupt`/`reveal` oracles + real/random `test` +
  freshness predicate — reduced to `SlotE/H/R.forward_secrecy` (`cdh_eck_game.ec`, `cdh_eck_game_hr.ec`).
  Scope: single-session, decomposed by surviving secret; active `Send` is subsumed by IND-CCA's decaps
  oracle; multiplicity rides the N-session hybrid (`cdh_eck_nsession.ec`).
- **Authentication — COMPLETE**: acceptance soundness (`cdh_auth.ec`) + injective multi-session
  correspondence, unforgeability reduced to SUF-CMA (`cdh_auth_inj.ec`); re-encapsulation closed
  **twice** — by transcript CR and, independently, by X-Wing MAL-BIND-K-CT (`cdh_auth_bind.ec`).
- **Post-quantum** — the X-Wing classical/PQ either-half split is mechanized (`xwing_hybrid.ec`).
- **Peer trust** — our KEM's IND-CCA game is certified equal to the EC-stdlib IND-CCA game
  (`kem_stdlib_bridge.ec`).
- **Secrecy** rides the FS reduction (the no-corruption case); it subsumes cdh.cv's computational
  secrecy (`cdh_cv_link.ec`, `formal/CV-EC-correspondence.md`).

Primitive assumptions (each standard or published-and-true for our primitives): X-Wing **IND-CCA**
+ **MAL-BIND-K-CT**, HMAC **SUF-CMA**, HKDF-**Extract dual-PRF** + HKDF-**Expand PRF** (the two HMAC
halves HKDF is built from — the monolithic "HKDF PRF" is now a *derived* result, `hkdf_decomp.ec`),
SHA-256 transcript collision-resistance.

Scope caveat (honest, matches PQXDH): the computational-FS regime is secrecy under compromise
reduced to KEM IND-CCA + KDF-PRF; PCS/healing is a ratchet property, out of scope by construction.

## Toolchain (validated 2026-07-12)

- **EasyCrypt** dev (git master), opam-pinned:
  `opam pin -y add easycrypt https://github.com/EasyCrypt/easycrypt.git`
  (not in the default opam repo — must be pinned from source; builds on OCaml 5.5).
- **why3** (pulled as an EasyCrypt dependency).
- **SMT backend: Z3 4.14.1** (registered via `easycrypt why3config`). why3 warns the
  exact version isn't in its recognized list but drives it fine.
  - `alt-ergo` is *not* installed here (its opam fetch failed); Z3 carries the
    current goals. Add `alt-ergo` / `cvc5` if a future lemma needs a second solver.
- Config written to `~/.config/easycrypt/why3.conf`.

## Running

```sh
make -C formal ec          # typecheck every ec/*.ec; fails on any open goal
easycrypt formal/ec/kdf_prf.ec   # a single file
```

`easycrypt` exits non-zero on any unclosed goal, so the exit-code check in the
`ec` Makefile target is a genuine gate — no expected-verdict diffing needed.
`make ec` is intentionally **not** part of `make formal` (the 13/13
ProVerif+CryptoVerif gate must not depend on this heavier toolchain).
