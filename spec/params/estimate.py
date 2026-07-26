#!/usr/bin/env sage
# SPDX-License-Identifier: Apache-2.0
# -*- coding: utf-8 -*-
"""
Lattice-estimator sign-off for every bespoke lattice instance in the discovery /
messaging stack. This is the PRODUCTION GATE referenced by the ⚠ SECURITY notes
in pixie-oprf, pixie-pir, pixie-otext and relay-svc/pool.rs.

Run under SageMath with the Albrecht et al. lattice-estimator on the path:

    git clone https://github.com/malb/lattice-estimator
    cd lattice-estimator && sage estimate.py            # this file, copied in
    #   — or —  (native arm64 Sage via conda avoids the Rosetta FLINT SIGILL)
    conda create -y -n sageest -c conda-forge sage
    conda run -n sageest python -c "import sys; sys.path.insert(0,'lattice-estimator'); ..."

Each instance is modelled with the EXACT distributions the Rust code samples
(secret + error). We report the BKZ blocksize β of the cheapest attack and derive
BOTH core-SVP cost figures from it:
    classical core-SVP = 0.292·β      quantum core-SVP = 0.265·β   (ADPS16)
plus the realistic MATZOV cost. The GATE is the strict **quantum** core-SVP ≥ 128
(0.265·β) — the conservative HNDL bar the discovery params commit to; the earlier
gate checked only the classical figure, which passed instances (FrodoPIR n=1536,
BFV M=2048) whose quantum figure was ~116-119, below target.

Instances that must clear the bar (params = what the code actually ships):

  1. F_s PRF (presence_id)   Ring-LWR   n=512,  q=2^16, p=2^8
  2. BFV OLE (round 1)       Ring-LWE   M=4096, Q=2^42, t=2^16   (ring DECOUPLED from PRF N=512)
  3. FrodoPIR (bulk lookup)  LWE        n=1728, q=2^32, eta=2
  4. Silent-OT regular-LPN   LPN        (Ferret dual — see note; LWE estimator is the wrong tool)

# Recorded run (native arm64 SageMath + lattice-estimator @ malb, 2026-07-19)
#   instance          β        classical   QUANTUM(gate)   MATZOV
#   F_s Ring-LWR       (bkw)    ≫128        ≫128            ~446
#   BFV OLE M=4096     1085     ~316.8      ~287.5          higher
#   FrodoPIR n=1728    512      ~149.5      ~135.7          higher
#
# Recorded run (SageMath 10.9 conda `sageest` + lattice-estimator @ malb HEAD, 2026-07-20)
#   — the two LaBRADOR proof-system rows, run for the FIRST time (rows 5/6 were
#   added after the 2026-07-19 run; the `length=`→`length_bound=` kwarg rename in
#   the estimator's SIS API is the fix applied above). Rough-β only (no MATZOV
#   column for these; core-SVP β is the cross-primitive gate figure).
#   instance                β        classical   QUANTUM(gate)   verdict
#   labrador MSIS commit     1752.0   ~511.6      ~464.3          PASS (≫128 — matches the
#                                                                 analytic crossover note below:
#                                                                 ‖z‖₂~2^21.5 ≪ 2^33 threshold)
#   labrador MLWE hiding     669.0    ~195.3      ~177.3          PASS (rank=96 ⇒ n=6144; the
#     (rank=96, n=6144)                                           "hiding rank must be LARGE"
#                                                                 lever — rank≈κ would FAIL)
#   Both clear the quantum-128 bar; the ZK-hiding rank (96) is the load-bearing
#   choice, confirmed here rather than assumed. Run under a 16 GB RSS watchdog,
#   single-instance, ~4 s each (rough β) — no MATZOV full sweep (that is the
#   memory-heavy path and is unnecessary for the core-SVP gate figure).
#
# HOW THESE PARAMS WERE FOUND (do not "simplify" them back):
#   * A real estimator run caught two sub-128 vulns the analytic heuristic missed:
#       BFV OLE @ N=512,Q=2^50 was ~12-bit core-SVP; FrodoPIR @ n=1024 was ~74-bit.
#     First fix (2026-07-18) cleared the CLASSICAL 128 bar (BFV M=2048/Q=2^42 = 130.8,
#     FrodoPIR n=1536 = 128.3). An audit then flagged that the QUANTUM core-SVP
#     (0.265·β) of those was only ~119 / ~116 — below the doc-promised quantum bar.
#   * Second fix (2026-07-19) raises to the QUANTUM ≥128 bar: BFV M=2048->4096
#     (M=2048 cannot reach quantum 128 at any correctness-safe Q; Q stays 2^42 — the
#     decryption-noise budget depends on N=512, not M, so correctness margin is
#     unchanged), FrodoPIR n=1536->1728 (~135.7 quantum, a comfortable margin over 128
#     rather than the razor-thin n=1664=129.3).
#   * The BFV error MUST be modelled as CBD(3) (what the code samples), NOT a wider
#     Gaussian, which over-estimates security ~3-7 bits.
"""

import sys
import math

try:
    from estimator import LWE, ND, RC
    from estimator.lwe_parameters import LWEParameters
except Exception as e:  # pragma: no cover - tooling gate
    print("This script requires SageMath + the lattice-estimator on PYTHONPATH.")
    print("  git clone https://github.com/malb/lattice-estimator")
    print("Underlying import error:", e)
    sys.exit(2)

# The Module-SIS binding of the LaBRADOR Ajtai commitment is a genuine SIS
# instance (find a short nonzero kernel vector), not LWE, so it needs the
# estimator's SIS support. Kept in a nested try so an older estimator without
# the SIS module still loads (the SIS row then self-reports as un-gateable
# rather than crashing the whole gate).
try:
    from estimator import SIS
    from estimator.sis_parameters import SISParameters
    _HAVE_SIS = True
except Exception:  # pragma: no cover - older estimator w/o SIS module
    _HAVE_SIS = False

# The gate is the QUANTUM core-SVP (0.265·β). ADPS16 core-SVP constants:
QUANTUM_TARGET = 128
CLASSICAL_C = 0.292
QUANTUM_C = 0.265


def _beta_of(est):
    """Blocksize β of the cheapest attack; None if the cheapest is non-lattice (bkw)."""
    best = min(est.values(), key=lambda r: float(r["rop"]))
    for k in ("beta", "b"):
        try:
            return float(best[k]), best
        except Exception:
            continue
    return None, best


def report(name, params, target=QUANTUM_TARGET):
    rough = LWE.estimate.rough(params, quiet=True)
    beta, best = _beta_of(rough)
    if beta is not None:
        classical = CLASSICAL_C * beta
        quantum = QUANTUM_C * beta
        bstr = f"β={beta:6.1f}"
    else:
        # non-lattice cheapest attack (e.g. bkw) — use its rop directly; F_s only.
        classical = quantum = math.log2(float(best["rop"]))
        bstr = "β=  n/a"
    matzov = LWE.estimate(params, red_cost_model=RC.MATZOV)
    mb = math.log2(float(min(matzov.values(), key=lambda r: float(r["rop"]))["rop"]))
    ok = quantum >= target
    print(f"[{'PASS' if ok else 'FAIL'}] {name:26s} {bstr}  classical~{classical:6.1f}  "
          f"QUANTUM~{quantum:6.1f}  MATZOV~{mb:6.1f}  (gate: quantum>={target})")
    return ok


def report_sis(name, params, target=QUANTUM_TARGET):
    """Same quantum core-SVP gate as report(), for a bona-fide SIS instance
    (short-kernel search) rather than an LWE decision instance. Derives β from
    the cheapest lattice attack the estimator finds and applies 0.265·β >= 128.
    No MATZOV column: MATZOV's refined cost model is an LWE red-cost model; the
    core-SVP β is the cross-primitive figure the whole gate is stated in."""
    if not _HAVE_SIS:
        print(f"[NOTE] {name:26s} estimator SIS module unavailable — upgrade "
              "lattice-estimator to gate this row")
        return False
    est = SIS.estimate(params, quiet=True)
    beta, best = _beta_of(est)
    if beta is None:
        # No lattice β (e.g. a combinatorial cheapest attack) — fall back to the
        # raw bit-cost, mirroring report()'s non-lattice branch.
        cost = math.log2(float(best["rop"]))
        classical = quantum = cost
        bstr = "β=  n/a"
    else:
        classical = CLASSICAL_C * beta
        quantum = QUANTUM_C * beta
        bstr = f"β={beta:6.1f}"
    ok = quantum >= target
    print(f"[{'PASS' if ok else 'FAIL'}] {name:26s} {bstr}  classical~{classical:6.1f}  "
          f"QUANTUM~{quantum:6.1f}  (gate: quantum>={target})")
    return ok


# ---------------------------------------------------------------------------
# LaBRADOR proof-ring parameters (backend/pixie-labrador/src/params.rs,
# commit.rs). R = Z_p[X]/(X^64+1), p = ∏PRIMES ≈ 2^94.6 (three ~2^32 RNS
# primes), commitment rank κ = DEFAULT_KAPPA = 10.
# ---------------------------------------------------------------------------
LAB_PRIMES = (4_294_966_769, 3_221_224_913, 2_147_483_249)
LAB_Q = LAB_PRIMES[0] * LAB_PRIMES[1] * LAB_PRIMES[2]   # ∏PRIMES ≈ 2^94.6
LAB_D = 64                 # ring degree (params.rs::D)
LAB_KAPPA = 10             # commitment module rank (commit.rs::DEFAULT_KAPPA)
LAB_N = 2048               # representative witness column count (n ring elems)
# Per-variable ∞-norm bound the extractor guarantees on a short witness
# (relation.rs norm_bounds; the OLE-style relations allocate 1<<12, prove.rs
# caps absurd/unbounded vars at 1<<40). This is the load-bearing figure for the
# binding solution norm; the AUTHORITATIVE value is the proof's norm ledger.
LAB_WITNESS_INF = 1 << 12


def main():
    ok = True

    # 1. F_s Ring-LWR: n=512, q=2^16, secret uniform mod q, LWR rounding error
    #    ~ uniform half-width q/(2p)=2^7 (symmetric, µ=0). m=1024 conservative;
    #    F_s clears the bar by a wide margin regardless of harvest bound.
    ok &= report("F_s Ring-LWR (n=512)", LWEParameters(
        n=512, q=2**16,
        Xs=ND.Uniform(0, 2**16 - 1),
        Xe=ND.Uniform(-2**7, 2**7),
        m=1024))

    # 2. BFV OLE Ring-LWE: DECOUPLED ring M=4096, Q=2^42, code's EXACT distributions —
    #    ternary secret CBD(1) (ETA_SK=1), error CBD(3) (ETA_ERR=3).
    ok &= report("BFV OLE Ring-LWE (M=4096)", LWEParameters(
        n=4096, q=2**42,
        Xs=ND.CenteredBinomial(1),
        Xe=ND.CenteredBinomial(3),
        m=8192))

    # 3. FrodoPIR query privacy: LWE n=1728, q=2^32, uniform secret, CBD(2) error.
    ok &= report("FrodoPIR LWE (n=1728)", LWEParameters(
        n=1728, q=2**32,
        Xs=ND.Uniform(0, 2**32 - 1),
        Xe=ND.CenteredBinomial(2),
        m=3456))

    # 4. Silent-OT regular-LPN (Ferret dual). NOTE: the LWE estimator is NOT the
    #    right tool for LPN (small-magnitude error assumption vs GF(2) regular
    #    noise); the AUTHORITATIVE bound is Ferret's own LPN analysis (CCS'20).
    #    This instance is gated out-of-band and intentionally not modelled here.
    print("[NOTE] Silent-OT LPN            gated by Ferret's LPN analysis (CCS'20), "
          "not this LWE estimator")

    # 5. LaBRADOR Ajtai commitment — Module-SIS binding of C = A·w over
    #    R = Z_p[X]/(X^64+1), A ∈ R^{κ×n}. Binding = "two distinct SHORT
    #    witnesses collide" ⇒ a short nonzero z with A·z = 0 ⇒ SIS over the
    #    module lattice. Modeling choice (documented per the LAB-3 / Gate C0
    #    comment in commit.rs):
    #      * MSIS_{κ,n,d,q} → SIS_{rows,cols,q} by the standard coefficient
    #        embedding of R over Z: each ring element is d=64 integer coords, so
    #        rows = κ·d = 640 equations, cols = (κ+n)·d columns (the κ·d block is
    #        the syndrome/identity part of the two-witness kernel formulation).
    #      * modulus q = ∏PRIMES ≈ 2^94.6 (exact integer, not a power of two).
    #      * short-solution ℓ2 bound: the binding collision is a difference of
    #        two witnesses each ∞-bounded by LAB_WITNESS_INF, so
    #        ‖z‖_2 ≲ 2·LAB_WITNESS_INF·sqrt(cols). This is the ONLY figure the
    #        verdict is sensitive to — see the note below.
    #    NOTE ON THE VERDICT: at q≈2^94.6 the huge modulus makes binding EASIER
    #    to keep secure (bigger det ⇒ smaller δ needed), so κ=10 clears 128 with
    #    a wide margin for any realistic short witness. The analytic crossover is
    #    log2‖z‖_2 ≈ 2·sqrt(κ·d·log2(q)·log2(δ)); at β_BKZ≈483 (128 quantum) that
    #    is ≈ 2^33. The representative ‖z‖_2 here (~2^20-2^21 for LAB_WITNESS_INF
    #    =2^12) sits well under 2^33 ⇒ expected PASS. If the real norm-ledger
    #    bound pushes ‖z‖_2 above ~2^33, κ=10 would NOT clear and κ must rise
    #    (the crossover scales with κ·d); confirm the exact β by running sage.
    lab_sis_cols = (LAB_KAPPA + LAB_N) * LAB_D
    lab_sis_l2 = 2.0 * LAB_WITNESS_INF * math.sqrt(lab_sis_cols)
    if _HAVE_SIS:
        lab_sis_params = SISParameters(
            n=LAB_KAPPA * LAB_D,       # SIS rows (= κ·d module equations over Z_q)
            q=LAB_Q,                   # ∏PRIMES ≈ 2^94.6
            length_bound=lab_sis_l2,   # ℓ2 bound on the short binding collision
            m=lab_sis_cols,            # SIS columns (= (κ+n)·d)
            norm=2)
    else:
        lab_sis_params = None        # report_sis self-reports the missing module
    ok &= report_sis("labrador MSIS commit", lab_sis_params)

    # 6. LaBRADOR hiding — Module-LWE hiding of the masking term A_hide·ρ (the
    #    Com(s) / Greyhound ZK gadget; the bare commitment in commit.rs is
    #    binding-only, so this is the "if used" path). Modeled as NORMAL-FORM
    #    Module-LWE: (A_hide, A_hide·ρ) ≈ uniform with ρ a SHORT ternary/CBD
    #    vector, embedded as LWE at n = hiding_rank·d over q = ∏PRIMES, secret
    #    and error both CBD (the short-ρ normal form; there is no separate wide
    #    Gaussian — hiding rides ρ's own shortness).
    #    ⚠ THE LEVER IS THE HIDING RANK, NOT κ. κ is the number of commitment
    #    rows (= LWE samples); more samples do not raise LWE security. Because
    #    q≈2^94.6 is enormous relative to a short secret, the hiding rank must be
    #    LARGE to clear 128 (a rank≈κ hiding would FAIL). The rank below is a
    #    REPRESENTATIVE placeholder — the authoritative value is whatever the ZK
    #    gadget samples once hiding is wired; β MUST be confirmed by running sage.
    lab_hiding_rank = 96       # representative; n = rank·d = 6144. See ⚠ above.
    ok &= report("labrador MLWE hiding", LWEParameters(
        n=lab_hiding_rank * LAB_D,
        q=LAB_Q,
        Xs=ND.CenteredBinomial(1),   # short ternary-ish ρ (secret half, normal form)
        Xe=ND.CenteredBinomial(1),   # short ρ (error half, normal form)
        m=2 * lab_hiding_rank * LAB_D))

    print()
    if ok:
        print(f"ALL LWE/LWR instances clear the {QUANTUM_TARGET}-bit QUANTUM core-SVP target.")
        sys.exit(0)
    else:
        print("ONE OR MORE instances are BELOW the quantum target — re-parameterize.")
        sys.exit(1)


if __name__ == "__main__":
    main()
