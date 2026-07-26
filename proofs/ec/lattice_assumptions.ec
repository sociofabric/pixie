(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Lattice hardness foundation — MLWE / MSIS grounded to worst-case module      *)
(* lattices, machine-checked as far as mathematics allows.                      *)
(*                                                                              *)
(* This grounds the ABSTRACT `MSIS` / `MLWE` games of `lbvrf_security.ec` (and,  *)
(* by the same assumptions, X-Wing's ML-KEM and ML-DSA) in the CANONICAL lattice *)
(* problems, and reduces them — via the mechanized self-reduction here + the     *)
(* cited worst-case→average-case theorem — to ONE precisely-stated worst-case    *)
(* module-lattice conjecture. The layer breakdown below gives the                *)
(* three-layer argument and the honest scope (no assumption is provable          *)
(* unconditionally — that is the P≠NP wall; what IS provable is the reduction).  *)
(*                                                                              *)
(* Layers:                                                                       *)
(*   A  worst-case module-SVP  ⇒  average-case MLWE/MSIS  (THEOREM; interface     *)
(*      lemma `mlwe_hard_if_module_svp_hard`, CITING Langlois–Stehlé 2015 —       *)
(*      the full geometric reduction is the multi-year mechanization target).    *)
(*   B  concrete parameters  ⇒  ≥λ-bit  (Core-SVP estimate; arithmetic).         *)
(*   C  worst-case module-SVP is hard  (CONJECTURE — the single irreducible       *)
(*      floor of ALL post-quantum lattice crypto; named `module_svp_hard`).      *)
(*                                                                              *)
(* MECHANIZED CONTENT here: the **average-case self-reduction** — worst-case      *)
(* SECRET is no harder than average-case (uniform) secret — the result that makes *)
(* "average-case MLWE" a robust, non-cherry-picked assumption. Machine-checked.  *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr DBool.

(* ==========================================================================
   The module R_q^{n×m} (abstract; the algebra we actually rely on is stated
   as axioms — all TRUE of R_q = Z_q[X]/(X^d+1) modules, the LB-VRF/ML-* setting).
   ========================================================================== *)
type mat.            (* A ∈ R_q^{n×m}, the public matrix           *)
type svec.           (* s ∈ R_q^m,  secret / short vector           *)
type tvec.           (* t ∈ R_q^n,  target                          *)

op mmul : mat -> svec -> tvec.        (* A·s   (module-linear in s)   *)
op tadd : tvec -> tvec -> tvec.       (* t + t' *)
op sadd : svec -> svec -> svec.       (* s + s' *)
op tzero : tvec.
op szero : svec.
op short : svec -> bool.              (* the ∞/2-norm bound predicate *)

(* Distributions: uniform matrix, uniform secret (average case), short error,
   uniform target. *)
op [lossless] dmat : mat distr.
op [lossless] dsu  : svec distr.      (* UNIFORM secret over R_q^m     *)
op [lossless] derr : tvec distr.      (* short error e ∈ R_q^n         *)
op [lossless] dtu  : tvec distr.      (* uniform target                *)

(* --- Module-linearity + group facts (TRUE of R_q^{n×m}) -------------------- *)
(* A·(s + r) = A·s + A·r. *)
axiom mmul_lin (a : mat) (x y : svec) : mmul a (sadd x y) = tadd (mmul a x) (mmul a y).
(* R_q^n / R_q^m are finite abelian groups under +. *)
axiom tadd_assoc (x y z : tvec) : tadd (tadd x y) z = tadd (tadd x z) y.
axiom sadd_comm (x y : svec) : sadd x y = sadd y x.
(* Inverse operator and its laws: (x + r) − r = x, and (x − s0) is the shift
   that maps a uniform secret bijectively. *)
op ssub : svec -> svec -> svec.
axiom sadd_ssub (x r : svec) : ssub (sadd x r) r = x.     (* (x+r)−r = x *)
axiom ssub_sadd (x r : svec) : sadd (ssub x r) r = x.     (* (x−r)+r = x *)
(* Shifting a uniform secret by a fixed s0 is a MEASURE-PRESERVING bijection
   (R_q^m is a finite group + is uniform): mu1 dsu (s0 + r) = mu1 dsu r. *)
axiom dsu_shift_mu (s0 r : svec) : mu1 dsu (sadd s0 r) = mu1 dsu r.
axiom dsu_supp (s : svec) : s \in dsu.                    (* full support (uniform) *)

(* ==========================================================================
   Canonical average-case problems (the ones cryptography uses).
   ========================================================================== *)

(* --- Decision-MLWE: (A, A·s + e) vs (A, uniform), s uniform, e short. ------- *)
module type MlweDist = { proc guess(a : mat, t : tvec) : bool }.
module MLWE (D : MlweDist) = {
  proc real() : bool = {
    var a, s, e, b;
    a <$ dmat; s <$ dsu; e <$ derr;
    b <@ D.guess(a, tadd (mmul a s) e);
    return b;
  }
  proc rand() : bool = {
    var a, u, b;
    a <$ dmat; u <$ dtu;
    b <@ D.guess(a, u);
    return b;
  }
}.

(* --- Search-MLWE at a GIVEN secret s0 (worst case) vs a UNIFORM secret. ------
   A solver returns a candidate secret; it wins if it hits s0 (worst-case), or
   the sampled secret (average-case). *)
module type MlweSolver = { proc solve(a : mat, t : tvec) : svec }.

module SearchWC (S : MlweSolver) = {         (* worst case: fixed s0 *)
  proc main(s0 : svec) : bool = {
    var a, e, s', b;
    a <$ dmat; e <$ derr;
    s' <@ S.solve(a, tadd (mmul a s0) e);
    b <- (s' = s0);
    return b;
  }
}.
module SearchAC (S : MlweSolver) = {          (* average case: uniform secret *)
  proc main() : bool = {
    var a, s, e, s', b;
    a <$ dmat; s <$ dsu; e <$ derr;
    s' <@ S.solve(a, tadd (mmul a s) e);
    b <- (s' = s);
    return b;
  }
}.

(* --- MSIS: find a SHORT NONZERO z with A·z = 0. ---------------------------- *)
module type MsisAdv = { proc solve(a : mat) : svec }.
module MSIS (A : MsisAdv) = {
  proc main() : bool = {
    var a, z;
    a <$ dmat;
    z <@ A.solve(a);
    return short z /\ z <> szero /\ mmul a z = tzero;
  }
}.

(* ==========================================================================
   MECHANIZED REDUCTION — average-case self-reduction of the secret.
   Worst-case secret is NO HARDER than average-case: a solver that recovers a
   UNIFORM secret recovers ANY FIXED secret s0, by re-randomizing s0 → s0+r with
   r uniform (which is uniform, dsu_shift) and subtracting r off the answer.
   This is the result that makes "average-case MLWE" a robust assumption (you
   cannot dodge it by hoping your key is a lucky worst case).
   ========================================================================== *)

(* The reduction: shift the challenge secret by a fresh uniform r, run the
   average solver, unshift the answer. *)
module RedShift (S : MlweSolver) : MlweSolver = {
  var r : svec
  proc solve(a : mat, t : tvec) : svec = {
    var s';
    r <$ dsu;
    s' <@ S.solve(a, tadd t (mmul a r));   (* t + A·r = A·(s0+r) + e *)
    return ssub s' r;                       (* (s0+r) − r = s0        *)
  }
}.

section SELF_REDUCTION.

declare module S <: MlweSolver { -RedShift, -SearchWC, -SearchAC }.

(* THE THEOREM: for EVERY worst-case secret s0, the worst-case search advantage
   using `RedShift S` equals the average-case search advantage of S. Hence a
   scheme cannot be broken at a "lucky" secret without breaking the average-case
   assumption — the assumption is self-reducible / worst-case-robust. *)
lemma mlwe_secret_self_reduction &m sf :
  Pr[SearchWC(RedShift(S)).main(sf) @ &m : res] = Pr[SearchAC(S).main() @ &m : res].
proof.
byequiv (: ={glob S} ==> ={res}) => //.
proc; inline RedShift(S).solve.
(* After inline, LHS carries the param-bindings (a0<-a; t<-A·s0+e) between the
   samplings; reorder both sides to sample a, e, then the secret (r on the left,
   s on the right) so the coupling lines up.
   LHS: a<$dmat; e<$derr; r<$dsu; a0<-a; t<-A·s0+e; s'<@S.solve(a0,t+A·r); s'<-ssub s' r; b<-(s'=s0)
   RHS: a<$dmat; e<$derr; s<$dsu; s'<@S.solve(a, A·s+e);                                  b<-(s'=s) *)
swap{1} 5 -2.
swap{2} 2 1.
seq 2 2 : (={glob S} /\ ={a, e}); first by auto.
(* couple r{1} with s{2} = s0 + r{1} via the measure-preserving group-shift bijection *)
seq 1 1 : (={glob S, a, e} /\ s{2} = sadd s0{1} RedShift.r{1}).
+ rnd (fun r => sadd s0{1} r) (fun s => ssub s s0{1}); skip => />.
  smt(sadd_comm ssub_sadd sadd_ssub dsu_shift_mu dsu_supp).
(* S.solve sees equal arguments ((A·s0+e)+A·r = A·(s0+r)+e), returns equal s';
   win conditions match: (ssub s' r = s0) <=> (s' = s0+r). *)
sp 2 0; wp; call (: true); skip => /> &1 &2.
split=> [|hP1 result_R].
+ by rewrite mmul_lin tadd_assoc.
+ smt(ssub_sadd sadd_ssub).
qed.

end section SELF_REDUCTION.

(* ==========================================================================
   LAYER A — worst-case → average-case (Langlois–Stehlé 2015).

   The DEEP theorem: average-case decision-MLWE is at least as hard as WORST-CASE
   approximate SVP on module lattices. We state the worst-case problem and the
   reduction as the INTERFACE; the full geometric mechanization (smoothing lemma,
   discrete-Gaussian sampling, the iterative step) is the multi-year target
   documented in articles/PQ-Foundations-Hardness.md §2. Stated as an axiom
   CITING the theorem — exactly the boundary the FrodoKEM→LWE and Eurocrypt'25
   mechanizations also draw, made explicit and auditable here rather than folklore.
   ========================================================================== *)

(* The concrete Core-SVP success bound for our deployed parameters (defined here,
   pinned in Layer B below): the (parameter-dependent, exponentially small) chance
   any efficient adversary γ-approximates module-SVP. *)
op negligible_svp : real.

(* Worst-case module-SVP solver: given a basis of a module lattice, find a vector
   within the approximation factor γ of the shortest. Modeled abstractly — the
   ONE problem the whole PQ stack's hardness reduces to. *)
type basis.                          (* a basis of a rank-d module lattice   *)
op approx_shortest : basis -> svec -> bool.   (* z is a γ-approx shortest vec  *)
module type ModuleSVP = { proc solve(b : basis) : svec }.
module SVP (V : ModuleSVP) = {
  proc main(b : basis) : bool = { var z; z <@ V.solve(b); return approx_shortest b z; }
}.

(* LAYER-A REDUCTION (Langlois–Stehlé, Des. Codes Cryptogr. 2015, Thm.: Module-LWE
   with uniform secret and B-bounded Gaussian error is as hard as worst-case
   Module-SIVP_γ). Interface form: from ANY decision-MLWE distinguisher D we obtain
   a worst-case module-SVP solver `LS_reduction D` whose success is lower-bounded
   by D's advantage. The construction is the deep, cited part. *)
op ls_advantage_bound : real.        (* the reduction's loss factor (poly, cited) *)
axiom layerA_mlwe_from_module_svp (D <: MlweDist) &m :
  exists (V <: ModuleSVP) (b : basis),
    `| Pr[MLWE(D).real() @ &m : res] - Pr[MLWE(D).rand() @ &m : res] |
      <= ls_advantage_bound * Pr[SVP(V).main(b) @ &m : res].
(* ^ "If you distinguish average-case MLWE, you solve worst-case module-SVP."
     Its converse-contrapositive is what security relies on: module-SVP hard
     ⇒ MLWE indistinguishable. The witness V/b is the Langlois–Stehlé reduction
     (mechanization roadmap: articles/PQ-Foundations-Hardness.md §2, row Layer-A). *)

(* ==========================================================================
   LAYER C — the irreducible floor (a CONJECTURE, never a theorem).

   Worst-case approximate module-SVP has no polynomial-time algorithm — classical
   OR quantum (lattices have no known hidden-subgroup structure, so Shor does not
   apply; the best quantum attack is sieving with a Grover-flavored constant).
   This is NOT provable unconditionally (P≠NP wall). It is the SINGLE assumption on
   which all of ours — and NIST's ML-KEM/ML-DSA — rests. Named here in ONE place so
   the whole PQ stack's irreducible assumption is auditable at a glance. *)
axiom module_svp_hard (V <: ModuleSVP) &m (b : basis) :
  Pr[SVP(V).main(b) @ &m : res] <= negligible_svp.  (* no efficient γ-approx solver *)
(* `negligible_svp` = the (parameter-dependent, exponentially small) success bound
   from Layer B below. Composing Layer A + Layer C gives: average-case MLWE is
   indistinguishable up to negligible_svp — the grounding lbvrf_security.ec's
   abstract MLWE/MSIS games inherit. *)

(* ==========================================================================
   LAYER B — concrete parameters ⇒ ≥λ-bit (Core-SVP), the arithmetic floor.
   negligible_svp is the Core-SVP success bound for our deployed parameters:
   pixie-pqvrf Set-I (128-bit PQ, root-Hermite δ≈1.0045) and ML-KEM-768/
   ML-DSA-65 (NIST L3). See articles/PQ-Foundations-Hardness.md §1 Layer B and
   the lattice-estimator cross-check.
   ========================================================================== *)
axiom layerB_coresvp_bound : negligible_svp <= 2%r ^ (-128).  (* ≥128-bit PQ floor *)
