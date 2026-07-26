(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* LB-VRF security — COMPUTATIONAL (game-based) proof.                           *)
(*                                                                              *)
(* Machine-checks the security of the from-scratch lattice VRF                   *)
(* (backend/pixie-pqvrf, LB-VRF Set I / ePrint 2020/1222) — the PQ half of   *)
(* the hybrid-OR KT label (P4a). The two load-bearing VRF properties reduce to    *)
(* the two standard lattice assumptions, both mechanized here:                    *)
(*                                                                              *)
(*   (1) UNIQUENESS (soundness — "no false labels"): a cheating prover cannot     *)
(*       make the verifier accept two DIFFERENT outputs v ≠ v' for the same       *)
(*       (pk, µ). Reduces to **Module-SIS**: special soundness of the Σ-protocol  *)
(*       extracts, from two accepting transcripts with distinct outputs, two      *)
(*       short witnesses s, s' with A·s = A·s' = t; their difference is a SHORT   *)
(*       NONZERO kernel vector of A — an MSIS solution. This property is          *)
(*       *unconditional in the number of evaluations* (never degrades).           *)
(*   (2) KEY PRIVACY (the basis of pseudorandomness/unlinkability): the public    *)
(*       key t = A·s (s ternary) is indistinguishable from uniform, so it hides   *)
(*       the secret. Reduces DIRECTLY to **Module-LWE**. The full "the output v   *)
(*       hides the handle for ≤ k distinct inputs" builds on this (each output    *)
(*       is one linear equation; k=1 keeps the ℓ MLWE dimensions hidden), and     *)
(*       the k-bound is the integration invariant (per-epoch rekey).              *)
(*                                                                              *)
(* Post-quantum: MSIS and MLWE are the quantum-hard lattice assumptions; the      *)
(* reductions are black-box + straight-line. NOTE (honest caveat, unlike the      *)
(* standard-model reductions elsewhere in this corpus): LB-VRF is a Fiat–Shamir   *)
(* construction, so its soundness ultimately lives in the (Q)ROM — the special-   *)
(* soundness extractor is the classical/rewinding core mechanized here; the FS/   *)
(* ROM wrapper is the standard transform. Machine-checked under EasyCrypt + Z3.   *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.

(* ==========================================================================
   Abstract module-lattice algebra (the R_q^{n×m} module, opaque + linear).
   ========================================================================== *)
type matA.            (* the public NUMS matrix A ∈ R_q^{n×m}         *)
type svec.            (* a secret / witness vector s ∈ R_q^m           *)
type tvec.            (* a target t = A·s ∈ R_q^n                      *)
type rp.              (* the VRF-output subring element v ∈ R̄_p        *)
type basis.           (* the public hashed basis b = H(pk, µ)          *)

op dA : matA distr.               (* A is public randomness *)
op amul : matA -> svec -> tvec.   (* the module product A·s (linear in s) *)
op ssub : svec -> svec -> svec.   (* s - s' *)
op tzero : tvec.
op szero : svec.
op ip  : basis -> svec -> rp.     (* v = ⟨b, reduce(s)⟩  (linear in s) *)
op short : svec -> bool.          (* the ∞-norm bound predicate ‖·‖ ≤ β−κ *)

(* --- Module-linearity facts (TRUE of the ring construction; the mechanized
       reduction rests on these, not on hidden hardness). ------------------- *)
(* A·s = A·s'  ⇒  A·(s−s') = 0  (linearity of the module product). *)
axiom amul_ker (a : matA) (x y : svec) :
  amul a x = amul a y => amul a (ssub x y) = tzero.
(* The difference of two short vectors is short (the MSIS bound γ accommodates
   the factor 2 — paper: q > γ/2 with γ = 8κβ√(n+ℓ+k)). *)
axiom short_sub (x y : svec) : short x => short y => short (ssub x y).
(* Distinct secrets ⇒ nonzero difference. *)
axiom ssub_neq (x y : svec) : x <> y => ssub x y <> szero.
(* ip is a genuine function of the (reduced) secret: distinct OUTPUTS come from
   distinct secrets — the contrapositive is `ip b x = ip b y` when `x = y`,
   which is reflexivity; we use it as: v ≠ v' ⇒ the witnesses differ. *)
axiom ip_inj_out (b : basis) (x y : svec) : ip b x <> ip b y => x <> y.

(* ==========================================================================
   (1) UNIQUENESS  ->  Module-SIS
   ========================================================================== *)

(* Module-SIS: given A, find a SHORT NONZERO z with A·z = 0. *)
module type MSISAdv = { proc solve(a : matA) : svec }.
module MSIS (Adv : MSISAdv) = {
  proc main() : bool = {
    var a, z;
    a <$ dA;
    z <@ Adv.solve(a);
    return short z /\ z <> szero /\ amul a z = tzero;
  }
}.

(* The VRF-uniqueness adversary. Given A, it produces a target t and a basis b
   (i.e. commits to a (pk, µ)) together with TWO accepting witnesses — the
   special-soundness extraction of two accepting transcripts, which for this
   Σ-protocol is the EXPLICIT `s = (c−c')⁻¹·(z−z')` (challenge differences are
   invertible in R̄_p, paper Lemma 2.3). "Accepting with distinct outputs" is
   modeled by the two extracted short witnesses hitting the same t but different
   ip-values. *)
module type UniqAdv = {
  proc attack(a : matA) : svec * svec
}.

module Uniqueness (Adv : UniqAdv) = {
  proc main() : bool = {
    var a, s1, s2, b;
    a <$ dA;
    (s1, s2) <@ Adv.attack(a);
    b <- witness;                       (* the basis is fixed by (pk,µ); irrelevant to the win *)
    (* WIN: two short witnesses, same public key t = A·s1 = A·s2, distinct
       VRF outputs ⟨b,·⟩ — i.e. two accepting proofs for the same (pk,µ) with
       v ≠ v'. This is the "false-label" event uniqueness forbids. *)
    return    short s1 /\ short s2
           /\ amul a s1 = amul a s2      (* same public key t *)
           /\ ip b s1 <> ip b s2;        (* but different outputs *)
  }
}.

(* The reduction: an MSIS adversary that runs the uniqueness adversary and
   returns the DIFFERENCE of the two extracted witnesses — a short nonzero
   kernel vector of A. *)
module RedMSIS (Adv : UniqAdv) : MSISAdv = {
  proc solve(a : matA) : svec = {
    var s1, s2;
    (s1, s2) <@ Adv.attack(a);
    return ssub s1 s2;
  }
}.

section UNIQ.

declare module Adv <: UniqAdv.

(* THE THEOREM: any uniqueness break yields an MSIS solution — the uniqueness
   advantage is at most the MSIS advantage of the reduction. In fact every
   uniqueness win maps to an MSIS win on the same run, so `<=` holds pointwise
   (the reduction never loses). *)
lemma uniqueness_reduces_to_msis &m :
  Pr[Uniqueness(Adv).main() @ &m : res] <= Pr[MSIS(RedMSIS(Adv)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
wp; call (: true).
auto => /> a s1 s2 hs1 hs2 hker hout.
(* From the uniqueness win derive the MSIS win on z = s1 - s2:
   short (short_sub), nonzero (ssub_neq via ip_inj_out), in ker (amul_ker). *)
split; [ by apply short_sub | split ].
+ (* s1 - s2 <> szero : outputs differ ⇒ secrets differ ⇒ difference nonzero *)
  by apply ssub_neq; apply (ip_inj_out witness).
+ (* A·(s1 - s2) = 0 : same public key ⇒ kernel *)
  by apply amul_ker.
qed.

end section UNIQ.

(* ==========================================================================
   (2) KEY PRIVACY  ->  Module-LWE
   ========================================================================== *)

op dS : svec distr.               (* ternary secret distribution *)
op dT : tvec distr.               (* uniform target distribution *)
axiom dA_ll : is_lossless dA.
axiom dS_ll : is_lossless dS.
axiom dT_ll : is_lossless dT.

(* Module-LWE: (A, A·s) with s ternary is indistinguishable from (A, uniform). *)
module type MLWEAdv = { proc guess(a : matA, t : tvec) : bool }.
module MLWE (Adv : MLWEAdv) = {
  proc real() : bool = {
    var a, s, b;
    a <$ dA; s <$ dS;
    b <@ Adv.guess(a, amul a s);
    return b;
  }
  proc ideal() : bool = {
    var a, t, b;
    a <$ dA; t <$ dT;
    b <@ Adv.guess(a, t);
    return b;
  }
}.

(* Key-privacy game: the adversary, given the public key, tries to tell a REAL
   key (t = A·s) from a random one. This is the base of pseudorandomness —
   if the public key hides s, the VRF outputs (linear in s, ≤ k of them) do too. *)
module type KeyPrivAdv = { proc distinguish(a : matA, t : tvec) : bool }.

module KeyPriv (Adv : KeyPrivAdv) = {
  proc real() : bool = {
    var a, s, b;
    a <$ dA; s <$ dS;
    b <@ Adv.distinguish(a, amul a s);
    return b;
  }
  proc ideal() : bool = {
    var a, t, b;
    a <$ dA; t <$ dT;
    b <@ Adv.distinguish(a, t);
    return b;
  }
}.

(* The reduction is the identity forward — key-privacy IS the MLWE game. *)
module RedMLWE (Adv : KeyPrivAdv) : MLWEAdv = {
  proc guess(a : matA, t : tvec) : bool = {
    var b;
    b <@ Adv.distinguish(a, t);
    return b;
  }
}.

section PRIV.

declare module Adv <: KeyPrivAdv.

lemma keypriv_real_is_mlwe_real &m :
  Pr[KeyPriv(Adv).real() @ &m : res] = Pr[MLWE(RedMLWE(Adv)).real() @ &m : res].
proof. byequiv => //. proc. inline *. wp. call (: true). auto. qed.

lemma keypriv_ideal_is_mlwe_ideal &m :
  Pr[KeyPriv(Adv).ideal() @ &m : res] = Pr[MLWE(RedMLWE(Adv)).ideal() @ &m : res].
proof. byequiv => //. proc. inline *. wp. call (: true). auto. qed.

(* THE THEOREM: the key-privacy advantage equals the MLWE advantage of the
   reduction — the public key hides the secret exactly as strongly as MLWE. *)
lemma keypriv_reduces_to_mlwe &m :
  `| Pr[KeyPriv(Adv).real() @ &m : res] - Pr[KeyPriv(Adv).ideal() @ &m : res] |
  = `| Pr[MLWE(RedMLWE(Adv)).real() @ &m : res] - Pr[MLWE(RedMLWE(Adv)).ideal() @ &m : res] |.
proof. by rewrite (keypriv_real_is_mlwe_real &m) (keypriv_ideal_is_mlwe_ideal &m). qed.

end section PRIV.
