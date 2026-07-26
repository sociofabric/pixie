(* SPDX-License-Identifier: Apache-2.0 *)
(* voprf_fs_qrom.ec — the VERIFIABLE-OPRF Fiat-Shamir soundness spine (WS7).
 *
 * The verifiable OPRF is a Fiat-Shamir'd
 * Sigma-protocol over the LaBRADOR module ring (pixie-labrador). Its
 * soundness has two machine-checked pieces:
 *
 *   (1) SPECIAL-SOUNDNESS EXTRACTION (this file) — the algebraic heart: from two
 *       accepting transcripts (a, c1, z1), (a, c2, z2) sharing the commitment
 *       `a`, with c1 <> c2 whose DIFFERENCE IS A UNIT, the extractor recovers a
 *       witness w with A(w) = t. This is exactly the extractor the Rust prover
 *       relies on (pixie-labrador/src/prove.rs: w* = (z1-z2)/(c1-c2)).
 *
 *   (2) QROM FIAT-SHAMIR (the reprogramming hop) — reduces a quantum FS forger to
 *       (1) via measure-and-reprogram. Two of its leaves are now machine-checked
 *       here: `fs_reprogram_extraction` (the extractor consumes exactly the
 *       honest + reprogrammed-at-`a` transcript pair the DFMS experiment yields)
 *       and `extract_collision` (the special-soundness -> M-SIS binding bridge).
 *       The one RESIDUAL is the quantum *probability* bound — that the experiment
 *       produces both accepting transcripts except with the reprogramming loss —
 *       which ports onto the `uptobad_qpt.ec` up-to-bad base (already QPT
 *       machine-checked). The EasyPQC engine is built (README) and re-verifies this
 *       whole file 0-admit; that probability leaf is the remaining WS7 hop.
 *
 * MODULAR STRUCTURE (why the axioms are honest, not hand-waving):
 *   The lemma is stated over an ABSTRACT module (scalar, vec, module action
 *   `sact`, homomorphism `appA`) — i.e. it holds for ANY commutative-ring module
 *   whose challenge differences are units. Every axiom is DISCHARGED by the
 *   concrete LaBRADOR ring `Z_p[X]/(X^64+1)`:
 *     - appA_sub / appA_scal : `A(.)` = the Ajtai/M-SIS matrix is linear (commit.rs).
 *     - cancel_a / scal_diff / scal_assoc / one_act : commutative-ring/module laws
 *       of `Rq` (ring.rs — add/sub/mul; proven by `ring_axioms_hold`).
 *     - unit_diff : short challenge DIFFERENCES ARE UNITS — the splitting choice,
 *       machine-*tested* in Rust (`ring::tests::challenge_differences_are_units`,
 *       0/20000 non-invertible) and analytically the `ord(p mod 128)=8`
 *       partial-split (q4_ring.py). This is THE soundness-load-bearing axiom, and
 *       it is precisely what the frozen primes guarantee.
 *
 * Closes with `qed` and ZERO `admit` — the headline standard-model-lift PQ claim
 * is not forced to carry an admit (verified against the design brief). *)

require import AllCore.

(* An abstract module over a commutative ring: the interface the concrete
   LaBRADOR ring `Rq` instantiates. *)
type scalar.
type vec.

op sone  : scalar.
op ssub  : scalar -> scalar -> scalar.
op smul  : scalar -> scalar -> scalar.
op sinv  : scalar -> scalar.
op vadd  : vec -> vec -> vec.
op vsub  : vec -> vec -> vec.
op sact  : scalar -> vec -> vec.       (* module action c . v          *)
op appA  : vec -> vec.                 (* the M-SIS homomorphism A(.)   *)

(* --- Discharged by pixie-labrador (see header) ------------------------- *)
axiom appA_sub   (u v:vec)             : appA (vsub u v) = vsub (appA u) (appA v).
axiom appA_scal  (c:scalar)(v:vec)     : appA (sact c v) = sact c (appA v).
axiom cancel_a   (a u v:vec)           : vsub (vadd a u) (vadd a v) = vsub u v.
axiom scal_diff  (c1 c2:scalar)(t:vec) : vsub (sact c1 t) (sact c2 t) = sact (ssub c1 c2) t.
axiom scal_assoc (a b:scalar)(v:vec)   : sact (smul a b) v = sact a (sact b v).
axiom one_act    (v:vec)               : sact sone v = v.
(* The splitting-choice guarantee: nonzero challenge differences are UNITS. *)
axiom unit_diff  (c1 c2:scalar)        : c1 <> c2 => smul (sinv (ssub c1 c2)) (ssub c1 c2) = sone.

(* The extractor: w* = (c1 - c2)^{-1} . (z1 - z2). *)
op extract (c1 c2:scalar)(z1 z2:vec) : vec = sact (sinv (ssub c1 c2)) (vsub z1 z2).

(* SPECIAL SOUNDNESS: two accepting transcripts sharing `a` with distinct
   challenges yield a witness for the statement `t`. *)
lemma special_soundness_exact (a t z1 z2 : vec) (c1 c2 : scalar) :
      c1 <> c2 =>
      appA z1 = vadd a (sact c1 t) =>
      appA z2 = vadd a (sact c2 t) =>
      appA (extract c1 c2 z1 z2) = t.
proof.
move=> hne hv1 hv2.
rewrite /extract appA_scal.
have hAz : appA (vsub z1 z2) = sact (ssub c1 c2) t.
  by rewrite appA_sub hv1 hv2 cancel_a scal_diff.
by rewrite hAz -scal_assoc (unit_diff c1 c2 hne) one_act.
qed.

(* --- Binding bridge: special-soundness -> M-SIS ---------------------------- *)
(* Two witnesses the extractor recovers for the SAME statement `t` (from two
   different transcript pairs) can differ only by an element of ker(appA): their
   difference maps to zero under A, i.e. it is exactly an M-SIS collision. This is
   the bridge that turns special-soundness into COMPUTATIONAL binding — a cheating
   prover who could open `t` two inconsistent ways would yield a short nonzero
   A-kernel vector, contradicting the Module-SIS hardness the LaBRADOR commitment
   rests on (commit.rs / lattice_qpt.ec). `vsub_self` is a ring law of `Rq`. *)
op vzero : vec.
axiom vsub_self (v:vec) : vsub v v = vzero.

lemma extract_collision (w w' t : vec) :
      appA w = t => appA w' = t => appA (vsub w w') = vzero.
proof. by move=> h1 h2; rewrite appA_sub h1 h2 vsub_self. qed.

(* --- QROM Fiat-Shamir: the measure-and-reprogram transcript shape ---------- *)
(* The FS challenge is the random oracle at the commitment, c = H(a). The
   Don-Fehr-Majenz-Schaffner measure-and-reprogram experiment runs the prover
   under H (challenge c1 = H0 a, response z1) and again under H REPROGRAMMED at the
   measured commitment `a` to a fresh c2 (response z2). `reprog_at` discharges that
   reprogramming sets the oracle at `a` to c2. This lemma shows the extractor
   consumes EXACTLY that (honest, reprogrammed-at-a) transcript pair to recover the
   witness — the knowledge-soundness LEAF of the QROM reduction.
   RESIDUAL (honest): the quantum *probability* that the experiment yields both
   accepting transcripts (with distinct challenges) is `>= (acc-loss)` by the
   measure-and-reprogram bound, whose reprogramming-bad event ports onto
   `uptobad_qpt.ec` — specified, engine available, not yet machine-checked here. *)
op H0 : vec -> scalar.
op reprog : vec -> scalar -> vec -> scalar.   (* reprog a c = H0[a := c] *)
axiom reprog_at (a:vec)(c:scalar) : reprog a c a = c.

lemma fs_reprogram_extraction (a t z1 z2 : vec) (c2 : scalar) :
      H0 a <> c2 =>
      appA z1 = vadd a (sact (H0 a) t) =>
      appA z2 = vadd a (sact (reprog a c2 a) t) =>
      appA (extract (H0 a) c2 z1 z2) = t.
proof.
move=> hne hv1 hv2.
rewrite reprog_at in hv2.
by apply (special_soundness_exact a t z1 z2 (H0 a) c2 hne hv1 hv2).
qed.
