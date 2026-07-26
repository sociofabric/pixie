(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the FULLY-UNCONDITIONAL whole-game multi-session eCK bound.               *)
(*                                                                              *)
(* cdh_eck_ms_total.ec aggregates the per-session ss_E bound over all test         *)
(* sessions.  This file does the eCK freshness CASE-SPLIT on top of that guess-    *)
(* the-session sum: a winning run at test session t falls into exactly one of      *)
(* three DISJOINT survivor sub-events -- peer(t) uncorrupted (ss_H), peer(t)       *)
(* corrupted but owner(t) uncorrupted (ss_R), or both corrupted so the ephemeral   *)
(* survives (ss_E) -- and each sub-event is bounded by the corresponding           *)
(* UNCONDITIONAL reduction (RedH / RedR / RedK real-vs-ideal), whose KEM term is a  *)
(* genuine IND-CPA advantage because the reduction PLANTS its challenge and never   *)
(* holds the secret key.  The disjoint split is two mu_splits; the pieces are then  *)
(* the events of ssh_unconditional (E_1), an ssr sub-event byequiv (E_2, using the  *)
(* strengthened ssr_uptobad ={corr}), and a red_real sub-event byequiv (E_3).       *)
(*                                                                              *)
(* eck_ms_total_casesplit: whole-game advantage <= SUM_t (three sub-event advs).    *)
(* eck_ms_total_unconditional: the same with each sub-event adv replaced by its     *)
(* unconditional reduction triangle.  No admits; only assumption is A_ll.           *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List FSet FMap StdOrder StdBigop Finite.
require import Kem Cdh_proto Cdh_eck_ms_reduce Cdh_eck_ms_total.
require import Cdh_eck_ssh_planted Cdh_eck_ssr_planted Cdh_eck_ssh_uptobad Cdh_eck_ssr_uptobad.
import RealOrder.
import StdBigop.Bigreal StdBigop.Bigreal.BRA.

section CASESPLIT.
declare module A <: EckBAdv{-EckB, -RedK, -KemReal, -KemIdealE, -GM, -ChalReal, -ChalIdealH}.

(* per-session disjoint decomposition of the win-at-t event into the three eCK survivor
   sub-events (peer uncorrupted / peer corrupted-but-owner uncorrupted / both corrupted),
   then the triangle inequality. *)
lemma per_session_split &m (t : int) (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t] |
  <= `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr]
      - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr] |
   + `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
      - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |
   + `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
      - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |.
proof.
have split_c : forall c,
  Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t]
  =   Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr]
    + Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
    + Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr].
+ move=> c.
  have h1 : Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr]
          = Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
          + Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr].
  - rewrite Pr[mu_split ((nth witness sch t).`1 \notin EckB.corr)]; congr; rewrite Pr[mu_eq] => /#.
  have h0 : Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t]
          = Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr]
          + Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr].
  - rewrite Pr[mu_split ((nth witness sch t).`2 \notin EckB.corr)]; congr; rewrite Pr[mu_eq] => /#.
  rewrite h0 h1; smt().
rewrite (split_c false) (split_c true).
smt().
qed.

(* the whole-game eCK advantage, decomposed by the case-split: bounded by the SUM over all
   candidate test sessions t of the THREE survivor-subcase advantages at t.  Combined with the
   unconditional per-session reductions (ssh_unconditional bounds the peer-uncorrupted piece;
   ssr / ss_E bound the other two), this is the fully-unconditional whole-game bound. *)
lemma eck_ms_total_casesplit &m (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res]
   - Pr[EckB(A).main(true,  sch) @ &m : res] |
  <= big predT (fun (t : int) =>
         `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr]
          - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr] |
       + `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
          - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |
       + `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
          - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |)
       (to_seq (fun t => 0 <= t < size sch)).
proof.
rewrite (partition_main A false sch &m) (partition_main A true sch &m).
rewrite sumrB.
apply (ler_trans
  (big predT (fun (t : int) =>
     `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
      - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t] |)
     (to_seq (fun t => 0 <= t < size sch)))).
- exact/big_normr.
apply ler_sum => t _ /=.
by apply (per_session_split &m t sch).
qed.

declare axiom A_ll (O <: EckBOracle{-A}) :
  islossless O.corrupt => islossless O.revealEph => islossless O.revealKey =>
  islossless O.test => islossless A(O).run.

(* E_2 piece (peer corrupted, owner uncorrupted) bounded by the UNCONDITIONAL ss_R reduction on
   the sub-event: the strengthened ssr_uptobad exposes ={corr} on owner NOT in corr, so the
   peer-in-corr conjunct syncs and the byequiv gives a probability equality. *)
lemma e2_bound &m (t : int) (sch : (int * int * cid) list) :
  0 <= t < size sch =>
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |
  <= `| Pr[RedR(A, ChalReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
      - Pr[RedR(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |
   + `| Pr[RedR(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |.
proof.
move=> ht.
have hr : Pr[RedR(A, ChalReal).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr].
+ byequiv (ssr_uptobad A A_ll t sch) => //; smt().
rewrite -hr.
by apply (RealOrder.ler_dist_add (Pr[RedR(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr])).
qed.

(* red_real with the full ={glob EckB} exposed (RedK(KemReal) IS the game), so a byequiv can
   relate probabilities of corr-based sub-events. *)
equiv red_real_glob (t : int) :
  RedK(A, KemReal).main2 ~ EckB(A).main :
     ={glob A} /\ arg{1} = (t, arg{2}.`2) /\ arg{2}.`1 = false
  ==> res{1} = (res{2} /\ EckB.tsid{2} = t) /\ ={glob EckB}.
proof.
proc.
wp.
call (_: ={glob EckB}).
+ by sim.
+ by sim.
+ by sim.
+ by sim.
call (build_eq A).
call (plant_gen A).
auto=> /#.
qed.

(* E_3 piece (both long-term keys corrupted -> ephemeral survives) bounded by the UNCONDITIONAL
   ss_E reduction on the sub-event (RedK never holds the dead ephemeral secret). *)
lemma e3_bound &m (t : int) (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |
  <= `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
      - Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |
   + `| Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |.
proof.
have hr : Pr[RedK(A, KemReal).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr].
+ byequiv (red_real_glob t) => //; smt().
rewrite -hr.
by apply (RealOrder.ler_dist_add (Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr])).
qed.

(* E_1 piece (peer uncorrupted) bounded by the UNCONDITIONAL ss_H reduction (this is exactly
   ssh_unconditional, re-derived in-section from ssh_uptobad for uniform application). *)
lemma e1_bound &m (t : int) (sch : (int * int * cid) list) :
  0 <= t < size sch =>
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr] |
  <= `| Pr[RedH(A, ChalReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr]
      - Pr[RedH(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr] |
   + `| Pr[RedH(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr] |.
proof.
move=> ht.
have hr : Pr[RedH(A, ChalReal).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr].
+ byequiv (ssh_uptobad A A_ll t sch) => //; smt().
rewrite -hr.
by apply (RealOrder.ler_dist_add (Pr[RedH(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr])).
qed.

(* ==== THE FULLY-UNCONDITIONAL WHOLE-GAME eCK BOUND (case-split combined) ============= *)
(* The whole-game multi-session eCK advantage is bounded by the SUM over all candidate test
   sessions t of the THREE unconditional survivor-case reduction advantages at t:
     - ss_H (RedH real-vs-ideal): peer(t) uncorrupted;
     - ss_R (RedR real-vs-ideal): peer(t) corrupted but owner(t) uncorrupted;
     - ss_E (RedK real-vs-ideal): both long-term keys corrupted (ephemeral survives).
   EVERY KEM term is a GENUINE UNCONDITIONAL IND-CPA advantage: the reduction plants the
   challenge and never holds the corresponding secret key.  This is the guess-the-session q
   factor combined with the eCK freshness case-split, fully mechanized, no admits, and the only
   assumption is A_ll (adversary termination). *)
lemma eck_ms_total_unconditional &m (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res]
   - Pr[EckB(A).main(true,  sch) @ &m : res] |
  <= big predT (fun (t : int) =>
       (* ss_H: peer(t) NOT in corr *)
       ( `| Pr[RedH(A, ChalReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr]
          - Pr[RedH(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr] |
       + `| Pr[RedH(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \notin EckB.corr]
          - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \notin EckB.corr] | )
       (* ss_R: peer(t) in corr, owner(t) NOT in corr *)
     + ( `| Pr[RedR(A, ChalReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
          - Pr[RedR(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] |
       + `| Pr[RedR(A, ChalIdealH).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr]
          - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \notin EckB.corr] | )
       (* ss_E: both in corr *)
     + ( `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
          - Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] |
       + `| Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr]
          - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t /\ (nth witness sch t).`2 \in EckB.corr /\ (nth witness sch t).`1 \in EckB.corr] | ))
       (to_seq (fun t => 0 <= t < size sch)).
proof.
apply (ler_trans _ _ _ (eck_ms_total_casesplit &m sch)).
apply ler_sum_seq => t ht _ /=.
have hrange : 0 <= t < size sch.
+ move: ht; rewrite (mem_to_seq (fun t0 => 0 <= t0 < size sch) t (finite_range (size sch))) => /#.
have b1 := e1_bound &m t sch hrange.
have b2 := e2_bound &m t sch hrange.
have b3 := e3_bound &m t sch.
smt().
qed.

end section CASESPLIT.
