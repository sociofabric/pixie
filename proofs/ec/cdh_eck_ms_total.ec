(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — multi-session eCK forward secrecy: TOTAL advantage over ALL test sessions.*)
(*                                                                              *)
(* cdh_eck_ms_reduce.ec bounds, PER candidate test session t, the multi-session eCK  *)
(* advantage restricted to "the adversary tests t" (eck_ms_ssE / ssH / ssR).  This   *)
(* file AGGREGATES those per-session bounds into a single total-advantage theorem:    *)
(* the whole-game advantage (the adversary tests WHATEVER session it likes) is         *)
(* bounded by the SUM over t in [0, |schedule|) of the per-session bound.              *)
(*                                                                              *)
(* The step is a clean event partition: a winning run tests exactly one session, and  *)
(* that session's id is always in [0, |schedule|) (build assigns ids 0..q-1; no oracle *)
(* creates a session; freshness forces tsid <> -1).  So                               *)
(*     Pr[main(c): res] = SUM_{t in [0,q)} Pr[main(c): res /\ tsid = t],               *)
(* and the total advantage telescopes to the sum of the q per-session advantages —     *)
(* the standard guess-the-session q factor, here fully mechanized over the batch game. *)
(* No admits, no new assumptions. *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List FSet FMap StdOrder StdBigop Finite.
require import Kem Cdh_proto Cdh_fs_slots Cdh_eck_ms_reduce.
require EventPartitioning.
import RealOrder.
import StdBigop.Bigreal StdBigop.Bigreal.BRA.

(* ---- the game as a T-module, exposing (res, tsid) so we can partition on tsid ---- *)
clone import EventPartitioning as EP with
  type input  <- bool * (int * int * cid) list,
  type output <- bool * int.

module GM (A : EckBAdv) : EP.T = {
  proc f(a : bool * (int * int * cid) list) : bool * int = {
    var r;
    r <@ EckB(A).main(a.`1, a.`2);
    return (r, EckB.tsid);
  }
}.

clone import EP.FPredPartitioning as FPP with
  type partition <- int.

(* the bounded integer range is finite (the partition index set). *)
lemma finite_range (n : int) : is_finite (fun t => 0 <= t < n).
proof.
rewrite is_finiteE; exists (range 0 n) => /=.
split; [exact range_uniq | smt(mem_range)].
qed.

(* ---- session-id RANGE INVARIANT --------------------------------------------- *)
(* genall does not touch the session store or the test id. *)
lemma genall_pres (A <: EckBAdv) :
  hoare [ EckB(A).genall :
          EckB.sess = empty /\ EckB.tsid = -1 ==> EckB.sess = empty /\ EckB.tsid = -1 ].
proof.
proc.
while (EckB.sess = empty /\ EckB.tsid = -1).
+ sp 1.
  if.
  - seq 3 : (EckB.sess = empty /\ EckB.tsid = -1); first by auto.
    if; auto.
  - if; auto.
+ auto.
qed.

(* build only ever stores session ids in [0, size sched); tsid untouched. *)
lemma build_pres (A <: EckBAdv) (sc : (int * int * cid) list) :
  hoare [ EckB(A).build :
          EckB.sess = empty /\ EckB.tsid = -1 /\ arg = sc
          ==> (forall s, s \in EckB.sess => 0 <= s < size sc) /\ EckB.tsid = -1 ].
proof.
proc; wp.
while (   0 <= j <= size sched /\ sched = sc /\ EckB.tsid = -1
       /\ (forall s, s \in EckB.sess => 0 <= s < j)).
+ inline EckB(A).mk; wp; skip; smt(mem_set size_ge0).
auto; smt(size_ge0 mem_empty).
qed.

(* A winning run tests a session in [0, size sc): every stored id is in range, and
   tsid is either unset or a stored session; test only sets tsid to an in-sess id; no
   oracle adds a session; freshness (fr) forces tsid <> -1 on a win. *)
lemma tsid_in_range (A <: EckBAdv{-EckB}) (c : bool) (sc : (int * int * cid) list) :
  hoare [ EckB(A).main : arg = (c, sc) ==> res => 0 <= EckB.tsid < size sc ].
proof.
proc.
seq 14 : (   EckB.sched = sc
          /\ (forall s, s \in EckB.sess => 0 <= s < size sc)
          /\ (EckB.tsid = -1 \/ EckB.tsid \in EckB.sess)).
+ seq 12 : (EckB.sess = empty /\ EckB.tsid = -1 /\ EckB.sched = sc).
  - auto.
  call (build_pres A sc).
  call (genall_pres A).
  skip => /> &hr; smt(mem_empty).
wp.
call (_:    EckB.sched = sc
         /\ (forall s, s \in EckB.sess => 0 <= s < size sc)
         /\ (EckB.tsid = -1 \/ EckB.tsid \in EckB.sess)).
+ by proc; auto.
+ by proc; auto.
+ by proc; auto.
+ proc; sp 1; if; auto; smt().
skip; smt().
qed.

(* ---- bridge: GM(A).f is EckB(A).main returning (res, tsid) ------------------- *)
equiv main_self (A <: EckBAdv{-EckB}) :
  EckB(A).main ~ EckB(A).main : ={arg, glob EckB, glob A} ==> ={res, glob EckB}.
proof. proc; sim. qed.

equiv gm_main (A <: EckBAdv{-EckB}) :
  GM(A).f ~ EckB(A).main :
    arg{1} = arg{2} /\ ={glob EckB, glob A}
    ==> res{1}.`1 = res{2} /\ res{1}.`2 = EckB.tsid{2}.
proof. proc*; inline{1} GM(A).f; wp; call (main_self A); auto. qed.

lemma pr_gm_res (A <: EckBAdv{-EckB}) (c : bool) (sch : (int * int * cid) list) &m :
  Pr[GM(A).f((c, sch)) @ &m : res.`1] = Pr[EckB(A).main(c, sch) @ &m : res].
proof. by byequiv (gm_main A). qed.

lemma pr_gm_split (A <: EckBAdv{-EckB}) (c : bool) (sch : (int * int * cid) list) (t : int) &m :
  Pr[GM(A).f((c, sch)) @ &m : res.`1 /\ res.`2 = t]
  = Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t].
proof. by byequiv (gm_main A). qed.

lemma gm_range (A <: EckBAdv{-EckB}) (c : bool) (sc : (int * int * cid) list) :
  hoare [ GM(A).f : arg = (c, sc) ==> res.`1 => 0 <= res.`2 < size sc ].
proof. proc; wp; call (tsid_in_range A c sc); skip => /#. qed.

(* ---- the partition: Pr[main(c): res] = SUM over t in [0,q) of Pr[.. /\ tsid=t] ---- *)
lemma partition_main (A <: EckBAdv{-EckB}) (c : bool) (sch : (int * int * cid) list) &m :
  Pr[EckB(A).main(c, sch) @ &m : res]
  = big predT (fun (t : int) => Pr[EckB(A).main(c, sch) @ &m : res /\ EckB.tsid = t])
        (to_seq (fun t => 0 <= t < size sch)).
proof.
rewrite -(pr_gm_res A c sch &m).
rewrite (FPP.fpred_partitioning (GM(A)) (c, sch)
           (fun _ _ (r : bool * int) => r.`1)
           (fun _ _ (r : bool * int) => r.`2)
           (fun t => 0 <= t < size sch) &m (finite_range _)) /=.
(* the residual (tsid out of range on a win) is zero *)
have ->: Pr[GM(A).f((c, sch)) @ &m : res.`1 /\ !(0 <= res.`2 < size sch)] = 0%r.
+ byphoare (_: arg = (c, sch) ==> _) => //; hoare.
  conseq (gm_range A c sch) => /#.
rewrite /=.
by apply eq_bigr => t _ /=; rewrite (pr_gm_split A c sch t &m).
qed.

(* ==== TOTAL multi-session eCK advantage (ephemeral / classic-FS bound) ========== *)
(* The whole-game advantage — the adversary tests WHATEVER session it likes, with
   shared long-term keys and adaptive corruption — is bounded by the SUM over all
   candidate test sessions of the per-session (KEM real-or-random + KDF-PRF) bound.
   This is the standard guess-the-session q factor, fully mechanized: no admits, and
   the same two primitive advantages per session as SlotE.forward_secrecy.  (The ssE
   bound is used uniformly; per session one may substitute the tighter surviving-secret
   case eck_ms_ssH / eck_ms_ssR.) *)
lemma eck_ms_total &m
  (A <: EckBAdv{-EckB, -RedK, -KemReal, -KemIdealE, -GM})
  (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res]
   - Pr[EckB(A).main(true,  sch) @ &m : res] |
  <= big predT (fun (t : int) =>
         `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res]
          - Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res] |
       + `| Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res]
          - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t] |)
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
by apply (eck_ms_ssE &m A t sch).
qed.
