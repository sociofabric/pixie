(* SPDX-License-Identifier: Apache-2.0 *)
(* The symmetric ss_R analogue of cdh_eck_ssh_uptobad.ec: the up-to-bad MAIN byequiv + the
   fully-unconditional ss_R bound, built on genR_real (cdh_eck_ssr_planted.ec).  RedR plants
   pst = owner(gt) = (sched[gt]).`1's long-term key + session gt's ss_R via a challenge oracle,
   reusing EckB.build / EckB.O / freshness verbatim.  Reuses ChalIdealH and build_agree from
   cdh_eck_ssh_uptobad.ec (both are secret-agnostic: ChalIdealH just uniformizes the challenged
   key, build never reads skm).

   ssr_uptobad proves RedR(ChalReal).main2(gt) and EckB.main(false) return the SAME verdict on
   owner(gt) NOTIN corr: there the planting of skm[pst]=witness is never observed (read only by
   corrupt(pst), which sets the bad event pst in corr).  The adversary phase is discharged by
   EasyCrypt's up-to-bad adversary call exactly as in the ss_H development.  A_ll is the standard
   adversary-losslessness assumption (analogue of PRP.eca's dD_ll).  Zero admits. *)
require import AllCore Distr List FSet FMap StdOrder.
require import Kem Cdh_proto Cdh_eck_ms_reduce Cdh_eck_ssh_planted Cdh_eck_ssr_planted Cdh_eck_ssh_uptobad.

module RedR (A : EckBAdv) (Ch : ChalO) = {
  proc main2(gt : int, sch : (int * int * cid) list) : bool = {
    var pub, b, fr, td, pst;
    EckB.pkm <- empty; EckB.skm <- empty; EckB.sess <- empty;
    EckB.ephm <- empty; EckB.hm <- empty; EckB.rm <- empty;
    EckB.corr <- fset0; EckB.reph <- fset0; EckB.rkey <- fset0; EckB.tsid <- -1;
    EckB.rand <- false;
    EckB.sched <- sch;
    pst <- (nth witness sch gt).`1;            (* owner *)
    GenR(Ch).genR(sch, gt, pst);               (* plant (= genall up to skm[pst]) *)
    pub <@ EckB(A).build(EckB.sched);          (* reused VERBATIM *)
    b   <@ A(EckB(A).O).run(pub);              (* reused VERBATIM *)
    fr <- false;
    if (EckB.tsid <> -1) {
      td <- oget EckB.sess.[EckB.tsid];
      fr <-   (EckB.tsid \notin EckB.rkey)
           /\ !(td.`r_peer \in EckB.corr /\ td.`r_owner \in EckB.corr /\ EckB.tsid \in EckB.reph);
    }
    return b /\ fr /\ EckB.tsid = gt;
  }
}.

section UPTOBADR.
declare module A <: EckBAdv{-EckB, -ChalReal, -ChalIdealH}.
declare axiom A_ll (O <: EckBOracle{-A}) :
  islossless O.corrupt => islossless O.revealEph => islossless O.revealKey =>
  islossless O.test => islossless A(O).run.

equiv ssr_uptobad (gt : int) (sc : (int * int * cid) list) :
  RedR(A, ChalReal).main2 ~ EckB(A).main :
     ={glob A} /\ arg{1} = (gt, sc) /\ arg{2} = (false, sc) /\ 0 <= gt < size sc
  ==> (((nth witness sc gt).`1 \in EckB.corr{1}) = ((nth witness sc gt).`1 \in EckB.corr{2}))
      /\ (((nth witness sc gt).`1 \notin EckB.corr{1})
          => (={EckB.corr} /\ (res{1} <=> (res{2} /\ EckB.tsid{2} = gt)))).
proof.
proc.
wp.
call (_: (nth witness sc gt).`1 \in EckB.corr,
            ={EckB.pkm, EckB.ephm, EckB.hm, EckB.rm, EckB.sess, EckB.corr,
              EckB.reph, EckB.rkey, EckB.tsid, EckB.rand, EckB.sched}
         /\ (forall q, q <> (nth witness sc gt).`1 => EckB.skm{1}.[q] = EckB.skm{2}.[q]),
            ((nth witness sc gt).`1 \in EckB.corr{1}) = ((nth witness sc gt).`1 \in EckB.corr{2})).
+ exact A_ll.
+ (* corrupt good: pid<>pst returns agreeing skm; pid=pst sets bad both sides *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ (* corrupt lossless (bad, side 1) *) move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* corrupt lossless (bad, side 2) *) move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* revealEph good *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* revealKey good *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* test good *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
call (build_agree A ((nth witness sc gt).`1)).
call (genR_real A sc gt ((nth witness sc gt).`1)).
auto=> /#.
qed.

(* The fully-unconditional ss_R bound on the survivor event owner(gt) NOTIN corr.  Same shape /
   completeness as cdh_eck_ms_reduce.eck_ms_ssR, but |RedR(ChalReal) - RedR(ChalIdealH)| is a
   GENUINE UNCONDITIONAL IND-CPA advantage (RedR plants at the owner's long-term key, never holds
   sk_owner).  Proof = ssr_uptobad as a probability equality + a triangle. *)
lemma ssr_unconditional &m (gt : int) (sch : (int * int * cid) list) :
  0 <= gt < size sch =>
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`1 \notin EckB.corr]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`1 \notin EckB.corr] |
  <= `| Pr[RedR(A, ChalReal).main2(gt, sch)   @ &m : res /\ (nth witness sch gt).`1 \notin EckB.corr]
      - Pr[RedR(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`1 \notin EckB.corr] |
   + `| Pr[RedR(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`1 \notin EckB.corr]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`1 \notin EckB.corr] |.
proof.
move=> hgt.
have hr : Pr[RedR(A, ChalReal).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`1 \notin EckB.corr]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`1 \notin EckB.corr].
+ byequiv (ssr_uptobad gt sch) => //; smt().
rewrite -hr.
by apply (RealOrder.ler_dist_add (Pr[RedR(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`1 \notin EckB.corr])).
qed.

end section UPTOBADR.
