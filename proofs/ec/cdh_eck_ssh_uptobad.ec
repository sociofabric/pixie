(* SPDX-License-Identifier: Apache-2.0 *)
(* The up-to-bad MAIN byequiv of the fully-unconditional ss_H reduction, built on the
   genH_real coupling (cdh_eck_ssh_planted.ec).  RedH plants pst = peer(gt)'s long-term key +
   session gt's ss_H via a challenge oracle Ch, reusing EckB.build / EckB.O / freshness verbatim.

   `ssh_uptobad` proves RedH(ChalReal).main2(gt) and EckB.main(false) return the SAME verdict on
   the event peer(gt) NOTIN corr: there the planting of skm[pst]=witness is never observed
   (skm[pst] is read only by corrupt(pst), which sets the bad event pst in corr).  The adversary
   phase is discharged by EasyCrypt's up-to-bad adversary call (bad = pst in corr): corrupt is
   coupled up-to-bad (pid<>pst returns the agreeing skm; pid=pst fires bad on both sides),
   reveal/test read the agreeing session store, and each oracle is lossless after bad.

   `A_ll` is the STANDARD adversary-losslessness assumption (A(O).run terminates when its oracles
   do) — a well-formedness hypothesis on the adversary, NOT a property-hiding axiom; it is the
   exact analogue of `dD_ll` in EasyCrypt's own theories/crypto/PRP.eca.  Zero admits. *)
require import AllCore Distr List FSet FMap StdOrder.
require import Kem Cdh_proto Cdh_eck_ms_reduce Cdh_eck_ssh_planted.

(* the reduction: plant every session's secrets via GenH(Ch) (reads the schedule, challenges
   party pst = peer(gt) and session gt), then reuse EckB.build / EckB.O / freshness verbatim. *)
(* The IDEAL challenge oracle: getpk is honest, but enc returns a UNIFORM key with the real
   ciphertext — i.e. session gt's ss_H is uniformized.  RedH(ChalReal) vs RedH(ChalIdealH) is
   exactly the KEM real-or-random advantage at pst's planted key; the reduction NEVER holds the
   secret key, so it is a GENUINE unconditional IND-CPA advantage (contrast KemIdealH in
   cdh_eck_ms_reduce/adaptive, which generates pst's key itself -> only survivor-sub-event). *)
module ChalIdealH : ChalO = {
  var pk : pkey
  proc getpk() : pkey = { var sk; (pk, sk) <$ dkg; return pk; }
  proc enc()   : key * ciphertext = { var ss, ct, u; (ss, ct) <$ enc pk; u <$ dkey; return (u, ct); }
}.

module RedH (A : EckBAdv) (Ch : ChalO) = {
  proc main2(gt : int, sch : (int * int * cid) list) : bool = {
    var pub, b, fr, td, pst;
    EckB.pkm <- empty; EckB.skm <- empty; EckB.sess <- empty;
    EckB.ephm <- empty; EckB.hm <- empty; EckB.rm <- empty;
    EckB.corr <- fset0; EckB.reph <- fset0; EckB.rkey <- fset0; EckB.tsid <- -1;
    EckB.rand <- false;
    EckB.sched <- sch;
    pst <- (nth witness sch gt).`2;
    GenH(Ch).genH(sch, gt, pst);               (* plant (= genall up to skm[pst]) *)
    pub <@ EckB(A).build(EckB.sched);          (* reused VERBATIM — reads pkm/ephm/hm/rm *)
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

(* ---- step 1: the coupling extends through build (build never reads skm) ---------------- *)
(* mk reads only pkm/ephm/hm/rm and writes sess; it is oblivious to skm, so build preserves
   "all maps agree, skm agrees except at ps" and produces identical public data + sess. *)
equiv build_agree (A <: EckBAdv) (ps : int) :
  EckB(A).build ~ EckB(A).build :
     ={arg, EckB.pkm, EckB.ephm, EckB.hm, EckB.rm, EckB.sess, EckB.corr, EckB.reph,
       EckB.rkey, EckB.tsid, EckB.rand, EckB.sched}
  /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
  ==> ={res, EckB.pkm, EckB.ephm, EckB.hm, EckB.rm, EckB.sess, EckB.corr, EckB.reph,
        EckB.rkey, EckB.tsid, EckB.rand, EckB.sched}
  /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q]).
proof.
proc.
inline EckB(A).mk.
while ( ={j, pub, sched, EckB.pkm, EckB.ephm, EckB.hm, EckB.rm, EckB.sess, EckB.corr,
          EckB.reph, EckB.rkey, EckB.tsid, EckB.rand, EckB.sched}
     /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q]) ).
+ by auto.
by auto.
qed.

(* ---- step 2: the adversary phase runs up-to-bad on corrupt(pst) ---------------------- *)
(* A's whole view agrees while pst NOTIN corr: build gives identical public data; corrupt(pid)
   with pid<>pst returns the (agreeing) skm[pid]; reveal/test read the (agreeing) sess.  The
   ONLY reader of skm[pst] is corrupt(pst) — which sets the bad event pst in corr.  So on
   pst NOTIN corr the observable game state (corr/reph/rkey/tsid/sess + verdict) is identical. *)
(* ---- step 3: the up-to-bad MAIN byequiv (assembles genH_real + build_agree + up-to-bad A) *)
(* RedH(ChalReal).main2(gt) and EckB.main(false) return the same verdict on peer(gt) NOTIN corr:
   the planting of skm[pst]=witness (pst=peer(gt)) is never observed there.  The adversary phase
   runs up-to-bad on the event pst in corr — only corrupt(pst) reads the planted skm[pst]. *)
section UPTOBAD.
declare module A <: EckBAdv{-EckB, -ChalReal, -ChalIdealH}.
declare axiom A_ll (O <: EckBOracle{-A}) :
  islossless O.corrupt => islossless O.revealEph => islossless O.revealKey =>
  islossless O.test => islossless A(O).run.

equiv ssh_uptobad (gt : int) (sc : (int * int * cid) list) :
  RedH(A, ChalReal).main2 ~ EckB(A).main :
     ={glob A} /\ arg{1} = (gt, sc) /\ arg{2} = (false, sc) /\ 0 <= gt < size sc
  ==> (((nth witness sc gt).`2 \in EckB.corr{1}) = ((nth witness sc gt).`2 \in EckB.corr{2}))
      /\ (((nth witness sc gt).`2 \notin EckB.corr{1})
          => (res{1} <=> (res{2} /\ EckB.tsid{2} = gt))).
proof.
proc.
wp.
call (_: (nth witness sc gt).`2 \in EckB.corr,
            ={EckB.pkm, EckB.ephm, EckB.hm, EckB.rm, EckB.sess, EckB.corr,
              EckB.reph, EckB.rkey, EckB.tsid, EckB.rand, EckB.sched}
         /\ (forall q, q <> (nth witness sc gt).`2 => EckB.skm{1}.[q] = EckB.skm{2}.[q]),
            ((nth witness sc gt).`2 \in EckB.corr{1}) = ((nth witness sc gt).`2 \in EckB.corr{2})).
+ exact A_ll.
+ (* corrupt good: pid<>pst returns agreeing skm; pid=pst sets bad both sides *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ (* corrupt lossless (bad, side 1) *) move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* corrupt lossless (bad, side 2) *) move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* revealEph good: reads agreeing sess, no skm/corr *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* revealKey good *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ (* test good: samples u<$dsk2 identically, reads agreeing sess *)
  proc; sp 1 1; if; auto=> />; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &2 bad; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
+ move=> &1; proc; sp 1; if; auto; smt(in_fsetU in_fset1 dsk2_ll).
call (build_agree A ((nth witness sc gt).`2)).
call (genH_real A sc gt ((nth witness sc gt).`2)).
auto=> /#.
qed.

(* The fully-unconditional ss_H bound on the survivor event peer(gt) NOTIN corr.  Same shape
   and completeness level as cdh_eck_ms_reduce.eck_ms_ssH (both leave the KEM real-or-random
   term + the ideal/PRF gap as concrete advantages) -- but here the KEM term
   |RedH(ChalReal) - RedH(ChalIdealH)| is a GENUINE UNCONDITIONAL IND-CPA advantage: RedH PLANTS
   the challenge at pst's long-term key and never holds sk_pst.  (eck_ms_ssH's
   |RedK(KemReal) - RedK(KemIdealH)| is only survivor-sub-event-bounded, because RedK GENERATES
   pst's key itself to answer corrupt.)  Proof = ssh_uptobad as a probability equality (on the
   peer NOTIN corr event, where the corr-sync makes both sides' events coincide) + a triangle. *)
lemma ssh_unconditional &m (gt : int) (sch : (int * int * cid) list) :
  0 <= gt < size sch =>
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`2 \notin EckB.corr]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`2 \notin EckB.corr] |
  <= `| Pr[RedH(A, ChalReal).main2(gt, sch)   @ &m : res /\ (nth witness sch gt).`2 \notin EckB.corr]
      - Pr[RedH(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`2 \notin EckB.corr] |
   + `| Pr[RedH(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`2 \notin EckB.corr]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`2 \notin EckB.corr] |.
proof.
move=> hgt.
have hr : Pr[RedH(A, ChalReal).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`2 \notin EckB.corr]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = gt /\ (nth witness sch gt).`2 \notin EckB.corr].
+ byequiv (ssh_uptobad gt sch) => //; smt().
rewrite -hr.
by apply (RealOrder.ler_dist_add (Pr[RedH(A, ChalIdealH).main2(gt, sch) @ &m : res /\ (nth witness sch gt).`2 \notin EckB.corr])).
qed.

end section UPTOBAD.
