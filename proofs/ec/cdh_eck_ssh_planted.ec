(* SPDX-License-Identifier: Apache-2.0 *)
(* The CORE of the fully-unconditional ss_H reduction — the planting-generator coupling.

   cdh_eck_adaptive.ec (lines 139-143) flags the fully-unconditional ss_H/ss_R reduction as
   "future work": the batch/adaptive KemIdealH GENERATES the peer's long-term key itself (to
   answer `corrupt`), so it HOLDS the challenged secret and its KEM term is IND-CPA-bounded
   only on the SURVIVOR sub-event, not unconditionally.  The doc notes the fix would "PLANT the
   challenge at the tested party's long-term key and abort on its corruption ... which in the
   multi-session setting needs a bounded party universe (guess the party) — a heavier
   construction."

   This file builds that planting generator AND SIDESTEPS the party-guessing / bounded-universe
   problem: the tested session gt determines its peer `pst = (sched[gt]).`2` DETERMINISTICALLY
   from the schedule, so no party is guessed.  GenH(Ch) draws party pst's long-term key from
   Ch.getpk (at pst's first appearance) and session gt's ss_H from Ch.enc, setting skm[pst] to
   witness — it NEVER holds the challenged secret.  The two lazy oracles (getpk / enc) dissolve
   the eager-vs-lazy sampling wall for the PARTY KEY as well as the session secret.

   `genH_real` below is the generation-phase coupling: with the REAL challenge oracle, GenH is
   the honest genall VERBATIM except skm[pst] = witness instead of the real secret (which is
   read only by corrupt(pst) — the bad event the survivor freshness forbids).  This is the
   load-bearing lemma; the up-to-bad main byequiv and the clean IND-CPA theorem assemble on it. *)
require import AllCore Distr List FSet FMap.
require import Kem Cdh_proto Cdh_eck_ms_reduce.

(* two-phase challenge oracle: getpk() at the party's first appearance, enc() at the
   tested session.  Real branch = the honest generator verbatim. *)
module type ChalO = {
  proc getpk() : pkey
  proc enc()   : key * ciphertext
}.

module ChalReal : ChalO = {
  var pk : pkey
  proc getpk() : pkey = { var sk; (pk, sk) <$ dkg; return pk; }
  proc enc()   : key * ciphertext = { var ss, ct; (ss, ct) <$ enc pk; return (ss, ct); }
}.

(* The planting generator, operating on EckB's own state, parameterised by the challenge
   oracle Ch.  pst = the tested session gt's peer (known from the schedule).  It is
   genall verbatim EXCEPT: party pst's key is drawn from Ch.getpk (secret set to witness,
   never held), and session gt's ss_H is drawn from Ch.enc. *)
module GenH (Ch : ChalO) = {
  proc genH(sch : (int * int * cid) list, gt : int, pst : int) : unit = {
    var j, o, p, i, dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks;
    j <- 0;
    while (j < size sch) {
      (o, p, i) <- nth witness sch j;
      if (o \notin EckB.pkm) {
        if (o = pst) { kp <@ Ch.getpk(); EckB.pkm.[o] <- kp; EckB.skm.[o] <- witness; }
        else { (kp, ks) <$ dkg; EckB.pkm.[o] <- kp; EckB.skm.[o] <- ks; }
      }
      if (p \notin EckB.pkm) {
        if (p = pst) { kp <@ Ch.getpk(); EckB.pkm.[p] <- kp; EckB.skm.[p] <- witness; }
        else { (kp, ks) <$ dkg; EckB.pkm.[p] <- kp; EckB.skm.[p] <- ks; }
      }
      dko <- oget EckB.pkm.[o];
      dkp <- oget EckB.pkm.[p];
      (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  EckB.ephm.[j] <- (ekp, ssE, ctE);
      if (j = gt) { (ssH, ctH) <@ Ch.enc(); EckB.hm.[j] <- (ssH, ctH); }
      else { (ssH, ctH) <$ enc dkp; EckB.hm.[j] <- (ssH, ctH); }
      (ssR, ctR) <$ enc dko;  EckB.rm.[j] <- (ssR, ctR);
      j <- j + 1;
    }
  }
}.

(* The core coupling: with the REAL challenge oracle, genH is the honest generator, up to
   the fact that pst's long-term SECRET is witness instead of the real key (never read
   until corrupt(pst), which the survivor event forbids).  Precondition: pst is the peer
   of the tested session gt, and gt is in range (so Ch.enc feeds session gt's ss_H, whose
   honest value IS enc(dk_pst)). *)
equiv genH_real (A <: EckBAdv) (sc : (int * int * cid) list) (g ps : int) :
  GenH(ChalReal).genH ~ EckB(A).genall :
     ={glob EckB} /\ arg{1} = (sc, g, ps) /\ arg{2} = sc
  /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
  /\ EckB.pkm{1} = empty
  ==>    EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
      /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
      /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q]).
proof.
proc.
inline ChalReal.getpk ChalReal.enc.
(* gt/pst are genH's args (program vars); link them to the lemma's g/ps *)
while ( ={j} /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
     /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
     /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
     /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
     /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
     /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps]) ).
+ (* tuple bind: establish ={o,p,i} cleanly so o{1}=o{2} is a direct hypothesis *)
  seq 1 1 : ( ={j, o, p, i} /\ p{1} = (nth witness<:int * int * cid> sc j{1}).`2 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps]) ).
  + by auto=> /#.
  (* o-if: couple the outer if(o notin pkm); split the inner if(o = pst) on the left *)
  seq 1 1 : ( ={j, o, p, i} /\ p{1} = (nth witness<:int * int * cid> sc j{1}).`2 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps]) ).
  + case (o{1} \in EckB.pkm{1}).
    - rcondf{1} 1; first by auto=> /#. rcondf{2} 1; first by auto=> /#. auto=> /#.
    - rcondt{1} 1; first by auto=> /#. rcondt{2} 1; first by auto=> /#.
      if{1}.
      * (* party = pst: challenge key planted, secret set to witness *)
        wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
        + by move=> q hq; rewrite !get_set_neqE //; smt().
        + by move=> _; rewrite get_set_sameE.
      * (* party <> pst: honest, identical *)
        wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
        + by move=> q hq; rewrite !get_setE; smt().
        + by move=> hin; rewrite get_set_neqE 1:/#; move: hin; rewrite mem_set /=; smt().
  (* p-if *)
  seq 1 1 : ( ={j, o, p, i} /\ p{1} = (nth witness<:int * int * cid> sc j{1}).`2 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ p{1} \in EckB.pkm{1} ).
  + case (p{1} \in EckB.pkm{1}).
    - rcondf{1} 1; first by auto=> /#. rcondf{2} 1; first by auto=> /#. auto=> /#.
    - rcondt{1} 1; first by auto=> /#. rcondt{2} 1; first by auto=> /#.
      if{1}.
       * (* party = pst: p = pst = ps, so the update key equals the tracking key *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_set_neqE //; smt().
         + split.
           - by rewrite get_setE/= ifT 1:/# oget_some.
           - by rewrite mem_set /=.
       * (* party <> pst: update key <> tracking key ps, so get_set_neqE preserves *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_setE; smt().
         + split.
           - by move=> hin; rewrite get_set_neqE 1:/#; move: hin; rewrite mem_set /=; smt().
           - by rewrite mem_set /=.
  (* dko, dkp, ephemeral (deterministic + independent samplings) *)
  seq 5 5 : ( ={j, o, p, i, dko, dkp} /\ p{1} = (nth witness<:int * int * cid> sc j{1}).`2 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ p{1} \in EckB.pkm{1} /\ dkp{1} = oget EckB.pkm{1}.[p{1}] ).
  + by auto=> /#.
  (* gt-if: at j = g the peer is pst, so ChalReal.pk = pkm[pst] = dkp; enc couples *)
  if{1}.
  + (* j = gt = g: peer p = ps, so ChalReal.pk = oget pkm[ps] = dkp{1} = dkp{2}; enc couples.
       Preserve the full pre (need ={dko} + the invariant facts for the post) and ADD the
       derived key equality ChalReal.pk{1} = dkp{2}. *)
    conseq (: ={j, o, p, i, dko, dkp} /\ p{1} = (nth witness<:int * int * cid> sc j{1}).`2 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`2 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ p{1} \in EckB.pkm{1} /\ dkp{1} = oget EckB.pkm{1}.[p{1}]
           /\ ChalReal.pk{1} = dkp{2} ==> _).
    + by move=> /> *; smt().
    wp; rnd (fun (x : key * ciphertext) => x); wp; rnd (fun (x : key * ciphertext) => x);
      skip=> /> *; smt().
  + (* j <> gt *) by auto=> /#.
auto=> />; smt(mem_empty).
qed.
