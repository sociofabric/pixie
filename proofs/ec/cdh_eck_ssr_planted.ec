(* SPDX-License-Identifier: Apache-2.0 *)
(* The symmetric ss_R analogue of cdh_eck_ssh_planted.ec: the planting-generator coupling for
   the fully-unconditional ss_R reduction (owner's long-term key).  Mirrors GenH/genH_real with
   owner instead of peer: pst = owner(gt) = (sched[gt]).`1, and the tested session gt's ss_R (in
   rm, encapsulated under dk_owner) is drawn from the challenge oracle -- the hm/ss_H sampling is
   now honest.  Reuses ChalO / ChalReal from cdh_eck_ssh_planted.ec.

   GenR is genall verbatim EXCEPT party pst's key is drawn from Ch.getpk (secret set to witness,
   never held), and session gt's ss_R is drawn from Ch.enc.  genR_real: with the REAL oracle,
   GenR couples to the honest genall verbatim except skm[pst]=witness (read only by corrupt(pst),
   the bad event the survivor freshness forbids). *)
require import AllCore Distr List FSet FMap.
require import Kem Cdh_proto Cdh_eck_ms_reduce Cdh_eck_ssh_planted.

module GenR (Ch : ChalO) = {
  proc genR(sch : (int * int * cid) list, gt : int, pst : int) : unit = {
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
      (ssH, ctH) <$ enc dkp;  EckB.hm.[j] <- (ssH, ctH);
      if (j = gt) { (ssR, ctR) <@ Ch.enc(); EckB.rm.[j] <- (ssR, ctR); }
      else { (ssR, ctR) <$ enc dko;  EckB.rm.[j] <- (ssR, ctR); }
      j <- j + 1;
    }
  }
}.

equiv genR_real (A <: EckBAdv) (sc : (int * int * cid) list) (g ps : int) :
  GenR(ChalReal).genR ~ EckB(A).genall :
     ={glob EckB} /\ arg{1} = (sc, g, ps) /\ arg{2} = sc
  /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
  /\ EckB.pkm{1} = empty
  ==>    EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
      /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
      /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q]).
proof.
proc.
inline ChalReal.getpk ChalReal.enc.
while ( ={j} /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
     /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
     /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
     /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
     /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
     /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps]) ).
+ (* tuple bind: carry the OWNER projection o{1} = (nth sc j).`1 *)
  seq 1 1 : ( ={j, o, p, i} /\ o{1} = (nth witness<:int * int * cid> sc j{1}).`1 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps]) ).
  + by auto=> /#.
  (* o-if: carries o{1} in pkm (needed for dko at the gt-if); the projection substitutes
     o -> (nth sc j).`1, so the pst-branch tracking key needs get_setE (not get_set_sameE) *)
  seq 1 1 : ( ={j, o, p, i} /\ o{1} = (nth witness<:int * int * cid> sc j{1}).`1 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ o{1} \in EckB.pkm{1} ).
  + case (o{1} \in EckB.pkm{1}).
    - rcondf{1} 1; first by auto=> /#. rcondf{2} 1; first by auto=> /#. auto=> /#.
    - rcondt{1} 1; first by auto=> /#. rcondt{2} 1; first by auto=> /#.
      if{1}.
       * (* party = pst: o = pst = ps, update key = tracking key *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_set_neqE //; smt().
         + split.
           - by rewrite get_setE/= ifT 1:/# oget_some.
           - by rewrite mem_set /=.
       * (* party <> pst *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_setE; smt().
         + split.
           - by move=> hin; rewrite get_set_neqE 1:/#; move: hin; rewrite mem_set /=; smt().
           - by rewrite mem_set /=.
  (* p-if: preserves o{1} in pkm; the projection is on o, so the pst-branch (p=pst=ps) uses
     the plain guard chain -> get_set_sameE works *)
  seq 1 1 : ( ={j, o, p, i} /\ o{1} = (nth witness<:int * int * cid> sc j{1}).`1 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ o{1} \in EckB.pkm{1} ).
  + case (p{1} \in EckB.pkm{1}).
    - rcondf{1} 1; first by auto=> /#. rcondf{2} 1; first by auto=> /#. auto=> /#.
    - rcondt{1} 1; first by auto=> /#. rcondt{2} 1; first by auto=> /#.
      if{1}.
       * (* party = pst: p = pst = ps (o-projection doesn't touch p), key chain gives match *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_set_neqE //; smt().
         + split.
           - by move=> _; rewrite get_set_sameE.
           - by smt(mem_set).
       * (* party <> pst: preserve o in pkm under adding p *)
         wp; rnd (fun (x : pkey * skey) => x); skip=> /> *; split.
         + by move=> q hq; rewrite !get_setE; smt().
         + split.
           - by move=> hin; rewrite get_set_neqE 1:/#; move: hin; rewrite mem_set /=; smt().
           - by smt(mem_set).
  (* dko, dkp, ephemeral, ssH, hm (all deterministic + independent honest samplings) *)
  seq 7 7 : ( ={j, o, p, i, dko, dkp} /\ o{1} = (nth witness<:int * int * cid> sc j{1}).`1 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ o{1} \in EckB.pkm{1} /\ dko{1} = oget EckB.pkm{1}.[o{1}] ).
  + by auto=> /#.
  (* gt-if: at j = g the owner is pst, so ChalReal.pk = oget pkm[ps] = dko{1} = dko{2}; enc couples *)
  if{1}.
  + conseq (: ={j, o, p, i, dko, dkp} /\ o{1} = (nth witness<:int * int * cid> sc j{1}).`1 /\ sch{1} = sc /\ sch{2} = sc /\ gt{1} = g /\ pst{1} = ps
           /\ 0 <= g < size sc /\ (nth witness sc g).`1 = ps
           /\ EckB.pkm{1} = EckB.pkm{2} /\ EckB.ephm{1} = EckB.ephm{2}
           /\ EckB.hm{1} = EckB.hm{2} /\ EckB.rm{1} = EckB.rm{2}
           /\ (forall q, q <> ps => EckB.skm{1}.[q] = EckB.skm{2}.[q])
           /\ (ps \in EckB.pkm{1} => ChalReal.pk{1} = oget EckB.pkm{1}.[ps])
           /\ o{1} \in EckB.pkm{1} /\ dko{1} = oget EckB.pkm{1}.[o{1}]
           /\ ChalReal.pk{1} = dko{2} ==> _).
    + by move=> /> *; smt().
    wp; rnd (fun (x : key * ciphertext) => x);
      skip=> /> *; smt().
  + (* j <> gt *) by auto=> /#.
auto=> />; smt(mem_empty).
qed.
