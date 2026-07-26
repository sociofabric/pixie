(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the eCK GAME with explicit compromise oracles (Slice 6, the full model).  *)
(*                                                                              *)
(* cdh_fs_slots.ec proved the eCK REDUCTIONS (freshness ⇒ session key ~ random,     *)
(* per surviving-secret slot).  This file dresses those reductions as an ACTUAL      *)
(* eCK experiment: an adversary that drives a session, calls explicit compromise     *)
(* oracles (CorruptLongTerm / RevealEphemeral, here `corruptH`/`corruptR`/`revealE`), *)
(* and is challenged (`test`) on the session key of a FRESH session.                *)
(*                                                                              *)
(* The bridge to the proven reductions: slot_fs's SlotAdv already lets the adversary *)
(* CHOOSE the two "known" secrets — which is exactly compromising them via oracles.   *)
(* So the eCK game for the ss_E-surviving case IS SlotE's experiment with an          *)
(* adversary whose oracles hand back the (game-sampled) compromised secrets.  We      *)
(* build that adversary (RedSlotE) and read the bound straight off                    *)
(* SlotE.forward_secrecy — X-Wing IND-CCA + KDF-PRF.                                 *)
(*                                                                              *)
(* This file: the ss_E-fresh case (classic forward secrecy — both long-term keys     *)
(* corrupted, ephemeral survives).  cdh_eck_game_hr.ec adds ss_H / ss_R and the       *)
(* freshness predicate that selects the case.                                        *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.
require import Cdh_fs_slots.

(* The public session context the adversary schedules: the two long-term discovery
   keys, the two non-ephemeral ciphertexts, and the correlation id. *)
type ectx = pkey * pkey * ciphertext * ciphertext * cid.

(* ---- eCK oracles for the ss_E-fresh case ---------------------------------- *)
(* The adversary may corrupt the two LONG-TERM shared secrets (ss_H authenticating
   the callee, ss_R the caller) — i.e. steal both long-term keys.  It may NOT reveal
   the ephemeral ss_E: that is the surviving secret whose private key (ek_A) is
   erased.  Freshness for this case = ss_E unrevealed (structurally enforced: ss_E is
   the challenge, never handed out). *)
module type EckOracleE = {
  proc corruptH() : key       (* CorruptLongTerm(B): the hello shared secret *)
  proc corruptR() : key       (* CorruptLongTerm(A): the reply shared secret *)
}.

module type EckAdvE (O : EckOracleE) = {
  proc choose() : ectx                                    (* schedule the session *)
  proc guess(ek_pub : pkey, ct_E : ciphertext, k : ckey) : bool
}.

(* ---- The eCK experiment (ss_E fresh), explicit oracles --------------------- *)
(* real: the challenge is the genuine session key; rand: an independent uniform key.
   The adversary holds ss_H and ss_R (both long-term corrupted) via the oracles and
   still must distinguish — this IS forward secrecy under the eCK freshness predicate
   for the ephemeral case. *)
module EckGameE (A : EckAdvE) = {
  var ssH : key
  var ssR : key

  module O : EckOracleE = {
    proc corruptH() : key = { return EckGameE.ssH; }
    proc corruptR() : key = { return EckGameE.ssR; }
  }

  proc real() : bool = {
    var ekp, eks, ssE, ctE, c, h, k, b;
    (ekp, eks) <$ dkg;
    (ssE, ctE) <$ enc ekp;
    ssH <$ dkey;
    ssR <$ dkey;
    c <@ A(O).choose();
    h <- transcript c.`1 c.`2 ekp c.`3 c.`4 ctE c.`5;
    k <- k_sess ssH ssR ssE h;
    b <@ A(O).guess(ekp, ctE, k);
    return b;
  }

  proc rand() : bool = {
    var ekp, eks, ssE, ctE, c, h, k, b;
    (ekp, eks) <$ dkg;
    (ssE, ctE) <$ enc ekp;
    ssH <$ dkey;
    ssR <$ dkey;
    c <@ A(O).choose();
    h <- transcript c.`1 c.`2 ekp c.`3 c.`4 ctE c.`5;
    k <$ dsk;
    b <@ A(O).guess(ekp, ctE, k);
    return b;
  }
}.

(* ---- The reduction: an eCK adversary IS a SlotE distinguisher -------------- *)
(* setup SAMPLES the two compromised secrets (as the game does) and returns them as
   the slot's "known" secrets; the oracles hand those same values back to the eCK
   adversary; distinguish forwards the challenge session key. *)
module RedSlotE (A : EckAdvE) : SlotE.SlotAdv = {
  var ssH : key
  var ssR : key

  module O : EckOracleE = {
    proc corruptH() : key = { return RedSlotE.ssH; }
    proc corruptR() : key = { return RedSlotE.ssR; }
  }

  proc setup() : key * key * ectx = {
    var c;
    ssH <$ dkey;
    ssR <$ dkey;
    c <@ A(O).choose();
    return (ssH, ssR, c);
  }

  proc distinguish(ek_pub : pkey, ct_E : ciphertext, k : ckey) : bool = {
    var b;
    b <@ A(O).guess(ek_pub, ct_E, k);
    return b;
  }
}.

(* The eCK experiment equals the SlotE experiment applied to the reduction. *)
equiv eckE_real_skexp (A <: EckAdvE{-EckGameE, -RedSlotE}) :
  EckGameE(A).real ~ SlotE.SKExp(RedSlotE(A)).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameE.ssH{1} = RedSlotE.ssH{2} /\ EckGameE.ssR{1} = RedSlotE.ssR{2}).
+ proc; auto.
+ proc; auto.
wp; call (_: EckGameE.ssH{1} = RedSlotE.ssH{2} /\ EckGameE.ssR{1} = RedSlotE.ssR{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

equiv eckE_rand_exprand (A <: EckAdvE{-EckGameE, -RedSlotE}) :
  EckGameE(A).rand ~ SlotE.ExpRand(RedSlotE(A)).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameE.ssH{1} = RedSlotE.ssH{2} /\ EckGameE.ssR{1} = RedSlotE.ssR{2}).
+ proc; auto.
+ proc; auto.
wp; rnd; wp.
call (_: EckGameE.ssH{1} = RedSlotE.ssH{2} /\ EckGameE.ssR{1} = RedSlotE.ssR{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

(* ==== eCK SECURITY, ss_E-fresh case ======================================== *)
(* The eCK advantage of any adversary that corrupts BOTH long-term keys (ss_H, ss_R)
   but not the ephemeral is bounded by X-Wing IND-CCA + KDF-PRF — classic forward
   secrecy, now as an explicit-oracle game reduced to SlotE.forward_secrecy. *)
lemma eck_secure_E &m (A <: EckAdvE{-EckGameE, -RedSlotE, -CCA_ROR, -SlotE.PReal}) :
  `| Pr[EckGameE(A).real() @ &m : res] - Pr[EckGameE(A).rand() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotE.RedCCA(RedSlotE(A))).real()  @ &m : res]
      - Pr[CCA_ROR(SlotE.RedCCA(RedSlotE(A))).ideal() @ &m : res] |
   + `| Pr[SlotE.PIND(SlotE.Red2(RedSlotE(A))).real()  @ &m : res]
      - Pr[SlotE.PIND(SlotE.Red2(RedSlotE(A))).ideal() @ &m : res] |.
proof.
have hr : Pr[EckGameE(A).real() @ &m : res] = Pr[SlotE.SKExp(RedSlotE(A)).real() @ &m : res]
  by byequiv (eckE_real_skexp A).
have hn : Pr[EckGameE(A).rand() @ &m : res] = Pr[SlotE.ExpRand(RedSlotE(A)).main() @ &m : res]
  by byequiv (eckE_rand_exprand A).
rewrite hr hn.
exact (SlotE.forward_secrecy &m (RedSlotE(A))).
qed.
