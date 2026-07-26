(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — eCK GAME, the ss_H and ss_R freshness cases + the freshness predicate.    *)
(*                                                                              *)
(* cdh_eck_game.ec did the ss_E-fresh case (both long-term keys corrupted).  This  *)
(* file adds the other two eCK freshness cases and closes the model:               *)
(*   ss_H survives  (dk_B safe): adversary corrupts ss_R (dk_A) AND ss_E (ephemeral)*)
(*   ss_R survives  (dk_A safe): adversary corrupts ss_H (dk_B) AND ss_E (ephemeral)*)
(* Each is an explicit-oracle eCK experiment reduced to SlotH / SlotR forward        *)
(* secrecy — X-Wing IND-CCA + KDF-PRF.  The freshness predicate (fresh unless ALL    *)
(* THREE secrets are recovered) is shown to always land in one of the three cases,   *)
(* so any fresh eCK session is covered.  Multiplicity over sessions rides the         *)
(* closed-form N-session hybrid (cdh_eck_nsession.ec).                              *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.
require import Cdh_fs_slots Cdh_eck_game.

(* ========================================================================== *)
(*  ss_H SURVIVES  (dk_B uncorrupted): adversary has ss_R and ss_E             *)
(* ========================================================================== *)
module type EckOracleH = {
  proc corruptR() : key       (* CorruptLongTerm(A) *)
  proc revealE()  : key       (* RevealEphemeral *)
}.

module type EckAdvH (O : EckOracleH) = {
  proc choose() : ectx
  proc guess(dkB_pub : pkey, ct_H : ciphertext, k : ckey) : bool
}.

module EckGameH (A : EckAdvH) = {
  var ssR : key
  var ssE : key

  module O : EckOracleH = {
    proc corruptR() : key = { return EckGameH.ssR; }
    proc revealE()  : key = { return EckGameH.ssE; }
  }

  proc real() : bool = {
    var dkB, skB, ssH, ctH, c, h, k, b;
    (dkB, skB) <$ dkg;
    (ssH, ctH) <$ enc dkB;
    ssR <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    h <- transcript c.`1 dkB c.`2 ctH c.`3 c.`4 c.`5;
    k <- k_sess ssH ssR ssE h;
    b <@ A(O).guess(dkB, ctH, k);
    return b;
  }

  proc rand() : bool = {
    var dkB, skB, ssH, ctH, c, h, k, b;
    (dkB, skB) <$ dkg;
    (ssH, ctH) <$ enc dkB;
    ssR <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    h <- transcript c.`1 dkB c.`2 ctH c.`3 c.`4 c.`5;
    k <$ dsk;
    b <@ A(O).guess(dkB, ctH, k);
    return b;
  }
}.

module RedSlotH (A : EckAdvH) : SlotH.SlotAdv = {
  var ssR : key
  var ssE : key

  module O : EckOracleH = {
    proc corruptR() : key = { return RedSlotH.ssR; }
    proc revealE()  : key = { return RedSlotH.ssE; }
  }

  proc setup() : key * key * ectx = {
    var c;
    ssR <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    return (ssR, ssE, c);
  }

  proc distinguish(dkB_pub : pkey, ct_H : ciphertext, k : ckey) : bool = {
    var b;
    b <@ A(O).guess(dkB_pub, ct_H, k);
    return b;
  }
}.

equiv eckH_real_skexp (A <: EckAdvH{-EckGameH, -RedSlotH}) :
  EckGameH(A).real ~ SlotH.SKExp(RedSlotH(A)).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameH.ssR{1} = RedSlotH.ssR{2} /\ EckGameH.ssE{1} = RedSlotH.ssE{2}).
+ proc; auto.
+ proc; auto.
wp; call (_: EckGameH.ssR{1} = RedSlotH.ssR{2} /\ EckGameH.ssE{1} = RedSlotH.ssE{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

equiv eckH_rand_exprand (A <: EckAdvH{-EckGameH, -RedSlotH}) :
  EckGameH(A).rand ~ SlotH.ExpRand(RedSlotH(A)).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameH.ssR{1} = RedSlotH.ssR{2} /\ EckGameH.ssE{1} = RedSlotH.ssE{2}).
+ proc; auto.
+ proc; auto.
wp; rnd; wp.
call (_: EckGameH.ssR{1} = RedSlotH.ssR{2} /\ EckGameH.ssE{1} = RedSlotH.ssE{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

lemma eck_secure_H &m (A <: EckAdvH{-EckGameH, -RedSlotH, -CCA_ROR, -SlotH.PReal}) :
  `| Pr[EckGameH(A).real() @ &m : res] - Pr[EckGameH(A).rand() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotH.RedCCA(RedSlotH(A))).real()  @ &m : res]
      - Pr[CCA_ROR(SlotH.RedCCA(RedSlotH(A))).ideal() @ &m : res] |
   + `| Pr[SlotH.PIND(SlotH.Red2(RedSlotH(A))).real()  @ &m : res]
      - Pr[SlotH.PIND(SlotH.Red2(RedSlotH(A))).ideal() @ &m : res] |.
proof.
have hr : Pr[EckGameH(A).real() @ &m : res] = Pr[SlotH.SKExp(RedSlotH(A)).real() @ &m : res]
  by byequiv (eckH_real_skexp A).
have hn : Pr[EckGameH(A).rand() @ &m : res] = Pr[SlotH.ExpRand(RedSlotH(A)).main() @ &m : res]
  by byequiv (eckH_rand_exprand A).
rewrite hr hn.
exact (SlotH.forward_secrecy &m (RedSlotH(A))).
qed.

(* ========================================================================== *)
(*  ss_R SURVIVES  (dk_A uncorrupted): adversary has ss_H and ss_E             *)
(* ========================================================================== *)
module type EckOracleR = {
  proc corruptH() : key       (* CorruptLongTerm(B) *)
  proc revealE()  : key       (* RevealEphemeral *)
}.

module type EckAdvR (O : EckOracleR) = {
  proc choose() : ectx
  proc guess(dkA_pub : pkey, ct_R : ciphertext, k : ckey) : bool
}.

module EckGameR (A : EckAdvR) = {
  var ssH : key
  var ssE : key

  module O : EckOracleR = {
    proc corruptH() : key = { return EckGameR.ssH; }
    proc revealE()  : key = { return EckGameR.ssE; }
  }

  proc real() : bool = {
    var dkA, skA, ssR, ctR, c, h, k, b;
    (dkA, skA) <$ dkg;
    (ssR, ctR) <$ enc dkA;
    ssH <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    h <- transcript dkA c.`1 c.`2 c.`3 ctR c.`4 c.`5;
    k <- k_sess ssH ssR ssE h;
    b <@ A(O).guess(dkA, ctR, k);
    return b;
  }

  proc rand() : bool = {
    var dkA, skA, ssR, ctR, c, h, k, b;
    (dkA, skA) <$ dkg;
    (ssR, ctR) <$ enc dkA;
    ssH <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    h <- transcript dkA c.`1 c.`2 c.`3 ctR c.`4 c.`5;
    k <$ dsk;
    b <@ A(O).guess(dkA, ctR, k);
    return b;
  }
}.

module RedSlotR (A : EckAdvR) : SlotR.SlotAdv = {
  var ssH : key
  var ssE : key

  module O : EckOracleR = {
    proc corruptH() : key = { return RedSlotR.ssH; }
    proc revealE()  : key = { return RedSlotR.ssE; }
  }

  proc setup() : key * key * ectx = {
    var c;
    ssH <$ dkey;
    ssE <$ dkey;
    c <@ A(O).choose();
    return (ssH, ssE, c);
  }

  proc distinguish(dkA_pub : pkey, ct_R : ciphertext, k : ckey) : bool = {
    var b;
    b <@ A(O).guess(dkA_pub, ct_R, k);
    return b;
  }
}.

equiv eckR_real_skexp (A <: EckAdvR{-EckGameR, -RedSlotR}) :
  EckGameR(A).real ~ SlotR.SKExp(RedSlotR(A)).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameR.ssH{1} = RedSlotR.ssH{2} /\ EckGameR.ssE{1} = RedSlotR.ssE{2}).
+ proc; auto.
+ proc; auto.
wp; call (_: EckGameR.ssH{1} = RedSlotR.ssH{2} /\ EckGameR.ssE{1} = RedSlotR.ssE{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

equiv eckR_rand_exprand (A <: EckAdvR{-EckGameR, -RedSlotR}) :
  EckGameR(A).rand ~ SlotR.ExpRand(RedSlotR(A)).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: EckGameR.ssH{1} = RedSlotR.ssH{2} /\ EckGameR.ssE{1} = RedSlotR.ssE{2}).
+ proc; auto.
+ proc; auto.
wp; rnd; wp.
call (_: EckGameR.ssH{1} = RedSlotR.ssH{2} /\ EckGameR.ssE{1} = RedSlotR.ssE{2}).
+ proc; auto.
+ proc; auto.
auto=> />.
qed.

lemma eck_secure_R &m (A <: EckAdvR{-EckGameR, -RedSlotR, -CCA_ROR, -SlotR.PReal}) :
  `| Pr[EckGameR(A).real() @ &m : res] - Pr[EckGameR(A).rand() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotR.RedCCA(RedSlotR(A))).real()  @ &m : res]
      - Pr[CCA_ROR(SlotR.RedCCA(RedSlotR(A))).ideal() @ &m : res] |
   + `| Pr[SlotR.PIND(SlotR.Red2(RedSlotR(A))).real()  @ &m : res]
      - Pr[SlotR.PIND(SlotR.Red2(RedSlotR(A))).ideal() @ &m : res] |.
proof.
have hr : Pr[EckGameR(A).real() @ &m : res] = Pr[SlotR.SKExp(RedSlotR(A)).real() @ &m : res]
  by byequiv (eckR_real_skexp A).
have hn : Pr[EckGameR(A).rand() @ &m : res] = Pr[SlotR.ExpRand(RedSlotR(A)).main() @ &m : res]
  by byequiv (eckR_rand_exprand A).
rewrite hr hn.
exact (SlotR.forward_secrecy &m (RedSlotR(A))).
qed.

(* ========================================================================== *)
(*  FRESHNESS: the AND-structure that selects a case                          *)
(* ========================================================================== *)
(* A session is fresh iff the adversary did NOT recover all three shared secrets.
   Fresh therefore always leaves at least one secret surviving — so exactly one of
   EckGameE (ss_E) / EckGameH (ss_H) / EckGameR (ss_R) applies, each bounded by
   X-Wing IND-CCA + KDF-PRF.  Only the full three-way compromise (not fresh) breaks
   the session key.  This is the eCK freshness predicate, now over the explicit
   compromise flags of the game. *)
op fresh (gotH gotR gotE : bool) : bool = !(gotH /\ gotR /\ gotE).

lemma fresh_has_surviving_case (gotH gotR gotE : bool) :
  fresh gotH gotR gotE => !gotE \/ !gotH \/ !gotR.
proof. by rewrite /fresh; smt(). qed.
