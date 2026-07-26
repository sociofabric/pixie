(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — eCK single-session security, all cases (frontier).                      *)
(*                                                                              *)
(* The eCK freshness predicate (cdh_eck.ec) is: FRESH unless ALL THREE shared    *)
(* secrets are recovered. [fresh_survivor] turns that into "a fresh session has   *)
(* at least one surviving secret". This file states the three surviving-secret    *)
(* cases, each a proven slot theorem (cdh_fs_slots.ec): whichever secret survives, *)
(* the session-key advantage is bounded by X-Wing IND-CCA + KDF-PRF. Together with *)
(* fresh_survivor this is eCK single-session security: every fresh session's key   *)
(* is indistinguishable from random.                                              *)
(*                                                                              *)
(* (A single adaptive-corruption game packaging these three cases follows by the  *)
(*  standard 3-way guess of the surviving slot — a factor-3 loss; the security     *)
(*  content is entirely in the three cases below.)                                *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto Cdh_fs_slots Cdh_eck.

(* eCK case — ss_E survives (both long-term keys corrupted, ephemeral erased):
   CLASSIC FORWARD SECRECY. *)
lemma eck_secure_E &m (A <: SlotE.SlotAdv{-CCA_ROR, -SlotE.PReal}) :
  `| Pr[SlotE.SKExp(A).real() @ &m : res] - Pr[SlotE.ExpRand(A).main() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotE.RedCCA(A)).real()  @ &m : res]
      - Pr[CCA_ROR(SlotE.RedCCA(A)).ideal() @ &m : res] |
   + `| Pr[SlotE.PIND(SlotE.Red2(A)).real()  @ &m : res]
      - Pr[SlotE.PIND(SlotE.Red2(A)).ideal() @ &m : res] |.
proof. exact (SlotE.forward_secrecy &m A). qed.

(* eCK case — ss_H survives (callee long-term dk_B uncorrupted): KCI / weak-PFS. *)
lemma eck_secure_H &m (A <: SlotH.SlotAdv{-CCA_ROR, -SlotH.PReal}) :
  `| Pr[SlotH.SKExp(A).real() @ &m : res] - Pr[SlotH.ExpRand(A).main() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotH.RedCCA(A)).real()  @ &m : res]
      - Pr[CCA_ROR(SlotH.RedCCA(A)).ideal() @ &m : res] |
   + `| Pr[SlotH.PIND(SlotH.Red2(A)).real()  @ &m : res]
      - Pr[SlotH.PIND(SlotH.Red2(A)).ideal() @ &m : res] |.
proof. exact (SlotH.forward_secrecy &m A). qed.

(* eCK case — ss_R survives (caller long-term dk_A uncorrupted). *)
lemma eck_secure_R &m (A <: SlotR.SlotAdv{-CCA_ROR, -SlotR.PReal}) :
  `| Pr[SlotR.SKExp(A).real() @ &m : res] - Pr[SlotR.ExpRand(A).main() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotR.RedCCA(A)).real()  @ &m : res]
      - Pr[CCA_ROR(SlotR.RedCCA(A)).ideal() @ &m : res] |
   + `| Pr[SlotR.PIND(SlotR.Red2(A)).real()  @ &m : res]
      - Pr[SlotR.PIND(SlotR.Red2(A)).ideal() @ &m : res] |.
proof. exact (SlotR.forward_secrecy &m A). qed.

(* The bridge: a fresh session has a surviving secret, hence one of the three
   cases above applies and its session key reduces to IND-CCA + PRF. *)
lemma eck_fresh_has_case (c : corrupt) :
  fresh c => !c.`getH \/ !c.`getR \/ !c.`getE.
proof. exact fresh_survivor. qed.
