(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CV ↔ EC linkage: the EasyCrypt development subsumes cdh.cv's computational      *)
(* session-key secrecy.  (Full correspondence: formal/CV-EC-correspondence.md.)     *)
(*                                                                              *)
(* cdh.cv proves "secrecy of k_session" in a CONSERVATIVE model: the HKDF ROM is     *)
(* keyed on (ss_H, ss_R) only — ss_E dropped from the schedule — and no corruption   *)
(* oracle.  That conservative "ss_E-dropped" view is exactly the EasyCrypt           *)
(* ss_R-surviving eCK case with ss_E REVEALED (eck_secure_R): the session key stays   *)
(* indistinguishable from random even when the adversary holds ss_H AND ss_E,         *)
(* reduced to X-Wing IND-CCA + KDF-PRF — standard-model, no ROM.  So the EC proof     *)
(* mechanically SUBSUMES and STRENGTHENS cdh.cv's secrecy (weaker assumptions, plus   *)
(* the corruptions cdh.cv omits).  cdh.cv's two injective-agreement queries map to    *)
(* cdh_auth_inj.ec / cdh_auth_bind.ec (see the correspondence doc).                  *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto Cdh_fs_slots Cdh_eck_game Cdh_eck_game_hr.

(* The EC witness of cdh.cv's "RESULT Proved secrecy of k_session", strengthened to
   the ss_E-revealed compromise setting and to a standard-model (PRF, not ROM) bound. *)
lemma cv_secrecy_in_ec &m (A <: EckAdvR{-EckGameR, -RedSlotR, -CCA_ROR, -SlotR.PReal}) :
  `| Pr[EckGameR(A).real() @ &m : res] - Pr[EckGameR(A).rand() @ &m : res] |
  <= `| Pr[CCA_ROR(SlotR.RedCCA(RedSlotR(A))).real()  @ &m : res]
      - Pr[CCA_ROR(SlotR.RedCCA(RedSlotR(A))).ideal() @ &m : res] |
   + `| Pr[SlotR.PIND(SlotR.Red2(RedSlotR(A))).real()  @ &m : res]
      - Pr[SlotR.PIND(SlotR.Red2(RedSlotR(A))).ideal() @ &m : res] |.
proof. exact (eck_secure_R &m A). qed.
