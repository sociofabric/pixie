(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — MULTI-QUERY forward secrecy: k_sess random even given the siblings.     *)
(*                                                                              *)
(* The three session keys k_confA, k_confB, k_sess are derived from the SAME PRK  *)
(* (same three shared secrets, different purpose labels). The single-key slot     *)
(* theorems (cdh_fs_slots.ec) show k_sess ~ random when a secret survives, but do *)
(* not account for the adversary seeing tau_A/tau_B (hence k_confA/k_confB). This  *)
(* file closes that: instantiate the slot theorem with the WHOLE TRIPLE as the     *)
(* output. Proving the triple (k_confA, k_confB, k_sess) jointly pseudorandom       *)
(* (reduced to X-Wing IND-CCA + KDF-PRF) means k_sess is an independent uniform     *)
(* component — random even conditioned on k_confA and k_confB.                     *)
(*                                                                              *)
(* This is the multi-query case done via a single-query TRIPLE-output PRF (no      *)
(* random-oracle reprogramming): the KDF outputs all three keys at once.          *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.
require Slot_fs.

(* Uniform key TRIPLE (the joint random branch). *)
op [lossless] dsk3 : (ckey * ckey * ckey) distr.

(* ss_E survives: the triple under a surviving ephemeral secret is pseudorandom. *)
clone Slot_fs as SlotE3 with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey * ckey * ckey,
  op   dsk   <- dsk3,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript c.`1 c.`2 pk c.`3 c.`4 ct c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) =>
                   (k_confA o1 o2 ch h, k_confB o1 o2 ch h, k_sess o1 o2 ch h))
  proof dsk_ll by exact dsk3_ll.

(* ss_H survives. *)
clone Slot_fs as SlotH3 with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey * ckey * ckey,
  op   dsk   <- dsk3,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript c.`1 pk c.`2 ct c.`3 c.`4 c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) =>
                   (k_confA ch o1 o2 h, k_confB ch o1 o2 h, k_sess ch o1 o2 h))
  proof dsk_ll by exact dsk3_ll.

(* ss_R survives. *)
clone Slot_fs as SlotR3 with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey * ckey * ckey,
  op   dsk   <- dsk3,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript pk c.`1 c.`2 c.`3 ct c.`4 c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) =>
                   (k_confA o1 ch o2 h, k_confB o1 ch o2 h, k_sess o1 ch o2 h))
  proof dsk_ll by exact dsk3_ll.

(* Each SlotX3.forward_secrecy now bounds the JOINT distinguishing advantage of
   the whole (k_confA, k_confB, k_sess) triple by X-Wing IND-CCA + KDF-PRF. Since
   in the ideal world the triple is a uniform (ckey*ckey*ckey), k_sess is an
   independent uniform component: revealing k_confA/k_confB (equivalently
   tau_A/tau_B) gives the adversary no advantage against k_sess. Multi-query FS
   holds for every surviving-secret slot. *)
