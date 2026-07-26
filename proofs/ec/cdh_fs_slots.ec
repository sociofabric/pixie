(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH forward secrecy for ALL THREE surviving-secret slots (frontier).          *)
(*                                                                              *)
(* Instantiates the generalized slot theorem (slot_fs.ec) for each of the three   *)
(* shared secrets. Each gives: if THAT secret survives, the session-key advantage  *)
(* is bounded by X-Wing IND-CCA + KDF-PRF. Together they cover every case of the   *)
(* eCK AND-structure freshness predicate (fresh unless ALL THREE are recovered).   *)
(*                                                                              *)
(*   SlotE.forward_secrecy : ss_E survives (ephemeral) -- classic forward secrecy  *)
(*   SlotH.forward_secrecy : ss_H survives (dk_B safe) -- KCI / weak-PFS          *)
(*   SlotR.forward_secrecy : ss_R survives (dk_A safe)                            *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.
require Slot_fs.

op [lossless] dsk : ckey distr.

(* ss_E survives: challenge = ephemeral secret, placed at ek_A (transcript field 3,
   ciphertext field 6) and at KDF argument 3. ctx = (DK_A, DK_B, ct_H, ct_R, cid). *)
clone Slot_fs as SlotE with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey,
  op   dsk   <- dsk,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript c.`1 c.`2 pk c.`3 c.`4 ct c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) => k_sess o1 o2 ch h)
  proof dsk_ll by exact dsk_ll.

(* ss_H survives: challenge = hello secret, placed at DK_B (transcript field 2,
   ciphertext field 4) and at KDF argument 1. ctx = (DK_A, ek_A, ct_R, ct_E, cid). *)
clone Slot_fs as SlotH with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey,
  op   dsk   <- dsk,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript c.`1 pk c.`2 ct c.`3 c.`4 c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) => k_sess ch o1 o2 h)
  proof dsk_ll by exact dsk_ll.

(* ss_R survives: challenge = reply secret, placed at DK_A (transcript field 1,
   ciphertext field 5) and at KDF argument 2. ctx = (DK_B, ek_A, ct_H, ct_E, cid). *)
clone Slot_fs as SlotR with
  type ctx   <- pkey * pkey * ciphertext * ciphertext * cid,
  type oty   <- ckey,
  op   dsk   <- dsk,
  op   place <- (fun (pk : pkey) (ct : ciphertext)
                     (c : pkey * pkey * ciphertext * ciphertext * cid) =>
                   transcript pk c.`1 c.`2 c.`3 ct c.`4 c.`5),
  op   mix   <- (fun (ch o1 o2 : key) (h : htrans) => k_sess o1 ch o2 h)
  proof dsk_ll by exact dsk_ll.
