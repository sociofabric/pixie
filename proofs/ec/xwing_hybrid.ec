(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* X-Wing either-half security — the classical / post-quantum TWO-THEOREM split.   *)
(*                                                                              *)
(* X-Wing (ePrint 2024/039) is X25519 + ML-KEM-768 under one SHA3 combiner:        *)
(*     ss_XWing = SHA3-256(ss_MLKEM ‖ ss_X25519 ‖ ct_X25519 ‖ pk_X25519 ‖ label).  *)
(* Its whole point is EITHER-HALF security: the handshake stays secure if the       *)
(* X25519 half survives (a CLASSICAL adversary) OR the ML-KEM half survives (a       *)
(* QUANTUM / harvest-now-decrypt-later adversary).  PQXDH mechanizes this as two      *)
(* theorems (its Thm 2 / Thm 3); this file gives that split its own form here.        *)
(*                                                                              *)
(* WHAT IS MECHANIZED: the combiner is a DUAL-PRF — the combined secret is           *)
(* pseudorandom whenever EITHER component secret is uniform, the other component     *)
(* and the public context adversary-known.  We reuse the dual-PRF theory             *)
(* (hkdf_extract.ec) cloned twice: `HalfC` puts the secret in the X25519 slot        *)
(* (classical world), `HalfQ` in the ML-KEM slot (post-quantum world).  Each is a     *)
(* full dual-PRF game (single-query challenge + canonical multi-query, linked by      *)
(* sq_eq_mq).  The two clones ARE the two theorems; the only difference is which      *)
(* component carries the entropy.                                                    *)
(*                                                                              *)
(* WHAT IS INHERITED (per the article's honest edge §6): that each COMPONENT is       *)
(* IND-CCA — X25519 gap-CDH (classical) and ML-KEM-768 IND-CCA (post-quantum) — is    *)
(* the X-Wing paper's hybrid theorem (ePrint 2024/039; Binding Security of Combined   *)
(* KEMs 2025/1416).  We assume-and-cite the component security; we mechanize that the *)
(* COMBINER turns either component's security into a pseudorandom shared secret.       *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem.
require Hkdf_extract.

(* A component (X25519 or ML-KEM) shared secret, and the combiner's public context
   (ct_X25519, pk_X25519, label). *)
type compsec.
type xctx.

(* The SHA3 combiner producing the X-Wing shared secret (a KEM `key`). *)
op comb : compsec -> compsec -> xctx -> key.

op [lossless] dcomp : compsec distr.       (* uniform component secret *)
op [lossless] dxkey : key distr.           (* uniform combined secret (ideal) *)

(* ---- CLASSICAL world: the X25519 component carries the entropy -------------- *)
(* ss_X25519 uniform (curve unbroken); ss_MLKEM + context adversary-known. *)
clone Hkdf_extract as HalfC with
  type salt <- unit,
  type sec  <- compsec,
  type pub  <- compsec * xctx,
  type kmat <- compsec * compsec * xctx,
  type prk  <- key,
  op   Extract   <- (fun (_ : unit) (m : compsec * compsec * xctx) => comb m.`1 m.`2 m.`3),
  op   salt0     <- tt,
  op   place_ikm <- (fun (s : compsec) (u : compsec * xctx) => (s, u.`1, u.`2)),
  op   dsec <- dcomp,
  op   dprk <- dxkey
  proof dsec_ll by exact dcomp_ll,
        dprk_ll by exact dxkey_ll.

(* ---- POST-QUANTUM world: the ML-KEM component carries the entropy ----------- *)
(* ss_MLKEM uniform (lattice unbroken); ss_X25519 + context adversary-known. *)
clone Hkdf_extract as HalfQ with
  type salt <- unit,
  type sec  <- compsec,
  type pub  <- compsec * xctx,
  type kmat <- compsec * compsec * xctx,
  type prk  <- key,
  op   Extract   <- (fun (_ : unit) (m : compsec * compsec * xctx) => comb m.`1 m.`2 m.`3),
  op   salt0     <- tt,
  op   place_ikm <- (fun (s : compsec) (u : compsec * xctx) => (u.`1, s, u.`2)),
  op   dsec <- dcomp,
  op   dprk <- dxkey
  proof dsec_ll by exact dcomp_ll,
        dprk_ll by exact dxkey_ll.

(* ---- The two theorems, one difference -------------------------------------- *)
(* CLASSICAL: if the X25519 half is secure (its component ~ uniform), the X-Wing
   combined secret is pseudorandom.  The combiner distinguishing advantage is the
   HalfC dual-PRF advantage; its single-query and canonical multi-query forms agree. *)
lemma xwing_classical &m (A <: HalfC.XAdv{-HalfC.MQReal, -HalfC.MQIdeal}) :
  `| Pr[HalfC.XReal(A).main()  @ &m : res]
   - Pr[HalfC.XIdeal(A).main() @ &m : res] |
  = `| Pr[HalfC.MQIND(HalfC.Mq1(A)).real()  @ &m : res]
     - Pr[HalfC.MQIND(HalfC.Mq1(A)).ideal() @ &m : res] |.
proof. exact (HalfC.sq_eq_mq &m A). qed.

(* POST-QUANTUM: symmetric, resting on the ML-KEM-768 half only (X25519 dropped) —
   PQXDH's Theorem 3 shape.  Same combiner, entropy in the ML-KEM slot. *)
lemma xwing_pq &m (A <: HalfQ.XAdv{-HalfQ.MQReal, -HalfQ.MQIdeal}) :
  `| Pr[HalfQ.XReal(A).main()  @ &m : res]
   - Pr[HalfQ.XIdeal(A).main() @ &m : res] |
  = `| Pr[HalfQ.MQIND(HalfQ.Mq1(A)).real()  @ &m : res]
     - Pr[HalfQ.MQIND(HalfQ.Mq1(A)).ideal() @ &m : res] |.
proof. exact (HalfQ.sq_eq_mq &m A). qed.
