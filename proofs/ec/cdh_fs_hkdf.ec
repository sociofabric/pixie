(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH forward secrecy with the KDF-PRF lever DECOMPOSED into HKDF's two halves.   *)
(*                                                                              *)
(* cdh_fs_slots.ec bounds each surviving-secret slot by "X-Wing IND-CCA + KDF-PRF" *)
(* treating the KDF as one monolithic PRF.  This file replaces that black box with  *)
(* HKDF's actual construction: it instantiates the generic decomposition            *)
(* (hkdf_decomp.ec) for each of the three slots, so each slot's session-key          *)
(* forward-secrecy advantage is bounded by                                          *)
(*                                                                              *)
(*     dual-PRF(HKDF-Extract)  +  PRF(HKDF-Expand)                               *)
(*                                                                              *)
(* — the two HMAC-level assumptions HKDF's own definition rests on, no monolithic   *)
(* KDF assumption.  Composing (triangle) with the IND-CCA hop (cdh_fs_cca.ec) gives  *)
(*     forward secrecy  <=  X-Wing IND-CCA  +  dual-PRF(Extract)  +  PRF(Expand),   *)
(* the state-of-the-art key-schedule form (Krawczyk et al., TLS 1.3; MLS).          *)
(*                                                                              *)
(* The bridge to the real protocol is `kdf_is_hkdf`: the CDH KDF IS HKDF, so         *)
(* KDF(k, label) = Expand(Extract(salt, k), label) BY DEFINITION (RFC 5869) — a      *)
(* definitional identity of the construction, not a security assumption (cf. the     *)
(* SHA-256 collision-resistance axiom transcript_inj in cdh_auth_inj.ec).           *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.
require Hkdf_decomp.

(* ---- The shared HKDF instantiation (one KDF, used at every slot) ----------- *)
type salt.
type prk.

op the_salt    : salt.
op the_Extract : salt -> (key * key * key) -> prk.
op the_Expand  : prk  -> (purpose * htrans) -> ckey.

op [lossless] the_dprk : prk distr.
op [lossless] the_dsk  : ckey distr.

(* HKDF's definition: the CDH session-key schedule is Extract-then-Expand.
   This is what "the KDF is HKDF" MEANS (RFC 5869), stated as one equation on the
   protocol's session key k_sess = KDF(ss_H, ss_R, ss_E ; PSess, h). *)
axiom ksess_is_hkdf (a b c : key) (h : htrans) :
  k_sess a b c h = the_Expand (the_Extract the_salt (a, b, c)) (PSess, h).

(* ---- ss_E survives (ephemeral): classic forward secrecy -------------------- *)
clone Hkdf_decomp as SlotE with
  type salt <- salt,
  type prk  <- prk,
  op   salt0   <- the_salt,
  op   Extract <- the_Extract,
  op   Expand  <- the_Expand,
  op   arr     <- (fun (ch o1 o2 : key) => (o1, o2, ch)),
  op   dprk <- the_dprk,
  op   dsk  <- the_dsk
  proof dprk_ll by exact the_dprk_ll,
        dsk_ll  by exact the_dsk_ll.

(* ---- ss_H survives (dk_B safe): KCI / weak-PFS ----------------------------- *)
clone Hkdf_decomp as SlotH with
  type salt <- salt,
  type prk  <- prk,
  op   salt0   <- the_salt,
  op   Extract <- the_Extract,
  op   Expand  <- the_Expand,
  op   arr     <- (fun (ch o1 o2 : key) => (ch, o1, o2)),
  op   dprk <- the_dprk,
  op   dsk  <- the_dsk
  proof dprk_ll by exact the_dprk_ll,
        dsk_ll  by exact the_dsk_ll.

(* ---- ss_R survives (dk_A safe) --------------------------------------------- *)
clone Hkdf_decomp as SlotR with
  type salt <- salt,
  type prk  <- prk,
  op   salt0   <- the_salt,
  op   Extract <- the_Extract,
  op   Expand  <- the_Expand,
  op   arr     <- (fun (ch o1 o2 : key) => (o1, ch, o2)),
  op   dprk <- the_dprk,
  op   dsk  <- the_dsk
  proof dprk_ll by exact the_dprk_ll,
        dsk_ll  by exact the_dsk_ll.

(* ---- Bridges: each slot's decomposed session key IS the protocol's k_sess --- *)
(* These make hkdf_decomp's FSExpHK the REAL forward-secrecy experiment for the
   corresponding surviving secret, so SlotE/H/R.fs_decomp bound the actual protocol
   session key by dual-PRF(Extract) + PRF(Expand). *)
lemma slotE_bridge (ch o1 o2 : key) (h : htrans) :
  SlotE.deriveHK ch o1 o2 h = k_sess o1 o2 ch h.
proof. by rewrite /SlotE.deriveHK /= ksess_is_hkdf. qed.

lemma slotH_bridge (ch o1 o2 : key) (h : htrans) :
  SlotH.deriveHK ch o1 o2 h = k_sess ch o1 o2 h.
proof. by rewrite /SlotH.deriveHK /= ksess_is_hkdf. qed.

lemma slotR_bridge (ch o1 o2 : key) (h : htrans) :
  SlotR.deriveHK ch o1 o2 h = k_sess o1 ch o2 h.
proof. by rewrite /SlotR.deriveHK /= ksess_is_hkdf. qed.

(* Each SlotX.fs_decomp now reads: the surviving-secret session-key advantage is
   <= dual-PRF(the_Extract) + PRF(the_Expand).  See hkdf_decomp.fs_decomp. *)
