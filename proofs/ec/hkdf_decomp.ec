(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* HKDF = Expand ∘ Extract — decomposing the forward-secrecy KDF-PRF lever.       *)
(*                                                                              *)
(* The forward-secrecy proofs (cdh_fs.ec, slot_fs.ec) turn on ONE assumption: the *)
(* session key  k_sess = KDF(ss_H, ss_R, ss_E ; PSess, h)  is pseudorandom when   *)
(* the surviving shared secret is uniform, even given the other two.  That is used *)
(* there as a monolithic "KDF is a PRF" black box.  The SOTA key-schedule analyses *)
(* (Krawczyk et al. for TLS 1.3; the MLS work) do NOT assume the KDF whole — they  *)
(* reduce it to HKDF's actual two-step construction:                              *)
(*                                                                              *)
(*     PRK   = HKDF-Extract(salt, IKM)     -- a DUAL-PRF   (hkdf_extract.ec)       *)
(*     okey  = HKDF-Expand(PRK, label)     -- a PRF        (hkdf_expand.ec)        *)
(*                                                                              *)
(* This file does that reduction, machine-checked: the positional KDF-PRF          *)
(* advantage (surviving secret uniform -> session key ~ random) is bounded by       *)
(*     dual-PRF(Extract)  +  PRF(Expand).                                         *)
(* No new monolithic KDF assumption — only the two HMAC-level assumptions HKDF's    *)
(* own definition rests on.  This is the standard-model (PQ-sound) decomposition.  *)
(*                                                                              *)
(* Generic over the surviving-secret POSITION via the IKM arrangement `arr`        *)
(* (challenge secret + the two known secrets -> ordered IKM), so cdh_fs_hkdf.ec     *)
(* instantiates it for ss_E / ss_H / ss_R.  Single output (purpose PSess); the      *)
(* multi-query lift that also reveals tau_A/tau_B rides Expand's multi-query PRF     *)
(* (hkdf_expand.ec) exactly as cdh_fs_mq.ec lifts the monolithic lever.            *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr StdOrder FMap.
require import Kem Cdh_proto.
require Hkdf_extract Hkdf_expand.
import RealOrder.

(* ---- HKDF primitives, as abstract ops (the assumption layer) --------------- *)
type salt.
type prk.

op salt0   : salt.                                  (* fixed public salt *)
op Extract : salt -> (key * key * key) -> prk.      (* HKDF-Extract (HMAC) *)
op Expand  : prk  -> (purpose * htrans) -> ckey.    (* HKDF-Expand  (HMAC) *)

(* Place the challenged (surviving) secret + the two known secrets into the
   ordered IKM triple.  Instantiated per slot: (o1,o2,ch) / (ch,o1,o2) / (o1,ch,o2). *)
op arr : key -> key -> key -> (key * key * key).

op [lossless] dprk : prk distr.                     (* uniform PRK *)
op [lossless] dsk  : ckey distr.                    (* uniform session key *)

(* HKDF, spelled out (RFC 5869): derive = Expand ∘ Extract. *)
op deriveHK (ch o1 o2 : key) (h : htrans) : ckey =
  Expand (Extract salt0 (arr ch o1 o2)) (PSess, h).

(* ---- Clone the two HMAC-level assumptions with these types ----------------- *)
clone import Hkdf_extract as X with
  type salt <- salt,
  type sec  <- key,
  type pub  <- key * key,
  type kmat <- key * key * key,
  type prk  <- prk,
  op   Extract   <- Extract,
  op   salt0     <- salt0,
  op   place_ikm <- (fun (s : key) (u : key * key) => arr s u.`1 u.`2),
  op   dsec <- dkey,
  op   dprk <- dprk
  proof dsec_ll by exact dkey_ll,
        dprk_ll by exact dprk_ll.

clone import Hkdf_expand as E with
  type prk   <- prk,
  type label <- purpose * htrans,
  type okey  <- ckey,
  op   Expand <- Expand,
  op   dprk  <- dprk,
  op   dokey <- dsk
  proof dprk_ll  by exact dprk_ll,
        dokey_ll by exact dsk_ll.

(* ---- The positional forward-secrecy PRF experiment ------------------------- *)
(* An FS distinguisher fixes the two COMPROMISED secrets and the transcript, then
   tries to tell the real session key (surviving secret uniform, run through HKDF)
   from a uniform key.  This is the "surviving secret uniform -> session key ~
   random" hop of forward secrecy — the term cdh_fs_full.forward_secrecy leaves as
   an abstract KDF-PRF advantage. *)
module type FSAdv = {
  proc setup() : key * key * htrans
  proc distinguish(k : ckey) : bool
}.

module FSExpHK (A : FSAdv) = {
  proc real() : bool = {
    var o1, o2, h, ch, k, b;
    ch <$ dkey;                              (* surviving secret, uniform *)
    (o1, o2, h) <@ A.setup();
    k <- deriveHK ch o1 o2 h;                (* = k_sess through HKDF *)
    b <@ A.distinguish(k);
    return b;
  }
  proc rand() : bool = {
    var o1, o2, h, k, b;
    (o1, o2, h) <@ A.setup();
    k <$ dsk;
    b <@ A.distinguish(k);
    return b;
  }
}.

(* ---- Reduction to HKDF-Extract's dual-PRF (hop 1) -------------------------- *)
(* The surviving secret is the dual-PRF's hidden key; the two known secrets are the
   adversary-chosen public IKM part; the extracted PRK feeds Expand at PSess. *)
module RedX (A : FSAdv) : X.XAdv = {
  var hh : htrans
  proc choose() : key * key = {
    var o1, o2, h;
    (o1, o2, h) <@ A.setup();
    hh <- h;
    return (o1, o2);
  }
  proc guess(p : prk) : bool = {
    var b;
    b <@ A.distinguish(Expand p (PSess, hh));
    return b;
  }
}.

(* ---- Reduction to HKDF-Expand's PRF (hop 2) ------------------------------- *)
(* The FS distinguisher's single derivation is one Expand of the hidden PRK at the
   PSess label: `choose` fixes that label; `guess` receives Expand(PRK, PSess‖h) —
   real (the true session key) or uniform — and runs the distinguisher. *)
module RedE (A : FSAdv) : E.EAdv = {
  proc choose() : purpose * htrans = {
    var o1, o2, h;
    (o1, o2, h) <@ A.setup();
    return (PSess, h);
  }
  proc guess(y : ckey) : bool = {
    var b;
    b <@ A.distinguish(y);
    return b;
  }
}.

(* hop-1 real: the real session key IS Extract-at-the-secret then Expand. *)
equiv hop1_real (A <: FSAdv{-RedX}) :
  X.XReal(RedX(A)).main ~ FSExpHK(A).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto=> />.
qed.

(* the hybrid: uniform PRK.  X-ideal (Extract replaced by uniform) IS Expand keyed
   on a uniform PRK at PSess = the Expand-PRF real world. *)
equiv hop_bridge (A <: FSAdv{-RedX}) :
  X.XIdeal(RedX(A)).main ~ E.EReal(RedE(A)).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto=> />.
qed.

(* hop-2 ideal: Expand's random output IS a fresh uniform session key. *)
equiv hop2_ideal (A <: FSAdv{-RedX}) :
  E.EIdeal(RedE(A)).main ~ FSExpHK(A).rand : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; rnd; wp; call (_: true); auto=> />.
qed.

(* ==== HKDF DECOMPOSITION ==================================================== *)
(* The forward-secrecy KDF-PRF advantage is bounded by
     dual-PRF(HKDF-Extract)  +  PRF(HKDF-Expand),
   with NO monolithic KDF assumption — only HKDF's two HMAC-level building blocks. *)
lemma fs_decomp &m (A <: FSAdv{-RedX}) :
  `| Pr[FSExpHK(A).real() @ &m : res] - Pr[FSExpHK(A).rand() @ &m : res] |
  <= `| Pr[X.XReal(RedX(A)).main()  @ &m : res]
      - Pr[X.XIdeal(RedX(A)).main() @ &m : res] |          (* HKDF-Extract dual-PRF *)
   + `| Pr[E.EReal(RedE(A)).main()  @ &m : res]
      - Pr[E.EIdeal(RedE(A)).main() @ &m : res] |.          (* HKDF-Expand PRF *)
proof.
have e1 : Pr[X.XReal(RedX(A)).main()  @ &m : res] = Pr[FSExpHK(A).real() @ &m : res]
  by byequiv (hop1_real A).
have e2 : Pr[X.XIdeal(RedX(A)).main() @ &m : res] = Pr[E.EReal(RedE(A)).main() @ &m : res]
  by byequiv (hop_bridge A).
have e3 : Pr[E.EIdeal(RedE(A)).main() @ &m : res] = Pr[FSExpHK(A).rand() @ &m : res]
  by byequiv (hop2_ideal A).
rewrite e1 e2 e3.
by apply (ler_dist_add (Pr[E.EReal(RedE(A)).main() @ &m : res])).
qed.

(* ==== HKDF DECOMPOSITION, canonical form ==================================== *)
(* Same bound, but with HKDF-Extract's advantage stated as the CANONICAL, composable
   MULTI-QUERY dual-PRF (hkdf_extract.MQIND) rather than the single-query challenge
   form — via `X.sq_eq_mq` (single-query = the one-query instance of the canonical
   assumption).  This is the phrasing the TLS-1.3 / MLS key-schedule analyses use. *)
lemma fs_decomp_mq &m (A <: FSAdv{-RedX, -X.MQReal, -X.MQIdeal}) :
  `| Pr[FSExpHK(A).real() @ &m : res] - Pr[FSExpHK(A).rand() @ &m : res] |
  <= `| Pr[X.MQIND(X.Mq1(RedX(A))).real()  @ &m : res]
      - Pr[X.MQIND(X.Mq1(RedX(A))).ideal() @ &m : res] |    (* HKDF-Extract multi-query dual-PRF *)
   + `| Pr[E.EReal(RedE(A)).main()  @ &m : res]
      - Pr[E.EIdeal(RedE(A)).main() @ &m : res] |.           (* HKDF-Expand PRF *)
proof.
have he := X.sq_eq_mq &m (RedX(A)).
rewrite -he.
exact (fs_decomp &m A).
qed.

(* ==== HKDF DECOMPOSITION, fully canonical =================================== *)
(* Both halves in their canonical, composable MULTI-QUERY form: forward secrecy is
   bounded by the multi-query dual-PRF of HKDF-Extract plus the multi-query PRF of
   HKDF-Expand — the two HMAC-level assumptions HKDF is built from, each stated the
   way the TLS-1.3 / MLS key-schedule literature states it. *)
lemma fs_decomp_canonical &m
  (A <: FSAdv{-RedX, -X.MQReal, -X.MQIdeal, -E.MQEReal, -E.MQEIdeal}) :
  `| Pr[FSExpHK(A).real() @ &m : res] - Pr[FSExpHK(A).rand() @ &m : res] |
  <= `| Pr[X.MQIND(X.Mq1(RedX(A))).real()  @ &m : res]
      - Pr[X.MQIND(X.Mq1(RedX(A))).ideal() @ &m : res] |     (* HKDF-Extract multi-query dual-PRF *)
   + `| Pr[E.MQEIND(E.Emq1(RedE(A))).real()  @ &m : res]
      - Pr[E.MQEIND(E.Emq1(RedE(A))).ideal() @ &m : res] |.    (* HKDF-Expand multi-query PRF *)
proof.
have he := E.esq_eq_mq &m (RedE(A)).
rewrite -he.
exact (fs_decomp_mq &m A).
qed.
