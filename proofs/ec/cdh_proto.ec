(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH v1 — the interactive KEM+MAC deniable handshake, as an EasyCrypt model.   *)
(* Source of truth: protocol/deniable-handshake.md.                              *)
(*                                                                              *)
(* Three X-Wing encapsulations feed one KDF, which keys two HMAC tags:           *)
(*   ss_H = Encap(DK_B)   [caller->callee]   authenticates the callee            *)
(*   ss_R = Encap(DK_A)   [callee->caller]   authenticates the caller            *)
(*   ss_E = Encap(ek_A)   [callee->ephemeral] forward secrecy                    *)
(*   PRK  = KDF(ss_H, ss_R, ss_E ; transcript)                                   *)
(*   tau_B = MAC(k_confB, H),  tau_A = MAC(k_confA, H)                            *)
(*                                                                              *)
(* This file wires the primitive theories together with glued types and states   *)
(* the key schedule + honest-run correctness. Later slices add the games.        *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem.
require Kdf_prf Mac.

(* Transcript-hash type (SHA-256 output) and the conf/session key type
   (KDF output = MAC key). Correlation id + the KDF purpose selector. *)
type htrans.
type ckey.
type cid.
type purpose = [ PConfA | PConfB | PSess ].

(* Glue: the KDF's input key material is the triple of shared secrets; its label
   is (purpose, transcript); its output is a conf key. The MAC is keyed by that
   conf key over the transcript. *)
clone import Kdf_prf as P with
  type kmat  <- key * key * key,
  type label <- purpose * htrans,
  type okey  <- ckey.

clone import Mac as M with
  type mkey <- ckey,
  type msg  <- htrans.

(* ---- Transcript hash ------------------------------------------------------ *)
(* H = SHA-256(dom ‖ DK_A ‖ DK_B ‖ ek_A_pub ‖ ct_H ‖ ct_R ‖ ct_E ‖ cid).
   Modeled as an injective (collision-resistant) function of the public values. *)
op transcript :
  pkey -> pkey -> pkey -> ciphertext -> ciphertext -> ciphertext -> cid -> htrans.

(* ---- Key schedule --------------------------------------------------------- *)
op derive (ssH ssR ssE : key) (h : htrans) (p : purpose) : ckey =
  KDF (ssH, ssR, ssE) (p, h).

op k_confB (ssH ssR ssE : key) (h : htrans) : ckey = derive ssH ssR ssE h PConfB.
op k_confA (ssH ssR ssE : key) (h : htrans) : ckey = derive ssH ssR ssE h PConfA.
op k_sess  (ssH ssR ssE : key) (h : htrans) : ckey = derive ssH ssR ssE h PSess.

op tauB (ssH ssR ssE : key) (h : htrans) : tag = mac (k_confB ssH ssR ssE h) h.
op tauA (ssH ssR ssE : key) (h : htrans) : tag = mac (k_confA ssH ssR ssE h) h.

(* ---- Honest-run correctness (well-formedness anchor) ---------------------- *)
(* An honest execution: A encapsulates ss_H to B; B encapsulates ss_R to A and
   ss_E to the ephemeral. By KEM correctness both parties recover the SAME triple
   of shared secrets, so they derive equal conf keys and every tag verifies. This
   is the non-vacuity anchor: the modeled protocol actually runs. *)
module Correctness = {
  proc run(cidv : cid) : bool = {
    var pkA, skA, pkB, skB, ekp, eks;
    var ssH, ctH, ssR, ctR, ssE, ctE;
    var ssHb, ssRa, ssEa, h;
    (pkA, skA) <$ dkg;                (* caller long-term  *)
    (pkB, skB) <$ dkg;                (* callee long-term  *)
    (ekp, eks) <$ dkg;                (* caller ephemeral  *)
    (ssH, ctH) <$ enc pkB;            (* A -> B            *)
    (ssR, ctR) <$ enc pkA;            (* B -> A            *)
    (ssE, ctE) <$ enc ekp;            (* B -> ek_A         *)
    ssHb <- odflt witness (dec skB ctH);   (* callee decapsulates ss_H *)
    ssRa <- odflt witness (dec skA ctR);   (* caller decapsulates ss_R *)
    ssEa <- odflt witness (dec eks ctE);   (* caller decapsulates ss_E *)
    h <- transcript pkA pkB ekp ctH ctR ctE cidv;
    (* B builds tau_B from its view; A verifies with its view. *)
    return verify (k_confB ssH ssRa ssEa h) h (tauB ssHb ssR ssE h);
  }
}.

(* Pure collapse: under KEM correctness the two views coincide and tau_B verifies. *)
lemma tag_ok pkA skA pkB skB ekp eks ssH ctH ssR ctR ssE ctE h :
  (pkA, skA) \in dkg => (pkB, skB) \in dkg => (ekp, eks) \in dkg =>
  (ssH, ctH) \in enc pkB => (ssR, ctR) \in enc pkA => (ssE, ctE) \in enc ekp =>
  verify (k_confB ssH (odflt witness (dec skA ctR)) (odflt witness (dec eks ctE)) h) h
         (tauB (odflt witness (dec skB ctH)) ssR ssE h).
proof.
move=> hA hB hE hH hR hE2.
rewrite (correctness pkB skB ssH ctH hB hH).
rewrite (correctness pkA skA ssR ctR hA hR).
rewrite (correctness ekp eks ssE ctE hE hE2) /=.
by rewrite /tauB; exact: verify_mac.
qed.

lemma honest_correct : hoare [ Correctness.run : true ==> res ].
proof. proc; auto=> />; smt(tag_ok). qed.
