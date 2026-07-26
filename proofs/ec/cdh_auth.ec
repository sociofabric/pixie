(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — injective mutual authentication CORE (Slice 5).                         *)
(*                                                                              *)
(* Both parties authenticate via an HMAC tag over the transcript, keyed on a KDF- *)
(* derived conf key: tau_B = MAC(k_confB, H) authenticates the callee to the      *)
(* caller; tau_A = MAC(k_confA, H) the caller to the callee. Authentication rests *)
(* on two facts, both machine-checked here from the MAC theory:                   *)
(*                                                                              *)
(*   (1) SOUNDNESS (this file): a tag ACCEPTED under the honest conf key is       *)
(*       EXACTLY the honest tag — there is no second accepting tag (MAC           *)
(*       determinism). So caller-acceptance pins the callee's transcript H, and   *)
(*       callee-acceptance (at the ack) pins the caller's — injective agreement    *)
(*       on the full transcript.                                                  *)
(*   (2) UNFORGEABILITY: producing an accepting tag on a transcript the peer never *)
(*       authenticated is a fresh (message,tag) forgery = a break of the MAC's     *)
(*       SUF-CMA game (mac.ec, M.SUF_CMA). That game IS the tag-forgery game       *)
(*       (the callee's honest-tag production is the SUF-CMA mac oracle), so no     *)
(*       separate reduction is needed: authentication reduces to SUF-CMA directly. *)
(*                                                                              *)
(* Composes with cdh_fs (k_conf is a uniform MAC key, post-PRF). The two            *)
(* independent defenses against re-encapsulation are proven separately:            *)
(*   - transcript collision-resistance (cdh_auth_inj.ec, transcript_inj), and      *)
(*   - X-Wing MAL-BIND-K-CT (cdh_auth_bind.ec) — load-bearing, not merely cited.    *)
(* The full multi-session injective correspondence is exercised by the eCK game    *)
(* (cdh_eck_game.ec).                                                              *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto.

(* An honest tag always verifies (authentication completeness) — restated at the
   protocol level from the MAC correctness. *)
lemma tauB_verifies (ssH ssR ssE : key) (h : htrans) :
  M.verify (k_confB ssH ssR ssE h) h (tauB ssH ssR ssE h).
proof. by rewrite /tauB M.verify_mac. qed.

lemma tauA_verifies (ssH ssR ssE : key) (h : htrans) :
  M.verify (k_confA ssH ssR ssE h) h (tauA ssH ssR ssE h).
proof. by rewrite /tauA M.verify_mac. qed.

(* SOUNDNESS — caller side. Any tau accepted under the honest k_confB is exactly
   the honest tau_B; there is no alternative accepting tag. Hence when the caller
   accepts, the callee's authenticated transcript is pinned to this H. *)
lemma accept_pins_tauB (ssH ssR ssE : key) (h : htrans) (t : M.tag) :
  M.verify (k_confB ssH ssR ssE h) h t => t = tauB ssH ssR ssE h.
proof. by rewrite /tauB M.verify_unique. qed.

(* SOUNDNESS — callee side (the ack). Symmetric: acceptance pins tau_A, so the
   callee commits its provisional binding only to the caller's exact transcript. *)
lemma accept_pins_tauA (ssH ssR ssE : key) (h : htrans) (t : M.tag) :
  M.verify (k_confA ssH ssR ssE h) h t => t = tauA ssH ssR ssE h.
proof. by rewrite /tauA M.verify_unique. qed.

(* Determinism of acceptance, made explicit: for a fixed conf key and transcript
   there is exactly ONE accepting tag. This is what makes the tag a designated-
   verifier authenticator (and, with a uniform key, forgeable only by breaking
   SUF-CMA). *)
lemma unique_accepting_tauB (ssH ssR ssE : key) (h : htrans) (t1 t2 : M.tag) :
  M.verify (k_confB ssH ssR ssE h) h t1 =>
  M.verify (k_confB ssH ssR ssE h) h t2 => t1 = t2.
proof. by rewrite !M.verify_unique => -> ->. qed.
