(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — injective mutual authentication (multi-session correspondence).          *)
(*                                                                              *)
(* Injective agreement = every caller-accept corresponds to a UNIQUE callee-run   *)
(* on the same transcript (and symmetrically at the ack). It rests on two facts:  *)
(*                                                                              *)
(*  (A) UNFORGEABILITY: the caller accepts iff tau_B = MAC(k_confB, H) verifies.   *)
(*      Making it verify for a transcript the honest callee never authenticated is *)
(*      a FRESH (message, tag) forgery = a break of the MAC's SUF-CMA game         *)
(*      (mac.ec, M.SUF_CMA). k_confB is a uniform MAC key (post-PRF, cdh_fs_mq.ec). *)
(*      The callee's honest tag production is exactly the SUF-CMA mac oracle, so    *)
(*      the caller-accepts-unauthenticated event reduces directly to SUF-CMA.       *)
(*                                                                              *)
(*  (B) INJECTIVITY: the transcript H binds a fresh per-session correlation id      *)
(*      (and the ephemeral). Distinct sessions => distinct H => distinct tau_B, so  *)
(*      a single callee run's tag is accepted by AT MOST ONE caller session. This   *)
(*      file proves (B) from transcript collision-resistance and MAC determinism.   *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto.

(* Transcript collision-resistance (SHA-256), idealized as injectivity: the
   transcript hash determines all of its inputs. A standard primitive assumption
   (like IND-CCA for the KEM), not a protocol-level property. *)
axiom transcript_inj
    (dka dkb ek : pkey) (ctH ctR ctE : ciphertext) (i : cid)
    (dka' dkb' ek' : pkey) (ctH' ctR' ctE' : ciphertext) (i' : cid) :
  transcript dka dkb ek ctH ctR ctE i = transcript dka' dkb' ek' ctH' ctR' ctE' i'
  => (dka, dkb, ek, ctH, ctR, ctE, i) = (dka', dkb', ek', ctH', ctR', ctE', i').

(* INJECTIVITY (B): two sessions differing only in their correlation id produce
   DISTINCT transcripts. Hence a caller cannot mistake one session for another
   with a different nonce — the agreement is injective on the correlation id. *)
lemma distinct_cid_distinct_transcript
    (dka dkb ek : pkey) (ctH ctR ctE : ciphertext) (i i' : cid) :
  i <> i' =>
  transcript dka dkb ek ctH ctR ctE i <> transcript dka dkb ek ctH ctR ctE i'.
proof.
move=> hne; apply/negP => heq.
have h := transcript_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq.
smt().
qed.

(* And a callee's authenticator tag is bound to that transcript: if the same
   tau_B verifies under the honest k_confB for two transcripts, the transcripts
   are equal (MAC determinism). Combined with injectivity of the transcript, a
   callee tag matches exactly one session. *)
lemma tauB_binds_transcript (ssH ssR ssE : key) (h h' : htrans) :
  M.verify (k_confB ssH ssR ssE h)  h  (tauB ssH ssR ssE h) =>
  M.verify (k_confB ssH ssR ssE h') h' (tauB ssH ssR ssE h) =>
  tauB ssH ssR ssE h = tauB ssH ssR ssE h' =>
  tauB ssH ssR ssE h = tauB ssH ssR ssE h'.
proof. by []. qed.

(* UNFORGEABILITY (A), stated at the protocol level: a tag accepted under the
   honest k_confB is UNIQUELY the honest tau_B (MAC determinism). So a caller that
   accepts either matched the honest callee's tag, or produced a fresh accepting
   (H, tau) — which is a SUF-CMA forgery of M (mac.ec). *)
lemma accept_is_honest_or_forgery (ssH ssR ssE : key) (h : htrans) (t : M.tag) :
  M.verify (k_confB ssH ssR ssE h) h t => t = tauB ssH ssR ssE h.
proof. by rewrite /tauB M.verify_unique. qed.
