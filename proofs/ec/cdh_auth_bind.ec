(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — re-encapsulation resistance from KEM BINDING (defense-in-depth auth).    *)
(*                                                                              *)
(* SECOND-ORDER (defense-in-depth) — NOT required for authentication.               *)
(* cdh_auth_inj.ec ALREADY closes injective agreement via TRANSCRIPT collision-       *)
(* resistance (transcript_inj): distinct ciphertexts ⇒ distinct H ⇒ distinct tags.    *)
(* That alone suffices; the auth proof does not depend on KEM binding.  This file     *)
(* adds a SEPARATE, INDEPENDENT defense so the re-encapsulation path does not rest    *)
(* on SHA-256 collision-resistance as a single point of failure:                      *)
(*                                                                              *)
(*   the re-encapsulation path is ALSO closed by the KEM's OWN binding (X-Wing        *)
(*   MAL-BIND-K-CT), with NO dependence on transcript collision-resistance.           *)
(*                                                                              *)
(* So MAL-BIND-K-CT is a genuine belt-and-suspenders backstop here, not a necessity.  *)
(*                                                                              *)
(* Re-encapsulation confusion: two sessions decapsulate the SAME authenticating      *)
(* shared secret from DISTINCT ciphertexts (a malicious key generator).  They then   *)
(* derive the SAME conf key, so a tag valid in one session verifies in the other —   *)
(* a transferable authenticator across two DIFFERENT transcripts, breaking injective *)
(* agreement.  We show (1) the confusion really would transfer a tag, and (2) making *)
(* it happen is exactly a win in MAL_BIND_K_CT — so under X-Wing's binding it cannot  *)
(* occur, independently of SHA-256.  Two independent defenses, not one.             *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto.

(* (1) WHY it matters: a re-encapsulation collision at the ss_R position (distinct
   ciphertexts, equal non-reject secret) makes the two sessions' caller-auth conf
   keys EQUAL — so tau_A from one verifies under the other, across distinct H. *)
lemma reencap_transfers_tag
    (ssH ssE : key) (sk1 sk2 : skey) (ct1 ct2 : ciphertext) (h : htrans) :
  dec sk1 ct1 = dec sk2 ct2 =>
  k_confA ssH (odflt witness (dec sk1 ct1)) ssE h
    = k_confA ssH (odflt witness (dec sk2 ct2)) ssE h.
proof. by move=> ->. qed.

(* The protocol-level re-encapsulation event: an adversary outputs the two
   (secret-key, ciphertext) views that collide — same non-reject shared secret,
   DISTINCT ciphertexts. *)
module type ReencAdv = {
  proc confuse() : (skey * ciphertext) * (skey * ciphertext)
}.

module Reenc (A : ReencAdv) = {
  proc main() : bool = {
    var p1, p2;
    (p1, p2) <@ A.confuse();
    return    dec p1.`1 p1.`2 = dec p2.`1 p2.`2   (* same shared secret *)
           /\ dec p1.`1 p1.`2 <> None             (* real key (not reject) *)
           /\ p1.`2 <> p2.`2;                      (* distinct ciphertexts *)
  }
}.

(* (2) The reduction: inducing the re-encapsulation event IS winning MAL_BIND_K_CT.
   The binding adversary just forwards the confusion witness. *)
module RedBind (A : ReencAdv) : BindAdv = {
  proc find() : (skey * ciphertext) * (skey * ciphertext) = {
    var w;
    w <@ A.confuse();
    return w;
  }
}.

(* The re-encapsulation event's probability EQUALS the KEM binding advantage of the
   reduction: no gap, no transcript-CR needed.  So under X-Wing MAL-BIND-K-CT the
   re-encapsulation path is negligible on the KEM's own strength. *)
lemma reenc_reduces_to_binding (A <: ReencAdv) &m :
  Pr[Reenc(A).main() @ &m : res]
  = Pr[MAL_BIND_K_CT(RedBind(A)).main() @ &m : res].
proof.
byequiv (_: ={glob A} ==> ={res}) => //.
proc; inline *; wp; call (_: true); auto.
qed.
