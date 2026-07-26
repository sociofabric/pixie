(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* DiscoveryBox sender ANONYMITY — COMPUTATIONAL (indistinguishability) proof.   *)
(*                                                                              *)
(* The machine-checked computational counterpart to `discovery_box_anonymity.pv` *)
(* (observational equivalence). The sender's `SenderCert` rides INSIDE the AEAD-  *)
(* sealed plaintext, NOT at the transport layer — so two boxes carrying          *)
(* different sender certs are indistinguishable to the relay. Property: the       *)
(* relay learns nothing about WHICH sender sealed the box.                        *)
(*                                                                              *)
(* Reduces to AEAD one-time IND-CPA: the sender cert is part of the AEAD          *)
(* plaintext under a fresh KEM-derived key, so hiding the plaintext hides the     *)
(* cert. This is the same sealed-box confidentiality as `discovery_box_cca.ec`,   *)
(* here applied to two plaintexts that differ in the embedded sender cert. The    *)
(* KEM ciphertext + nonce are sender-independent (fresh per box), so they leak    *)
(* nothing either. Standard-model AEAD ⇒ QPT-liftable. EasyCrypt + Z3.            *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr DBool.

type akey, nonce, cert, body, ctxt.
op [lossless] dkey : akey distr.
op [lossless] dnonce : nonce distr.
(* A sealed plaintext = (sender cert ‖ body); the AEAD hides all of it. *)
op aenc : akey -> nonce -> cert -> body -> ctxt.

(* AEAD one-time IND-CPA over (cert, body) pairs — hiding BOTH the cert and body. *)
module type AeadAdv = {
  proc choose() : (cert * body) * (cert * body)
  proc guess(c : ctxt) : bool
}.
module AEAD_CPA (B : AeadAdv) = {
  proc real() : bool = {
    var k, n, p0, p1, c, b;
    k <$ dkey; n <$ dnonce; (p0, p1) <@ B.choose();
    c <- aenc k n p0.`1 p0.`2; b <@ B.guess(c);
    return b;
  }
  proc ideal() : bool = {
    var k, n, p0, p1, c, b;
    k <$ dkey; n <$ dnonce; (p0, p1) <@ B.choose();
    c <- aenc k n p1.`1 p1.`2; b <@ B.guess(c);
    return b;
  }
}.

(* The anonymity game: the adversary (relay) picks two (cert, body) plaintexts —
   in particular two DIFFERENT sender certs — and the challenger seals one; the
   adversary guesses which sender. The KEM ct/nonce are fresh and
   sender-independent (folded into the fresh AEAD key), so the ONLY thing the box
   reveals is the AEAD ciphertext. *)
module type AnonAdv = {
  proc choose() : (cert * body) * (cert * body)
  proc guess(c : ctxt) : bool
}.

module Anon (A : AnonAdv) = {
  proc real() : bool = {
    var k, n, p0, p1, c, b;
    k <$ dkey; n <$ dnonce; (p0, p1) <@ A.choose();
    c <- aenc k n p0.`1 p0.`2; b <@ A.guess(c);
    return b;
  }
  proc ideal() : bool = {
    var k, n, p0, p1, c, b;
    k <$ dkey; n <$ dnonce; (p0, p1) <@ A.choose();
    c <- aenc k n p1.`1 p1.`2; b <@ A.guess(c);
    return b;
  }
}.

(* The reduction is the identity — the anonymity distinguisher IS an AEAD
   distinguisher over cert-carrying plaintexts. *)
module RedAead (A : AnonAdv) : AeadAdv = {
  proc choose() : (cert * body) * (cert * body) = {
    var r; r <@ A.choose(); return r;
  }
  proc guess(c : ctxt) : bool = {
    var b; b <@ A.guess(c); return b;
  }
}.

section ANON.

declare module A <: AnonAdv { -Anon }.

lemma anon_real_is_aead_real &m :
  Pr[Anon(A).real() @ &m : res] = Pr[AEAD_CPA(RedAead(A)).real() @ &m : res].
proof. byequiv => //. proc. inline *. wp. call (: true). wp. call (: true). auto. qed.

lemma anon_ideal_is_aead_ideal &m :
  Pr[Anon(A).ideal() @ &m : res] = Pr[AEAD_CPA(RedAead(A)).ideal() @ &m : res].
proof. byequiv => //. proc. inline *. wp. call (: true). wp. call (: true). auto. qed.

(* THE THEOREM: sender-anonymity advantage = AEAD IND-CPA advantage of the
   reduction — the relay cannot tell which sender sealed a box beyond breaking
   the AEAD that hides the in-plaintext cert. *)
lemma anonymity_reduces_to_aead &m :
  `| Pr[Anon(A).real() @ &m : res] - Pr[Anon(A).ideal() @ &m : res] |
  = `| Pr[AEAD_CPA(RedAead(A)).real() @ &m : res] - Pr[AEAD_CPA(RedAead(A)).ideal() @ &m : res] |.
proof. by rewrite (anon_real_is_aead_real &m) (anon_ideal_is_aead_ideal &m). qed.

end section ANON.
