(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Envelope header privacy (v3) — COMPUTATIONAL (indistinguishability) proof.    *)
(*                                                                              *)
(* The machine-checked computational counterpart to `envelope_header_privacy.pv` *)
(* (which proves it SYMBOLICALLY as observational equivalence). v3 header         *)
(* encryption moves the precise 27-value `type_tag` INTO the forward-secret       *)
(* sealed inner payload and exposes to the relay only a coarse 6-value            *)
(* `wake_class`. Property: two envelope kinds that share a `wake_class` are       *)
(* INDISTINGUISHABLE to the relay — the relay-visible view (wake_class ‖ sealed   *)
(* body) leaks nothing about which precise kind is inside.                       *)
(*                                                                              *)
(* Reduces to AEAD IND-CPA: the two chosen inner payloads (a) carry the SAME      *)
(* `wake_class` by construction (the adversary must pick a colliding pair), and   *)
(* (b) their precise kind rides only in the AEAD-sealed body, which hides it.     *)
(* So the relay view is a deterministic function of `wake_class` (equal on both)  *)
(* plus an AEAD ciphertext — indistinguishable by AEAD IND-CPA.                   *)
(*                                                                              *)
(* Honestly scoped, exactly as the .pv: kinds with DIFFERENT `wake_class` are     *)
(* NOT hidden (the relay needs the coarse class to pick a wake) — header          *)
(* encryption shrinks the leak from 27 kinds to 6 classes, it does not remove it. *)
(* Standard-model AEAD ⇒ QPT-liftable. Machine-checked under EasyCrypt + Z3.      *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr DBool.

(* ---- The sealed body is an AEAD; the precise kind lives inside it. --------- *)
type akey, nonce, payload, ctxt, wclass.
op [lossless] dkey : akey distr.
op [lossless] dnonce : nonce distr.
op aenc : akey -> nonce -> payload -> ctxt.
(* Each payload has a precise kind; `wake_of` projects it to the coarse class the
   relay sees. The relay view of an envelope = (wake_of payload, sealed body). *)
op wake_of : payload -> wclass.

(* AEAD one-time IND-CPA (the sealed body hides its plaintext). *)
module type AeadAdv = {
  proc choose() : payload * payload
  proc guess(c : ctxt) : bool
}.
module AEAD_CPA (B : AeadAdv) = {
  proc real() : bool = {
    var k, n, m0, m1, c, b;
    k <$ dkey; n <$ dnonce; (m0, m1) <@ B.choose(); c <- aenc k n m0; b <@ B.guess(c);
    return b;
  }
  proc ideal() : bool = {
    var k, n, m0, m1, c, b;
    k <$ dkey; n <$ dnonce; (m0, m1) <@ B.choose(); c <- aenc k n m1; b <@ B.guess(c);
    return b;
  }
}.

(* ---- The header-privacy game --------------------------------------------- *)
(* The adversary (the relay) picks two inner payloads that MUST share a
   wake_class (the `wake_of m0 = wake_of m1` side-condition — otherwise the leak
   is conceded); the challenger seals `mb` and hands back the RELAY VIEW =
   (wake_class, sealed body). The adversary guesses b. *)
module type HdrAdv = {
  proc choose() : payload * payload   (* with wake_of m0 = wake_of m1 *)
  proc guess(w : wclass, c : ctxt) : bool
}.

module HdrPriv (A : HdrAdv) = {
  proc real() : bool = {
    var k, n, m0, m1, c, b;
    k <$ dkey; n <$ dnonce;
    (m0, m1) <@ A.choose();
    c <- aenc k n m0;
    b <@ A.guess(wake_of m0, c);       (* relay view: coarse class + sealed body *)
    return b;
  }
  proc ideal() : bool = {
    var k, n, m0, m1, c, b;
    k <$ dkey; n <$ dnonce;
    (m0, m1) <@ A.choose();
    c <- aenc k n m1;
    b <@ A.guess(wake_of m1, c);
    return b;
  }
}.

(* The reduction: a header adversary IS an AEAD adversary. It forwards `choose`,
   and on `guess(c)` supplies the wake_class — which, on the colliding pair, is
   the SAME value in both worlds, so the reduction needs to compute it from
   EITHER payload. We thread the chosen payloads through module state so the
   wake_class handed to `A.guess` matches whichever plaintext was sealed. *)
module RedAead (A : HdrAdv) : AeadAdv = {
  var w : wclass
  proc choose() : payload * payload = {
    var m0, m1;
    (m0, m1) <@ A.choose();
    w <- wake_of m0;                   (* = wake_of m1 on the colliding pair *)
    return (m0, m1);
  }
  proc guess(c : ctxt) : bool = {
    var b;
    b <@ A.guess(w, c);
    return b;
  }
}.

section HDR.

declare module A <: HdrAdv { -RedAead }.

(* The header adversary must only submit colliding pairs: wake_of m0 = wake_of m1.
   (Modeled as a hypothesis on A.choose — the honest scoping the .pv also makes.) *)
declare axiom A_choose_collides :
  hoare [ A.choose : true ==> wake_of res.`1 = wake_of res.`2 ].

(* `A.choose ~ A.choose` giving equal results AND the collision on the shared
   value — the equiv version of A_choose_collides. *)
local equiv choose_collide :
  A.choose ~ A.choose :
    ={glob A} ==> ={res, glob A} /\ wake_of res.`1{1} = wake_of res.`2{1}.
proof. conseq (: ={glob A} ==> ={res, glob A}) A_choose_collides => //; sim. qed.

(* real side: the header-real game = AEAD-real of the reduction. The wake_class
   handed to guess is `wake_of m0` on both (RedAead stores `wake_of m0`). *)
lemma hdr_real_is_aead_real &m :
  Pr[HdrPriv(A).real() @ &m : res] = Pr[AEAD_CPA(RedAead(A)).real() @ &m : res].
proof.
byequiv => //. proc. inline *.
wp. call (: true). wp. call (: true). auto.
qed.

(* ideal side: LHS shows `wake_of m1`, RHS shows RedAead.w = `wake_of m0`; the
   collision (wake_of m0 = wake_of m1) makes them equal, so the views coincide. *)
lemma hdr_ideal_is_aead_ideal &m :
  Pr[HdrPriv(A).ideal() @ &m : res] = Pr[AEAD_CPA(RedAead(A)).ideal() @ &m : res].
proof.
byequiv => //. proc. inline *.
wp. call (: true).       (* guess: needs (wake_of m1{1}, c{1}) = (RedAead.w{2}, c{2}) *)
wp. call choose_collide. (* choose: equal results + wake_of m0{1} = wake_of m1{1} *)
auto => /#.
qed.

(* THE THEOREM: header-privacy advantage = AEAD IND-CPA advantage of the
   reduction — the relay cannot tell two same-wake_class kinds apart beyond
   breaking the AEAD that seals the precise kind. *)
lemma header_privacy_reduces_to_aead &m :
  `| Pr[HdrPriv(A).real() @ &m : res] - Pr[HdrPriv(A).ideal() @ &m : res] |
  = `| Pr[AEAD_CPA(RedAead(A)).real() @ &m : res] - Pr[AEAD_CPA(RedAead(A)).ideal() @ &m : res] |.
proof. by rewrite (hdr_real_is_aead_real &m) (hdr_ideal_is_aead_ideal &m). qed.

end section HDR.
