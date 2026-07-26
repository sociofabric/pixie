(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: AEAD IND-CPA hop (mainline ec/discovery_box_cca.ec,
   ec/envelope_header_privacy.ec, ec/discovery_box_anonymity.ec) against a
   QUANTUM distinguisher. Backs sealed-box confidentiality/anonymity + header priv. *)
require import AllCore Distr DBool.
type akey, nonce, ptxt, ctxt.
op [lossless] dkey : akey distr.
op [lossless] dnonce : nonce distr.
op aenc : akey -> nonce -> ptxt -> ctxt.
quantum module type QAdv = { proc choose() : ptxt * ptxt proc guess(c : ctxt) : bool }.
module AEAD (A : QAdv) = {
  proc real():bool = { var k,n,m0,m1,c,b; k<$dkey; n<$dnonce; (m0,m1)<@A.choose(); c<-aenc k n m0; b<@A.guess(c); return b; }
  proc ideal():bool = { var k,n,m0,m1,c,b; k<$dkey; n<$dnonce; (m0,m1)<@A.choose(); c<-aenc k n m1; b<@A.guess(c); return b; }
}.
module Box (A : QAdv) = {
  proc real():bool = { var k,n,m0,m1,c,b; k<$dkey; n<$dnonce; (m0,m1)<@A.choose(); c<-aenc k n m0; b<@A.guess(c); return b; }
  proc ideal():bool = { var k,n,m0,m1,c,b; k<$dkey; n<$dnonce; (m0,m1)<@A.choose(); c<-aenc k n m1; b<@A.guess(c); return b; }
}.
module Red (A : QAdv) = { proc choose():ptxt*ptxt = { var r; r<@A.choose(); return r; } proc guess(c:ctxt):bool = { var b; b<@A.guess(c); return b; } }.
section.
declare module A <: QAdv { -AEAD, -Box }.
lemma box_real_qpt &m : Pr[Box(A).real() @ &m : res] = Pr[AEAD(Red(A)).real() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). wp. call (: true). auto. qed.
lemma box_ideal_qpt &m : Pr[Box(A).ideal() @ &m : res] = Pr[AEAD(Red(A)).ideal() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). wp. call (: true). auto. qed.
end section.
