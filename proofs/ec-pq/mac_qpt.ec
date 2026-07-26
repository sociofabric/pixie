(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: MAC-binding hop (mainline ec/cdh_envelope_mac.ec, ec/cdh_auth.ec)
   against a QUANTUM forger with a MAC oracle. Backs envelope v4 auth. *)
require import AllCore Distr FSet.
type mkey, msg, tag.
op [lossless] dmkey : mkey distr.
op mac : mkey -> msg -> tag.
op verify (k:mkey) (m:msg) (t:tag) : bool = mac k m = t.
module type MacO = { proc mac(m : msg) : tag }.
quantum module type QForger (O : MacO) = { proc forge() : msg * tag { O.mac } }.
module SUF_CMA (A : QForger) = {
  var k : mkey
  var qs : (msg * tag) fset
  module O = { proc mac(m:msg):tag = { var t; t<-mac k m; qs<-qs `|` fset1 (m,t); return t; } }
  proc main() : bool = { var m,t; k<$dmkey; qs<-fset0; (m,t)<@A(O).forge(); return verify k m t /\ ! mem qs (m,t); }
}.
module EnvBind (A : QForger) = {
  var k : mkey
  var qs : (msg * tag) fset
  module O = { proc mac(m:msg):tag = { var t; t<-mac k m; qs<-qs `|` fset1 (m,t); return t; } }
  proc main() : bool = { var m,t; k<$dmkey; qs<-fset0; (m,t)<@A(O).forge(); return verify k m t /\ ! mem qs (m,t); }
}.
module Red (A : QForger) (O : MacO) = { proc forge():msg*tag = { var r; r<@A(O).forge(); return r; } }.
section.
declare module A <: QForger { -SUF_CMA, -EnvBind }.
lemma env_mac_qpt &m : Pr[EnvBind(A).main() @ &m : res] = Pr[SUF_CMA(Red(A)).main() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: ={qs}(EnvBind,SUF_CMA) /\ EnvBind.k{1}=SUF_CMA.k{2}). + proc; auto. auto. qed.
end section.
