(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: signature-authorization hop (mainline ec/kt_resolve_soundness.ec,
   ec/kt_signature_authz.ec) against a QUANTUM forger with a sign oracle. *)
require import AllCore Distr FSet.
type sk, pk, entry, sig.
op [lossless] dkp : (sk * pk) distr.
op sign : sk -> entry -> sig.
op verify : pk -> entry -> sig -> bool.
module type SignO = { proc sign(e : entry) : sig }.
quantum module type QForger (O : SignO) = { proc forge(pk:pk) : entry * sig { O.sign } }.
module EUF (A : QForger) = {
  var sk : sk var pkv : pk var qe : entry fset
  module O = { proc sign(e:entry):sig = { qe<-qe `|` fset1 e; return sign sk e; } }
  proc main():bool = { var e,s; (sk,pkv)<$dkp; qe<-fset0; (e,s)<@A(O).forge(pkv); return verify pkv e s /\ ! mem qe e; }
}.
module KTWrite (A : QForger) = {
  var sk : sk var pkv : pk var qe : entry fset
  module O = { proc sign(e:entry):sig = { qe<-qe `|` fset1 e; return sign sk e; } }
  proc main():bool = { var e,s; (sk,pkv)<$dkp; qe<-fset0; (e,s)<@A(O).forge(pkv); return verify pkv e s /\ ! mem qe e; }
}.
module Red (A : QForger) (O : SignO) = { proc forge(pk:pk):entry*sig = { var r; r<@A(O).forge(pk); return r; } }.
section.
declare module A <: QForger { -EUF, -KTWrite }.
lemma kt_sig_qpt &m : Pr[KTWrite(A).main() @ &m : res] = Pr[EUF(Red(A)).main() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: ={qe}(KTWrite,EUF) /\ KTWrite.sk{1}=EUF.sk{2}). + proc; auto. auto. qed.
end section.
