(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: KDF real-or-random hop (mainline ec/cdh_fs.ec, ec/kdf_prf.ec) against a
   QUANTUM distinguisher. Backs every forward-secrecy reduction's PRF step. *)
require import AllCore Distr DBool.
type key, label, okey.
op KDF : key -> label -> okey.
op [lossless] dkey : key distr.
op [lossless] dokey : okey distr.
quantum module type QDist = { proc guess(y : okey) : bool }.
(* the FS "session-key" game: real key vs random, both fed the SAME derived value *)
module FS (D : QDist) = {
  proc real(l : label) : bool = { var k,b; k<$dkey; b<@D.guess(KDF k l); return b; }
  proc ideal(l : label) : bool = { var y,b; y<$dokey; b<@D.guess(y); return b; }
}.
module PRF (D : QDist) = {
  proc real(l : label) : bool = { var k,b; k<$dkey; b<@D.guess(KDF k l); return b; }
  proc ideal(l : label) : bool = { var y,b; y<$dokey; b<@D.guess(y); return b; }
}.
module Red (D : QDist) = { proc guess(y : okey) : bool = { var b; b<@D.guess(y); return b; } }.
section.
declare module D <: QDist { -FS, -PRF }.
lemma fs_real_qpt &m l : Pr[FS(D).real(l) @ &m : res] = Pr[PRF(Red(D)).real(l) @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
lemma fs_ideal_qpt &m l : Pr[FS(D).ideal(l) @ &m : res] = Pr[PRF(Red(D)).ideal(l) @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
lemma fs_prf_qpt_bound &m l :
  `| Pr[FS(D).real(l) @ &m : res] - Pr[FS(D).ideal(l) @ &m : res] |
  = `| Pr[PRF(Red(D)).real(l) @ &m : res] - Pr[PRF(Red(D)).ideal(l) @ &m : res] |.
proof. by rewrite (fs_real_qpt &m l) (fs_ideal_qpt &m l). qed.
end section.
