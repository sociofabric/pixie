(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: the guess/hybrid embedding step (mainline ec/cdh_eck_multi.ec,
   ec/cdh_eck_nsession.ec) against a QUANTUM adversary. The n-session bound is a
   triangle (adversary-free, lifts trivially) over per-position embedding
   reductions; here we mechanize one embedding: a 2-session distinguisher's
   session-0 hop reduces to a single-session KEM real-or-random, session 1
   simulated honestly. *)
require import AllCore Distr DBool.
type pkey, skey, key, ctxt, okey.
op dkg : (pkey*skey) distr.
op enc : pkey -> (key*ctxt) distr.
op [lossless] dkey : key distr.
op derive : key -> okey.
(* single-session KEM real-or-random *)
quantum module type Q1 = { proc guess(pk:pkey, ct:ctxt, y:okey) : bool }.
module KemROR (D:Q1) = {
  proc real():bool = { var pk,sk,k,ct,b; (pk,sk)<$dkg; (k,ct)<$enc pk; b<@D.guess(pk,ct,derive k); return b; }
  proc ideal():bool = { var pk,sk,k,kr,ct,b; (pk,sk)<$dkg; (k,ct)<$enc pk; kr<$dkey; b<@D.guess(pk,ct,derive kr); return b; }
}.
(* 2-session distinguisher; the session-0 hybrid step keeps session 1 REAL *)
quantum module type Q2 = { proc guess(pk:pkey, ct:ctxt, y0 y1:okey) : bool }.
module Hyb01 (D:Q2) = {
  (* G_real: session-0 key real ; G_hyb: session-0 key ideal ; session 1 real in both *)
  proc real():bool = { var pk,sk,k,ct,pk1,sk1,k1,ct1,b;
    (pk,sk)<$dkg; (k,ct)<$enc pk; (pk1,sk1)<$dkg; (k1,ct1)<$enc pk1;
    b<@D.guess(pk,ct,derive k, derive k1); return b; }
  proc hyb():bool = { var pk,sk,k,kr,ct,pk1,sk1,k1,ct1,b;
    (pk,sk)<$dkg; (k,ct)<$enc pk; kr<$dkey; (pk1,sk1)<$dkg; (k1,ct1)<$enc pk1;
    b<@D.guess(pk,ct,derive kr, derive k1); return b; }
}.
(* reduction: embed the single-session challenge at session 0, simulate session 1 real *)
module Red (D:Q2) : Q1 = {
  proc guess(pk:pkey, ct:ctxt, y0:okey):bool = { var pk1,sk1,k1,ct1,b;
    (pk1,sk1)<$dkg; (k1,ct1)<$enc pk1; b<@D.guess(pk,ct,y0, derive k1); return b; }
}.
section.
declare module D <: Q2 { -KemROR, -Hyb01 }.
lemma hyb_real_qpt &m : Pr[Hyb01(D).real() @ &m : res] = Pr[KemROR(Red(D)).real() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
lemma hyb_hyb_qpt &m : Pr[Hyb01(D).hyb() @ &m : res] = Pr[KemROR(Red(D)).ideal() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
lemma hyb01_reduces_to_kemror_qpt &m :
  `| Pr[Hyb01(D).real() @ &m : res] - Pr[Hyb01(D).hyb() @ &m : res] |
  = `| Pr[KemROR(Red(D)).real() @ &m : res] - Pr[KemROR(Red(D)).ideal() @ &m : res] |.
proof. by rewrite (hyb_real_qpt &m) (hyb_hyb_qpt &m). qed.
end section.
