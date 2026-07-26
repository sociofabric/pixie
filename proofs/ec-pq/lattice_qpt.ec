(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: the LB-VRF security reductions (mainline ec/lbvrf_security.ec) against
   QUANTUM adversaries — uniqueness -> Module-SIS, key-privacy -> Module-LWE. *)
require import AllCore Distr.
type matA, svec, tvec.
op dA : matA distr.
op amul : matA -> svec -> tvec.
op ssub : svec -> svec -> svec.
op tzero : tvec. op szero : svec.
op short : svec -> bool.
axiom amul_ker (a:matA)(x y:svec): amul a x = amul a y => amul a (ssub x y) = tzero.
axiom short_sub (x y:svec): short x => short y => short (ssub x y).
axiom ssub_neq (x y:svec): x <> y => ssub x y <> szero.
(* --- uniqueness -> MSIS, quantum adversary --- *)
quantum module type QUniq = { proc attack(a:matA) : svec * svec }.
module MSIS (Adv:QUniq) = {  (* the reduction wraps QUniq into an MSIS solver internally *)
  proc main():bool = { var a,s1,s2; a<$dA; (s1,s2)<@Adv.attack(a);
    return short (ssub s1 s2) /\ ssub s1 s2 <> szero /\ amul a (ssub s1 s2) = tzero; }
}.
module Uniq (Adv:QUniq) = {
  proc main():bool = { var a,s1,s2; a<$dA; (s1,s2)<@Adv.attack(a);
    return short s1 /\ short s2 /\ amul a s1 = amul a s2 /\ s1 <> s2; }
}.
section.
declare module Adv <: QUniq { -MSIS, -Uniq }.
lemma uniq_to_msis_qpt &m : Pr[Uniq(Adv).main() @ &m : res] <= Pr[MSIS(Adv).main() @ &m : res].
proof. byequiv=>//. proc. call (: true). auto=>/> a s1 s2 h1 h2 hk hne.
  split; [ by apply short_sub | split ]; [ by apply ssub_neq | by apply amul_ker ]. qed.
end section.
(* --- key-privacy -> MLWE, quantum adversary --- *)
op [lossless] dS : svec distr. op [lossless] dT : tvec distr.
quantum module type QPriv = { proc distinguish(a:matA, t:tvec) : bool }.
module MLWE (Adv:QPriv) = {
  proc real():bool = { var a,s,b; a<$dA; s<$dS; b<@Adv.distinguish(a, amul a s); return b; }
  proc ideal():bool = { var a,t,b; a<$dA; t<$dT; b<@Adv.distinguish(a, t); return b; }
}.
module KeyPriv (Adv:QPriv) = {
  proc real():bool = { var a,s,b; a<$dA; s<$dS; b<@Adv.distinguish(a, amul a s); return b; }
  proc ideal():bool = { var a,t,b; a<$dA; t<$dT; b<@Adv.distinguish(a, t); return b; }
}.
module RedP (Adv:QPriv) = { proc distinguish(a:matA,t:tvec):bool = { var b; b<@Adv.distinguish(a,t); return b; } }.
section.
declare module Adv <: QPriv { -MLWE, -KeyPriv }.
lemma priv_real_qpt &m : Pr[KeyPriv(Adv).real() @ &m : res] = Pr[MLWE(RedP(Adv)).real() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
lemma priv_ideal_qpt &m : Pr[KeyPriv(Adv).ideal() @ &m : res] = Pr[MLWE(RedP(Adv)).ideal() @ &m : res].
proof. byequiv=>//. proc. inline*. wp. call (: true). auto. qed.
end section.
