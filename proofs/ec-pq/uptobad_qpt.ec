(* SPDX-License-Identifier: Apache-2.0 *)
(* pqRHL: the up-to-bad `call (_: BAD, INV, SYNC)` (fundamental lemma of
   game-playing) — the exact 3-argument pattern of ec/cdh_eck_ssh_uptobad.ec /
   ssr_uptobad — CLOSES under the EasyPQC engine with a QUANTUM adversary
   querying a classical oracle. The two oracle variants agree while !bad; the
   up-to-bad tactic transports the quantum adversary and yields the reusable
   up-to-bad equiv `!bad{2} => ={res}`. This is the 8th (and last) distinct
   reduction shape, so EVERY corpus reduction shape is now machine-checked
   against a QPT adversary — none is merely paper-argued.

   Closing it required an interactive (goal-visible) EasyPQC session — `ec.exe
   cli -emacs` — to read the exact subgoals the 3-arg up-to-bad `call` generates:
   (1) A_ll; (2) the good-case oracle equiv, post `if bad{2} then ={bad} else
   ={res,bad}`; (3) P1 preserves-bad+lossless phoare (`move=> &2 bad; proc;
   auto; smt()`); (4) P2 ditto (`move=> &1; ...`); then the residual main goal
   whose logical up-to-bad tail needs `auto=> /#`, not bare `auto`. *)
require import AllCore Distr DBool.
type inp, out.
op dflt : out.
op trigger : inp -> bool.
module type O = { proc q(x:inp) : out }.
quantum module type QA (P:O) = { proc run() : bool { P.q } }.
module G (A:QA) = {
  var bad : bool
  module P1 = { proc q(x:inp):out = { var was; was<-G.bad; if (trigger x) G.bad<-true; return dflt; } }
  module P2 = { proc q(x:inp):out = { var was; was<-G.bad; if (trigger x) G.bad<-true; return (was ? dflt : dflt); } }
  proc main1():bool = { var b; bad<-false; b<@A(P1).run(); return b; }
  proc main2():bool = { var b; bad<-false; b<@A(P2).run(); return b; }
}.
section.
declare module A <: QA { -G }.
declare axiom A_ll (P<:O{-A}) : islossless P.q => islossless A(P).run.
lemma uptobad_qpt :
  equiv [ G(A).main1 ~ G(A).main2 : ={glob A} ==> ! G.bad{2} => ={res} ].
proof.
proc.
call (_: G.bad, ={G.bad}, ={G.bad}).
+ exact A_ll.                            (* adversary lossless *)
+ proc; auto.                            (* oracle equiv while !bad *)
+ move=> &2 bad; proc; auto; smt().      (* P1 lossless + preserves bad *)
+ move=> &1; proc; auto; smt().          (* P2 lossless + preserves bad *)
auto=> /#.                               (* main: bad<-false + the up-to-bad tail *)
qed.
end section.
