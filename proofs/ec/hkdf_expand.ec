(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* HKDF-Expand as a PRF — the SECOND half of the HKDF decomposition.              *)
(*                                                                              *)
(* RFC 5869: okey = Expand(PRK, label ‖ info) = HMAC(PRK, ...).  This is the       *)
(* STANDARD PRF direction: HMAC keyed on its first (key) argument, the PRK.         *)
(*                                                                              *)
(* CANONICAL form (the named, composable assumption): a MULTI-QUERY PRF — an oracle *)
(* keyed on the hidden uniform PRK, answering `eval(x) = Expand(PRK, x)` at any      *)
(* labels, vs a lazily-sampled random function (`MQEIND` below).  The CDH key        *)
(* schedule expands the SAME PRK at the three purpose labels (k_confA, k_confB,      *)
(* k_session), so the multi-query form is exactly what captures revealing the        *)
(* sibling conf keys (tau_A/tau_B) — no separate hybrid needed.                     *)
(*                                                                              *)
(* SINGLE-QUERY challenge form (`EReal`/`EIdeal`): the forward-secrecy session-key   *)
(* derivation is one Expand of the PRK (at PSess).  DERIVED from the canonical       *)
(* multi-query form (`esq_eq_mq`): a single-query distinguisher is exactly a         *)
(* multi-query one that queries once, so its advantage equals the canonical          *)
(* advantage of that one-query reduction.                                           *)
(*                                                                              *)
(* multi-query advantage of A = |Pr[MQEIND(A).real : res] - Pr[MQEIND(A).ideal]|;   *)
(* single-query advantage of A = |Pr[EReal(A).main : res] - Pr[EIdeal(A).main]|.    *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FMap.

type prk.
type label.
type okey.

op Expand : prk -> label -> okey.

op [lossless] dprk  : prk distr.           (* uniform PRK (the PRF key) *)
op [lossless] dokey : okey distr.          (* uniform output key (the ideal branch) *)

module type EAdv = {
  proc choose() : label
  proc guess(y : okey) : bool
}.

module EReal (A : EAdv) = {
  proc main() : bool = {
    var k, x, b;
    k <$ dprk;                             (* hidden uniform PRK *)
    x <@ A.choose();
    b <@ A.guess(Expand k x);
    return b;
  }
}.

module EIdeal (A : EAdv) = {
  proc main() : bool = {
    var x, y, b;
    x <@ A.choose();
    y <$ dokey;                            (* output replaced by uniform *)
    b <@ A.guess(y);
    return b;
  }
}.

(* Non-vacuity anchor: a distinguisher that ignores the output cannot separate the
   worlds. *)
module EConst : EAdv = {
  proc choose() : label = { return witness; }
  proc guess(y : okey) : bool = { return true; }
}.

lemma econst_real  : hoare [ EReal(EConst).main  : true ==> res ].
proof. proc; inline *; auto. qed.

lemma econst_ideal : hoare [ EIdeal(EConst).main : true ==> res ].
proof. proc; inline *; auto. qed.

(* ==== CANONICAL multi-query PRF ============================================ *)
(* The named, composable assumption: an oracle keyed on the hidden PRK, queried at
   any labels, vs a lazily-sampled random function.  Captures expanding the same
   PRK at several purpose labels (k_confA/k_confB/k_session) directly. *)
module type EOracle = {
  proc eval(x : label) : okey
}.

module type EMQAdv (O : EOracle) = {
  proc guess() : bool { O.eval }
}.

module MQEReal : EOracle = {
  var k : prk
  proc init() : unit = { k <$ dprk; }
  proc eval(x : label) : okey = { return Expand k x; }
}.

module MQEIdeal : EOracle = {
  var m : (label, okey) fmap
  proc init() : unit = { m <- empty; }
  proc eval(x : label) : okey = {
    var y;
    if (x \notin m) { y <$ dokey; m.[x] <- y; }
    return oget m.[x];
  }
}.

module MQEIND (A : EMQAdv) = {
  proc real()  : bool = { var b; MQEReal.init();  b <@ A(MQEReal).guess();  return b; }
  proc ideal() : bool = { var b; MQEIdeal.init(); b <@ A(MQEIdeal).guess(); return b; }
}.

(* Non-vacuity anchor. *)
module MQEConst (O : EOracle) = {
  proc guess() : bool = { return true; }
}.
lemma mqeconst_real  : hoare [ MQEIND(MQEConst).real  : true ==> res ].
proof. proc; inline *; auto. qed.
lemma mqeconst_ideal : hoare [ MQEIND(MQEConst).ideal : true ==> res ].
proof. proc; inline *; auto. qed.

(* ---- Single-query DERIVED from canonical multi-query ---------------------- *)
(* A single-query challenge distinguisher is a multi-query one that queries the
   oracle ONCE: run `choose`, make the one `eval` query, run `guess`. *)
module Emq1 (A : EAdv) (O : EOracle) = {
  proc guess() : bool = {
    var x, y, b;
    x <@ A.choose();
    y <@ O.eval(x);
    b <@ A.guess(y);
    return b;
  }
}.

(* real: eval at the hidden PRK reproduces the single-query real world. *)
equiv esq_mq_real (A <: EAdv{-MQEReal}) :
  MQEIND(Emq1(A)).real ~ EReal(A).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto=> />.
qed.

(* ideal: one query on the empty map is a single fresh sample — the single-query
   ideal (both sample after `choose`, so no reorder; strip the taken lazy branch,
   couple the two fresh samples). *)
equiv esq_mq_ideal (A <: EAdv{-MQEIdeal}) :
  MQEIND(Emq1(A)).ideal ~ EIdeal(A).main : ={glob A} ==> ={res}.
proof.
proc; inline *.
seq 2 1 : (={glob A} /\ ={x} /\ MQEIdeal.m{1} = empty); first by call (_: true); auto.
rcondt{1} 2; first by auto; smt(mem_empty).
wp; call (_: true); wp; rnd; auto=> />; smt(get_set_sameE).
qed.

(* The single-query advantage EQUALS the canonical multi-query advantage of the
   one-query reduction: single-query is a corollary of the canonical assumption. *)
lemma esq_eq_mq &m (A <: EAdv{-MQEReal, -MQEIdeal}) :
  `| Pr[EReal(A).main() @ &m : res] - Pr[EIdeal(A).main() @ &m : res] |
  = `| Pr[MQEIND(Emq1(A)).real()  @ &m : res]
     - Pr[MQEIND(Emq1(A)).ideal() @ &m : res] |.
proof.
have hr : Pr[MQEIND(Emq1(A)).real()  @ &m : res] = Pr[EReal(A).main()  @ &m : res]
  by byequiv (esq_mq_real A).
have hi : Pr[MQEIND(Emq1(A)).ideal() @ &m : res] = Pr[EIdeal(A).main() @ &m : res]
  by byequiv (esq_mq_ideal A).
by rewrite hr hi.
qed.
