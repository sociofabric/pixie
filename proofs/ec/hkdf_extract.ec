(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* HKDF-Extract as a DUAL-PRF — the FIRST half of the HKDF decomposition.         *)
(*                                                                              *)
(* RFC 5869: HKDF = Expand ∘ Extract, with  PRK = Extract(salt, IKM) = HMAC(salt, *)
(* IKM).  In CDH the IKM is the concatenation of the KEM shared secrets and the   *)
(* salt is a FIXED public constant, so the entropy lives in the IKM, NOT the salt. *)
(* We therefore need the SWAPPED / "dual" direction: HMAC is a PRF keyed on its    *)
(* MESSAGE argument (the IKM) whenever that IKM carries a uniform secret, with the *)
(* salt as public input.  This is the dual-PRF assumption of Bellare ("New Proofs  *)
(* for NMAC and HMAC") and the TLS 1.3 key-schedule analysis (Krawczyk et al.):    *)
(* Extract turns min-entropy IKM into a uniform PRK.  It is a STANDARD-MODEL       *)
(* assumption (no random oracle) — hence PQ-sound, matching PQXDH's choice.        *)
(*                                                                              *)
(* CANONICAL form (the named, composable assumption): a MULTI-QUERY dual-PRF —      *)
(* an oracle keyed on the hidden uniform secret, answering `chal(u) = Extract(salt0, *)
(* place_ikm(s, u))` at adversary-chosen public IKM parts `u`, indistinguishable    *)
(* from a lazily-sampled random function of `u` (`MQIND` below).  This is how the    *)
(* TLS-1.3 / MLS key-schedule analyses state HKDF-Extract security, and it composes  *)
(* across a whole protocol suite.                                                   *)
(*                                                                              *)
(* SINGLE-QUERY challenge form (`XReal`/`XIdeal`): the protocol calls Extract        *)
(* EXACTLY ONCE per session, at the fixed salt.  Under eCK corruption the adversary  *)
(* knows the two non-surviving shared secrets — the PUBLIC part of the IKM — which   *)
(* it may choose; the SECRET part is the surviving shared secret, uniform and        *)
(* hidden.  `place_ikm sec pub` assembles the IKM with the secret in its slot.  This *)
(* is DERIVED from the canonical multi-query form (lemma `sq_eq_mq`): a single-query *)
(* distinguisher is exactly a multi-query one that queries once, so its advantage    *)
(* equals the canonical advantage of that one-query reduction.                       *)
(*                                                                              *)
(* multi-query advantage of A = |Pr[MQIND(A).real : res] - Pr[MQIND(A).ideal : res]|;*)
(* single-query advantage of A = |Pr[XReal(A).main : res] - Pr[XIdeal(A).main : res]|.*)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FMap.

type salt.       (* fixed public salt / domain constant *)
type sec.        (* the SECRET part of the IKM: a surviving KEM shared secret *)
type pub.        (* the PUBLIC (adversary-known) part of the IKM *)
type kmat.       (* the assembled IKM = HMAC message *)
type prk.        (* the extracted pseudorandom key = HMAC output *)

op Extract   : salt -> kmat -> prk.
op salt0     : salt.                       (* the fixed public salt *)
op place_ikm : sec -> pub -> kmat.         (* IKM: secret in its slot, rest public *)

op [lossless] dsec : sec distr.            (* uniform surviving secret *)
op [lossless] dprk : prk distr.            (* uniform PRK (the ideal branch) *)

(* Single-query dual-PRF distinguisher: two-phase and stateful.  `choose` fixes
   the PUBLIC IKM part (the shared secrets the adversary knows under corruption);
   it is then handed the PRK — real (Extract at the hidden uniform secret) or
   ideal (uniform) — and guesses.  Because A is stateful, `guess` sees whatever
   `choose` stored, so the two phases model one adaptive adversary. *)
module type XAdv = {
  proc choose() : pub
  proc guess(p : prk) : bool
}.

module XReal (A : XAdv) = {
  proc main() : bool = {
    var s, u, b;
    s <$ dsec;                                  (* hidden uniform surviving secret *)
    u <@ A.choose();                            (* adversary picks the public IKM part *)
    b <@ A.guess(Extract salt0 (place_ikm s u));
    return b;
  }
}.

module XIdeal (A : XAdv) = {
  proc main() : bool = {
    var u, p, b;
    p <$ dprk;                                  (* PRK replaced by uniform *)
    u <@ A.choose();
    b <@ A.guess(p);
    return b;
  }
}.

(* Non-vacuity anchor: a distinguisher that ignores the PRK cannot separate the
   worlds (both run its choose/guess identically).  Forces the wiring to compose. *)
module XConst : XAdv = {
  proc choose() : pub = { return witness; }
  proc guess(p : prk) : bool = { return true; }
}.

lemma xconst_real  : hoare [ XReal(XConst).main  : true ==> res ].
proof. proc; inline *; auto. qed.

lemma xconst_ideal : hoare [ XIdeal(XConst).main : true ==> res ].
proof. proc; inline *; auto. qed.

(* ==== CANONICAL multi-query dual-PRF ======================================= *)
(* The named, composable assumption: an oracle keyed on the hidden secret, queried
   at adversary-chosen public IKM parts, vs a lazily-sampled random function. *)
module type XOracle = {
  proc chal(u : pub) : prk
}.

module type XMQAdv (O : XOracle) = {
  proc guess() : bool { O.chal }
}.

module MQReal : XOracle = {
  var s : sec
  proc init() : unit = { s <$ dsec; }
  proc chal(u : pub) : prk = { return Extract salt0 (place_ikm s u); }
}.

module MQIdeal : XOracle = {
  var m : (pub, prk) fmap
  proc init() : unit = { m <- empty; }
  proc chal(u : pub) : prk = {
    var p;
    if (u \notin m) { p <$ dprk; m.[u] <- p; }
    return oget m.[u];
  }
}.

module MQIND (A : XMQAdv) = {
  proc real()  : bool = { var b; MQReal.init();  b <@ A(MQReal).guess();  return b; }
  proc ideal() : bool = { var b; MQIdeal.init(); b <@ A(MQIdeal).guess(); return b; }
}.

(* Non-vacuity anchor. *)
module MQConst (O : XOracle) = {
  proc guess() : bool = { return true; }
}.
lemma mqconst_real  : hoare [ MQIND(MQConst).real  : true ==> res ].
proof. proc; inline *; auto. qed.
lemma mqconst_ideal : hoare [ MQIND(MQConst).ideal : true ==> res ].
proof. proc; inline *; auto. qed.

(* ---- Single-query DERIVED from canonical multi-query ---------------------- *)
(* A single-query challenge distinguisher is exactly a multi-query one that queries
   the oracle ONCE: run `choose`, make the one `chal` query, run `guess`. *)
module Mq1 (A : XAdv) (O : XOracle) = {
  proc guess() : bool = {
    var u, p, b;
    u <@ A.choose();
    p <@ O.chal(u);
    b <@ A.guess(p);
    return b;
  }
}.

(* real: chal at the hidden secret reproduces the single-query real world. *)
equiv sq_mq_real (A <: XAdv{-MQReal}) :
  MQIND(Mq1(A)).real ~ XReal(A).main : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto=> />.
qed.

(* ideal: one query on the empty map is a single fresh sample — the single-query
   ideal.  (Reorder the ideal's sampling past `choose`, strip the always-taken
   lazy-map branch, then couple the two fresh samples.) *)
equiv sq_mq_ideal (A <: XAdv{-MQIdeal}) :
  MQIND(Mq1(A)).ideal ~ XIdeal(A).main : ={glob A} ==> ={res}.
proof.
proc; inline *.
swap{2} 1 1.
seq 2 1 : (={glob A} /\ ={u} /\ MQIdeal.m{1} = empty); first by call (_: true); auto.
rcondt{1} 2; first by auto; smt(mem_empty).
wp; call (_: true); wp; rnd; auto=> />; smt(get_set_sameE).
qed.

(* The single-query advantage EQUALS the canonical multi-query advantage of the
   one-query reduction: single-query is a corollary of the canonical assumption. *)
lemma sq_eq_mq &m (A <: XAdv{-MQReal, -MQIdeal}) :
  `| Pr[XReal(A).main() @ &m : res] - Pr[XIdeal(A).main() @ &m : res] |
  = `| Pr[MQIND(Mq1(A)).real()  @ &m : res]
     - Pr[MQIND(Mq1(A)).ideal() @ &m : res] |.
proof.
have hr : Pr[MQIND(Mq1(A)).real()  @ &m : res] = Pr[XReal(A).main()  @ &m : res]
  by byequiv (sq_mq_real A).
have hi : Pr[MQIND(Mq1(A)).ideal() @ &m : res] = Pr[XIdeal(A).main() @ &m : res]
  by byequiv (sq_mq_ideal A).
by rewrite hr hi.
qed.
