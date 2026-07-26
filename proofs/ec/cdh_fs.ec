(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — forward-secrecy / secrecy CORE (Slices 4 & 6, the PRF step).            *)
(*                                                                              *)
(* eCK freshness predicate: a session is fresh unless the adversary recovers ALL *)
(* THREE shared secrets ss_H, ss_R, ss_E — equivalently, the session key stays   *)
(* hidden if ANY ONE secret does. This file proves the cryptographic heart of    *)
(* that: with the surviving secret modeled as a fresh uniform value (the         *)
(* post-IND-CCA state, where the KEM makes an honest secret look uniform to an    *)
(* attacker lacking the private key), the session key is indistinguishable from   *)
(* random, reduced to the KDF's positional-PRF security in the ss_E slot.         *)
(*                                                                              *)
(* The ss_E (ephemeral / forward-secrecy) slot is the case surviving corruption  *)
(* of BOTH long-term keys, i.e. classic forward secrecy; ss_H/ss_R are symmetric.*)
(*                                                                              *)
(* SCOPE (honest): this is the SINGLE-QUERY positional PRF — it establishes that  *)
(* the session key alone is pseudorandom under one hidden secret. The natural     *)
(* strengthenings, tracked as the remaining frontier (formal/ec/README.md), are:  *)
(*   (1) MULTI-QUERY: also reveal tau_A/tau_B (the other PRK-derived keys) — needs*)
(*       the lazy-RO (kdf_prf.ec) game and its fresh-query lemma;                 *)
(*   (2) the IND-CCA step that justifies "surviving secret is uniform" from the   *)
(*       honest KEM (identical to cdh.cv's shipped secrecy hop);                  *)
(*   (3) the full multi-session eCK game (Send/Reveal/Corrupt/Test + freshness).  *)
(* No step here is admitted; the frontier is documented, not faked.              *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.

(* Uniform session key (the ideal/random branch). *)
op [lossless] dckey : ckey distr.

(* The session key is the KDF at purpose PSess (definitional helper). *)
lemma k_sessE (a b c : key) (h : htrans) : k_sess a b c h = derive a b c h PSess.
proof. by rewrite /k_sess. qed.

(* ---- Positional PRF (ss_E slot), single query ----------------------------- *)
(* Oracle keyed on a hidden ss_E; the query carries the public (ss_H, ss_R,
   purpose, transcript). Real answers with the KDF (= derive); Ideal answers with
   a fresh uniform key. A CDH forward-secrecy distinguisher IS such a PRF
   distinguisher — that is the content of the reduction below. *)
module type Oracle = {
  proc derive(ssH ssR : key, p : purpose, h : htrans) : ckey
}.

module type PRFAdv (O : Oracle) = {
  proc guess() : bool { O.derive }
}.

module RealO : Oracle = {
  var k : key                                   (* hidden ss_E *)
  proc init() : unit = { k <$ dkey; }
  proc derive(ssH ssR : key, p : purpose, h : htrans) : ckey = {
    return derive ssH ssR k h p;                (* the honest KDF output *)
  }
}.

module IdealO : Oracle = {
  proc derive(ssH ssR : key, p : purpose, h : htrans) : ckey = {
    var r; r <$ dckey; return r;                (* fresh uniform (single-query) *)
  }
}.

module IND (A : PRFAdv) = {
  proc real() : bool = { var b; RealO.init(); b <@ A(RealO).guess(); return b; }
  proc ideal() : bool = { var b;              b <@ A(IdealO).guess(); return b; }
}.

(* ---- The forward-secrecy experiment and the reduction --------------------- *)
(* An FS distinguisher chooses the compromised (ss_H, ss_R) and a transcript,
   then tries to tell the real session key from a uniform one. *)
module type FSAdv = {
  proc setup() : key * key * htrans
  proc distinguish(k : ckey) : bool
}.

module FSExp (A : FSAdv) = {
  proc real() : bool = {
    var ssH, ssR, h, ssE, k, b;
    ssE <$ dkey;
    (ssH, ssR, h) <@ A.setup();
    k <- k_sess ssH ssR ssE h;
    b <@ A.distinguish(k);
    return b;
  }
  proc rand() : bool = {
    var ssH, ssR, h, k, b;
    (ssH, ssR, h) <@ A.setup();
    k <$ dckey;
    b <@ A.distinguish(k);
    return b;
  }
}.

(* Reduction: an FS distinguisher becomes a positional-PRF distinguisher making a
   single query at purpose PSess. *)
module Red (A : FSAdv) (O : Oracle) = {
  proc guess() : bool = {
    var ssH, ssR, h, k, b;
    (ssH, ssR, h) <@ A.setup();
    k <@ O.derive(ssH, ssR, PSess, h);
    b <@ A.distinguish(k);
    return b;
  }
}.

(* Real PRF world reproduces the real session key: the hidden PRF key is ss_E and
   the oracle answer at PSess is exactly derive ss_H ss_R ss_E h PSess = k_sess. *)
equiv fs_real (A <: FSAdv{-RealO}) :
  IND(Red(A)).real ~ FSExp(A).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); rnd; auto=> />; smt(k_sessE).
qed.

(* Ideal PRF world reproduces the uniform session key. *)
equiv fs_rand (A <: FSAdv) :
  IND(Red(A)).ideal ~ FSExp(A).rand : ={glob A} ==> ={res}.
proof.
proc; inline *; sim.
qed.

(* Forward-secrecy / secrecy CORE: the session-key distinguishing advantage EQUALS
   the positional-PRF advantage of the reduction. If the KDF is a PRF in the ss_E
   slot, the session key is indistinguishable from random even when the attacker
   holds ss_H and ss_R (both long-term keys corrupted) — forward secrecy under the
   eCK freshness predicate for the ss_E case. *)
lemma fs_secrecy &m (A <: FSAdv{-RealO}) :
  `| Pr[FSExp(A).real() @ &m : res] - Pr[FSExp(A).rand() @ &m : res] |
  = `| Pr[IND(Red(A)).real() @ &m : res] - Pr[IND(Red(A)).ideal() @ &m : res] |.
proof.
have h1 : Pr[IND(Red(A)).real()  @ &m : res] = Pr[FSExp(A).real() @ &m : res]
  by byequiv (fs_real A).
have h2 : Pr[IND(Red(A)).ideal() @ &m : res] = Pr[FSExp(A).rand() @ &m : res]
  by byequiv (fs_rand A).
by rewrite h1 h2.
qed.
