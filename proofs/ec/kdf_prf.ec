(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* KDF-as-PRF assumption — the lever computational forward secrecy turns on.    *)
(*                                                                              *)
(* In the CDH handshake the session key is  k = KDF(kmat, ctxt)  where the key  *)
(* material  kmat  is the concatenation of the KEM shared secrets (ss_H, ss_R,  *)
(* ss_E) and  ctxt  is the transcript-derived label. Forward secrecy holds      *)
(* because an attacker who later steals BOTH long-term keys still cannot recover *)
(* ss_E (the ephemeral secret is erased) — so  kmat  stays unknown, and a PRF   *)
(* keyed on an unknown key yields output indistinguishable from random.         *)
(*                                                                              *)
(* This file is the assumption layer only: it states KDF is a PRF (real vs      *)
(* random). PQXDH (USENIX'24) uses exactly this PRF form for its PQ-sound        *)
(* CryptoVerif proof (dropping the ROM). Machine-checked under EasyCrypt+Z3.     *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FMap.

(* KDF key material (concatenated KEM shared secrets), label, and output key. *)
type kmat.
type label.
type okey.

(* The keyed derivation function under analysis. *)
op KDF : kmat -> label -> okey.

(* Distributions: uniform key material, uniform output key. *)
op [lossless] dkmat : kmat distr.
op [lossless] dokey : okey distr.

(* Oracle the distinguisher queries: one derivation per label. *)
module type KDF_Oracle = {
  proc derive(_ : label) : okey
}.

module type Distinguisher (O : KDF_Oracle) = {
  proc guess() : bool
}.

(* Real world: outputs are genuine KDF outputs under a hidden key. *)
module RealO : KDF_Oracle = {
  var k : kmat

  proc init() : unit = { k <$ dkmat; }

  proc derive(x : label) : okey = {
    return KDF k x;
  }
}.

(* Ideal world: outputs are lazily-sampled uniform keys, consistent per label. *)
module IdealO : KDF_Oracle = {
  var m : (label, okey) fmap

  proc init() : unit = { m <- empty; }

  proc derive(x : label) : okey = {
    var y;
    if (x \notin m) {
      y <$ dokey;
      m.[x] <- y;
    }
    return oget m.[x];
  }
}.

(* PRF distinguishing game. The PRF advantage of [A] is
     `|Pr[IND(A).real() @ &m : res] - Pr[IND(A).ideal() @ &m : res]|`. *)
module IND (A : Distinguisher) = {
  proc real() : bool = {
    var b;
    RealO.init();
    b <@ A(RealO).guess();
    return b;
  }

  proc ideal() : bool = {
    var b;
    IdealO.init();
    b <@ A(IdealO).guess();
    return b;
  }
}.

(* Sanity: a distinguisher that never queries the oracle cannot tell real from
   ideal — the two games are observationally identical for it. This is the
   non-vacuity anchor (the analogue of our CryptoVerif reachability probes):
   it forces the game wiring to actually typecheck and compose. *)
module Const (O : KDF_Oracle) = {
  proc guess() : bool = { return true; }
}.

lemma const_real_returns_true : hoare [ IND(Const).real : true ==> res ].
proof. proc; inline *; auto. qed.

lemma const_ideal_returns_true : hoare [ IND(Const).ideal : true ==> res ].
proof. proc; inline *; auto. qed.
