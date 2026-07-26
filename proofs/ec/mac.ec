(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Deterministic MAC — models HMAC-SHA256, the CDH authenticators tau_A/tau_B.   *)
(*                                                                              *)
(* Two properties the handshake proof needs:                                    *)
(*   - SUF-CMA (strong unforgeability): even after a mac oracle, the adversary   *)
(*     cannot produce a FRESH (message,tag) pair that verifies — the assumption  *)
(*     the injective-authentication proof reduces a forged acceptance to.        *)
(*   - DETERMINISM: verify k m t = (mac k m = t). This is load-bearing for       *)
(*     *perfect* deniability — the tag is a function of (key,message), so a       *)
(*     simulator that can derive the key computes the identical tag and the       *)
(*     transcript is reproduced exactly (no statistical slack).                  *)
(*                                                                              *)
(* Machine-checked under EasyCrypt + Z3.                                         *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FSet.

type mkey.
type msg.
type tag.

(* MAC-key distribution. In the protocol the key is a KDF output; the reduction
   argues it is PRF-random, i.e. distributed as [dmkey]. *)
op [lossless] dmkey : mkey distr.

(* Deterministic tag; verification is tag equality. *)
op mac : mkey -> msg -> tag.
op verify (k : mkey) (m : msg) (t : tag) : bool = mac k m = t.

(* ---- SUF-CMA -------------------------------------------------------------- *)
(* Advantage of A = `Pr[SUF_CMA(A).main() @ &m : res]`.                          *)

module type SUFCMA_Oracle = {
  proc mac(m : msg) : tag
}.

module type SUFCMA_Adv (O : SUFCMA_Oracle) = {
  proc forge() : msg * tag { O.mac }
}.

module SUF_CMA (A : SUFCMA_Adv) = {
  var k  : mkey
  var qs : (msg * tag) fset          (* queried (message,tag) pairs *)

  module O : SUFCMA_Oracle = {
    proc mac(m : msg) : tag = {
      var t;
      t  <- mac k m;
      qs <- qs `|` fset1 (m, t);
      return t;
    }
  }

  proc main() : bool = {
    var m, t;
    k  <$ dmkey;
    qs <- fset0;
    (m, t) <@ A(O).forge();
    return verify k m t /\ ! mem qs (m, t);   (* fresh PAIR that verifies *)
  }
}.

(* ---- Anchors -------------------------------------------------------------- *)

(* An honest tag always verifies (correctness). *)
lemma verify_mac k m : verify k m (mac k m).
proof. by rewrite /verify. qed.

(* Determinism, made explicit: verification pins the tag to the unique mac value.
   This is exactly what a key-holding simulator exploits to reproduce tau. *)
lemma verify_unique k m t : verify k m t <=> t = mac k m.
proof. by rewrite /verify eq_sym. qed.
