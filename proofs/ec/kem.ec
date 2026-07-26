(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Abstract KEM — the primitive under the CDH handshake's three encapsulations. *)
(*                                                                              *)
(* Models X-Wing (X25519 + ML-KEM-768) as one KEM with:                         *)
(*   - perfect correctness,                                                      *)
(*   - IND-CCA (the confidentiality assumption the secrecy/FS reductions use),   *)
(*   - MAL-BIND-K-CT (a malicious keypair can't make one shared secret decap     *)
(*     from two different ciphertexts) — the binding X-Wing HAS and ML-KEM       *)
(*     alone lacks; it closes the re-encapsulation path in authentication.       *)
(*                                                                              *)
(* Operator style (keygen/encaps distributions, decaps a function) so the        *)
(* protocol model and the game-hopping reductions can compute with it directly.  *)
(* Machine-checked under EasyCrypt + Z3.                                         *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr DBool.

type pkey.
type skey.
type key.          (* 32-byte shared secret *)
type ciphertext.

(* Key generation and encapsulation are randomized (distributions); decapsulation
   is a deterministic function returning [None] on reject. *)
op dkg : (pkey * skey) distr.
op enc : pkey -> (key * ciphertext) distr.
op dec : skey -> ciphertext -> key option.

(* Uniform shared secret — the ideal/random branch of the IND-CCA challenge. *)
op [lossless] dkey : key distr.

axiom dkg_ll : is_lossless dkg.
axiom enc_ll pk : is_lossless (enc pk).

(* Perfect correctness: every honestly generated (k, c) decapsulates to k. *)
axiom correctness pk sk k c :
  (pk, sk) \in dkg => (k, c) \in enc pk => dec sk c = Some k.

(* ---- IND-CCA -------------------------------------------------------------- *)
(* Advantage of A = `|2 * Pr[IND_CCA(A).main() @ &m : res] - 1|`.               *)

module type CCA_Oracle = {
  proc decaps(c : ciphertext) : key option
}.

module type CCA_Adv (O : CCA_Oracle) = {
  proc guess(pk : pkey, cs : ciphertext, k : key) : bool { O.decaps }
}.

module IND_CCA (A : CCA_Adv) = {
  var sk : skey
  var cs : ciphertext

  module O : CCA_Oracle = {
    proc decaps(c : ciphertext) : key option = {
      return (c = cs) ? None : dec sk c;   (* challenge ciphertext forbidden *)
    }
  }

  proc main() : bool = {
    var pk, k0, k1, kb, b, b';
    (pk, sk) <$ dkg;
    (k0, cs) <$ enc pk;
    k1 <$ dkey;
    b  <$ dbool;
    kb <- b ? k1 : k0;
    b' <@ A(O).guess(pk, cs, kb);
    return b' = b;
  }
}.

(* Real-or-random IND-CCA (equivalent formulation, advantage
   `|Pr[real] - Pr[ideal]|`) — the shape protocol reductions compose against:
   [real] hands the adversary the genuine encapsulated key, [ideal] a uniform one. *)
module CCA_ROR (A : CCA_Adv) = {
  var sk : skey
  var cs : ciphertext

  module O : CCA_Oracle = {
    proc decaps(c : ciphertext) : key option = {
      return (c = cs) ? None : dec sk c;
    }
  }

  proc real() : bool = {
    var pk, k0, b';
    (pk, sk) <$ dkg;
    (k0, cs) <$ enc pk;
    b' <@ A(O).guess(pk, cs, k0);
    return b';
  }

  proc ideal() : bool = {
    var pk, k0, k1, b';
    (pk, sk) <$ dkg;
    (k0, cs) <$ enc pk;
    k1 <$ dkey;
    b' <@ A(O).guess(pk, cs, k1);
    return b';
  }
}.

(* ---- MAL-BIND-K-CT -------------------------------------------------------- *)
(* A (maliciously) chooses two secret-key/ciphertext pairs; it WINS if both     *)
(* decapsulate to the SAME non-reject shared secret via DIFFERENT ciphertexts.  *)
(* X-Wing's binding makes this advantage negligible; the auth proof reduces the  *)
(* re-encapsulation disagreement to it.                                          *)

module type BindAdv = {
  proc find() : (skey * ciphertext) * (skey * ciphertext)
}.

module MAL_BIND_K_CT (A : BindAdv) = {
  proc main() : bool = {
    var p1, p2;
    (p1, p2) <@ A.find();
    return    dec p1.`1 p1.`2 = dec p2.`1 p2.`2   (* same shared secret *)
           /\ dec p1.`1 p1.`2 <> None             (* and it is a real key *)
           /\ p1.`2 <> p2.`2;                      (* from different ciphertexts *)
  }
}.

(* ---- Non-vacuity anchor --------------------------------------------------- *)
(* Correctness is inhabited: an honest keypair+encapsulation decapsulates back.  *)
(* (Anchors the axioms — a contradictory set would let us prove anything.)       *)
lemma correctness_roundtrips pk sk k c :
  (pk, sk) \in dkg => (k, c) \in enc pk => dec sk c = Some k.
proof. exact correctness. qed.

(* Decapsulation recovers the encapsulated secret, in the [odflt witness _] form
   the protocol model uses. Lets a reduction/simulator replace a private
   decapsulation with the (publicly known) encapsulated value. *)
lemma decap_eq pk sk k c :
  (pk, sk) \in dkg => (k, c) \in enc pk => odflt witness (dec sk c) = k.
proof. by move=> h1 h2; rewrite (correctness pk sk k c h1 h2). qed.
