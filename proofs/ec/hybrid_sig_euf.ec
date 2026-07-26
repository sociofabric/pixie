(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Hybrid verify-both signature: EUF-CMA reduces to the SURVIVING (ML-DSA) half. *)
(*                                                                              *)
(* Closes the audit gap flagged against the hybrid Ed25519+ML-DSA construction:  *)
(* it was previously modeled as an ABSTRACT single `verify` (kt_signature_authz  *)
(* .ec), so the PQ-specific claim — "the ML-DSA half survives even if Ed25519 is *)
(* Shor-broken" — was instantiated, not proven. Here the combiner is CONCRETE    *)
(* (`verifyC = verify1 /\ verify2`) and we prove its EUF-CMA advantage is bounded *)
(* by scheme-2's (ML-DSA-65) EUF-CMA advantage ALONE. Scheme 1 (Ed25519) is left  *)
(* an arbitrary, possibly-broken signature: `verify1` may be trivially satisfiable *)
(* and the bound still holds. Composed with kt_signature_authz's                 *)
(* `kt_write_reduces_to_eufcma`, every hybrid-gated authorization (SenderCert,    *)
(* PhoneOwnershipCert, KT STH / publish-identity, device cross-sig) survives a    *)
(* CRQC exactly as long as ML-DSA-65 does.                                        *)
(*                                                                              *)
(* Black-box, straight-line, standard-model reduction ⇒ QPT-liftable.            *)
(* Machine-checked under EasyCrypt.                                              *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FSet.

(* Two component signature schemes over a shared message/preimage type `entry`.
   Scheme 1 = Ed25519 (classical, MAY be broken by Shor — we assume nothing about
   verify1). Scheme 2 = ML-DSA-65 (the post-quantum half that must survive). *)
type sk1, pk1, sk2, pk2, entry.
type sig1, sig2.

op [lossless] dkp1 : (sk1 * pk1) distr.
op [lossless] dkp2 : (sk2 * pk2) distr.
op sign1   : sk1 -> entry -> sig1.
op verify1 : pk1 -> entry -> sig1 -> bool.
op sign2   : sk2 -> entry -> sig2.
op verify2 : pk2 -> entry -> sig2 -> bool.
axiom sig2_correct sk pk e : (sk, pk) \in dkp2 => verify2 pk e (sign2 sk e).

(* The verify-both combiner: the signature is the pair, verify is the AND. *)
type sigC = sig1 * sig2.
op verifyC (pk : pk1 * pk2) (e : entry) (s : sigC) : bool =
  verify1 pk.`1 e s.`1 /\ verify2 pk.`2 e s.`2.

(* ---- EUF-CMA of scheme 2 (the ML-DSA half) ---- *)
module type SignO2 = { proc sign(e : entry) : sig2 }.
module type EUFAdv2 (O : SignO2) = { proc forge(pk : pk2) : entry * sig2 { O.sign } }.

module EUF2 (Adv : EUFAdv2) = {
  var sk : sk2
  var pkv : pk2
  var qe : entry fset

  module O : SignO2 = {
    proc sign(e : entry) : sig2 = { qe <- qe `|` fset1 e; return sign2 sk e; }
  }

  proc main() : bool = {
    var e, s;
    (sk, pkv) <$ dkp2;
    qe <- fset0;
    (e, s) <@ Adv(O).forge(pkv);
    return verify2 pkv e s /\ ! mem qe e;
  }
}.

(* ---- EUF-CMA of the verify-both combiner ---- *)
module type SignOC = { proc sign(e : entry) : sigC }.
module type EUFAdvC (O : SignOC) = { proc forge(pk : pk1 * pk2) : entry * sigC { O.sign } }.

module EUF_Comb (Adv : EUFAdvC) = {
  var sk1v : sk1
  var sk2v : sk2
  var pkv  : pk1 * pk2
  var qe   : entry fset

  module O : SignOC = {
    proc sign(e : entry) : sigC = {
      qe <- qe `|` fset1 e;
      return (sign1 sk1v e, sign2 sk2v e);
    }
  }

  proc main() : bool = {
    var e, s, pk1v, pk2v;
    (sk2v, pk2v) <$ dkp2;   (* same order as EUF2(RedB): scheme 2 sampled first *)
    (sk1v, pk1v) <$ dkp1;
    pkv <- (pk1v, pk2v);
    qe <- fset0;
    (e, s) <@ Adv(O).forge(pkv);
    return verifyC pkv e s /\ ! mem qe e;
  }
}.

(* ---- The reduction: B holds sk1 itself and forwards the s2 leg to scheme-2's
   sign oracle; a combiner forgery hands B a scheme-2 forgery on the same entry. *)
module RedB (Adv : EUFAdvC) (O2 : SignO2) = {
  var sk1v : sk1
  var pk1v : pk1

  module OC : SignOC = {
    proc sign(e : entry) : sigC = {
      var s2;
      s2 <@ O2.sign(e);
      return (sign1 sk1v e, s2);
    }
  }

  proc forge(pk2v : pk2) : entry * sig2 = {
    var e, s;
    (sk1v, pk1v) <$ dkp1;
    (e, s) <@ Adv(OC).forge((pk1v, pk2v));
    return (e, s.`2);
  }
}.

section HYBRID.

declare module Adv <: EUFAdvC {-EUF_Comb, -EUF2, -RedB}.

(* THE THEOREM. A verify-both combiner forgery `(e, (s1, s2))` contains, in its
   s2 leg, a scheme-2 forgery on the SAME fresh entry e (verifyC ⟹ verify2, and
   the queried-set is identical because B forwards exactly the combiner queries).
   So the combiner's EUF-CMA advantage is at most scheme-2's — the ML-DSA half.
   verify1 is never used, so Ed25519 being Shor-broken cannot help the forger. *)
lemma hybrid_euf_reduces_to_mldsa_half &m :
  Pr[EUF_Comb(Adv).main() @ &m : res] <= Pr[EUF2(RedB(Adv)).main() @ &m : res].
proof.
byequiv (_: ={glob Adv} ==> res{1} => res{2}) => //.
proc; inline *.
wp.
call (: EUF_Comb.qe{1} = EUF2.qe{2}
     /\ EUF_Comb.sk1v{1} = RedB.sk1v{2}
     /\ EUF_Comb.sk2v{1} = EUF2.sk{2}).
+ proc; inline *; auto.
swap{2} 2 1.
auto; smt().
qed.

end section HYBRID.
