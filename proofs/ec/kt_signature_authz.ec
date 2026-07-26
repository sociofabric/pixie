(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* KT signature-authorization soundness — COMPUTATIONAL proof (generalized).     *)
(*                                                                              *)
(* One machine-checked theorem covering the three KT write-authorization         *)
(* properties currently modeled only symbolically:                              *)
(*                                                                              *)
(*   - `kt_identity.pv`     — namespace-I publish authorization: an identity      *)
(*      entry is accepted only if HYBRID-signed under the account's OWN account   *)
(*      key (verify-both). Instantiate: `spk` = account signing key,             *)
(*      `entry`-preimage = `"pixie:kt-publish-identity:v1" ‖ handle ‖ keys ‖  *)
(*      roster_digest ‖ version`.                                                 *)
(*   - `kt_ledger.pv`       — cross-device publish-ledger self-authorship: a log  *)
(*      version is recognized as self-authored only via a ledger entry signed by  *)
(*      an ENROLLED device key. Instantiate: `spk` = device envelope key,         *)
(*      preimage = `"…kt-publish-ledger:v1" ‖ handle ‖ version ‖ prevHash ‖ keys  *)
(*      ‖ roster_digest ‖ authorDevicePubkey`.                                    *)
(*   - `kt_device_authz.pv` — device-authorization chain: a roster device is      *)
(*      accepted only under a `DeviceCrossSig` by the account root. Instantiate:  *)
(*      `spk` = account key, preimage = the device cross-sig preimage.            *)
(*                                                                              *)
(* All three share ONE shape: an entry is accepted iff its signature verifies     *)
(* under the AUTHORIZED key; SOUNDNESS = an accepted entry the honest owner never  *)
(* signed is a signature FORGERY. The reduction to EUF-CMA is identical; only the *)
(* (key, preimage) instantiation differs, so this abstract theorem discharges all *)
(* three (the hybrid Ed25519+ML-DSA verify-both is the `verify` here; either      *)
(* half gating is the same structure). Black-box + straight-line + standard-model *)
(* ⇒ QPT-liftable. Machine-checked under EasyCrypt + Z3.                          *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FSet.

(* The authorizing signature (account key or device key; hybrid modeled as the
   abstract verify-both). `entry` = the opaque preimage being authorized. *)
type sk, pk, entry, sig.
op [lossless] dkp : (sk * pk) distr.
op sign   : sk -> entry -> sig.
op verify : pk -> entry -> sig -> bool.
axiom sig_correct sk pk e : (sk, pk) \in dkp => verify pk e (sign sk e).

(* EUF-CMA of the authorizing signer. *)
module type SignO = { proc sign(e : entry) : sig }.
module type EUFAdv (O : SignO) = { proc forge(pk : pk) : entry * sig { O.sign } }.

module EUF_CMA (Adv : EUFAdv) = {
  var sk : sk
  var pkv : pk
  var qe : entry fset

  module O : SignO = {
    proc sign(e : entry) : sig = { qe <- qe `|` fset1 e; return sign sk e; }
  }

  proc main() : bool = {
    var e, s;
    (sk, pkv) <$ dkp;
    qe <- fset0;
    (e, s) <@ Adv(O).forge(pkv);
    return verify pkv e s /\ ! mem qe e;    (* accepted an entry never authorized *)
  }
}.

(* The KT write-authorization attack: the adversary (any directory / network)
   tries to get an entry ACCEPTED (its signature verifies under the pinned/
   enrolled authorizing key) that the honest owner never signed — an unauthorized
   identity publish / forged ledger link / spoofed device cross-sig. *)
module type KTWriteAdv (O : SignO) = {
  proc attack(pk : pk) : entry * sig { O.sign }
}.

module KT_Write (Adv : KTWriteAdv) = {
  var sk : sk
  var pkv : pk
  var qe : entry fset

  module O : SignO = {
    proc sign(e : entry) : sig = { qe <- qe `|` fset1 e; return sign sk e; }
  }

  proc main() : bool = {
    var e, s;
    (sk, pkv) <$ dkp;
    qe <- fset0;
    (e, s) <@ Adv(O).attack(pkv);
    (* the client/directory ACCEPTS iff the signature verifies under the
       authorized key; the adversary wins on an accepted UN-AUTHORIZED entry *)
    return verify pkv e s /\ ! mem qe e;
  }
}.

(* The reduction: forward the sign oracle; an accepted un-authorized entry IS a
   fresh signature forgery. *)
module RedEUF (Adv : KTWriteAdv) (O : SignO) = {
  proc forge(pk : pk) : entry * sig = {
    var r;
    r <@ Adv(O).attack(pk);
    return r;
  }
}.

section KT_AUTHZ.

declare module Adv <: KTWriteAdv {-KT_Write, -EUF_CMA}.

(* THE THEOREM (covers kt_identity / kt_ledger / kt_device_authz): the KT
   write-authorization advantage — accepting an entry the honest owner never
   signed — equals the authorizing signature's EUF-CMA advantage of the
   reduction. Both games sample the key, run the adversary against the same sign
   oracle, and accept on the same verify-and-fresh condition. *)
lemma kt_write_reduces_to_eufcma &m :
  Pr[KT_Write(Adv).main() @ &m : res] = Pr[EUF_CMA(RedEUF(Adv)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
wp; call (: ={qe}(KT_Write, EUF_CMA) /\ KT_Write.sk{1} = EUF_CMA.sk{2}).
+ proc; auto.
auto.
qed.

end section KT_AUTHZ.
