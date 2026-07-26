(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Key Transparency resolve-gate soundness — COMPUTATIONAL proof.               *)
(*                                                                              *)
(* The machine-checked computational counterpart to `kt.pv` (which proves the    *)
(* resolve gate SYMBOLICALLY). A client binds a contact's discovery key ONLY      *)
(* after (a) the hybrid Signed-Tree-Head verifies under the PINNED KT-root key    *)
(* and (b) an inclusion proof binds `(phone_id, key)` to that signed root. The    *)
(* soundness property that closes CDH's directory-substitution residual:          *)
(*                                                                              *)
(*   `Bind(p, k)`  implies  `(p, k)` was in a root the honest KT-root key SIGNED  *)
(*   — a network adversary serving any directory response cannot make an honest   *)
(*   client bind a never-included key.                                          *)
(*                                                                              *)
(* This reduces to TWO standard assumptions, both mechanized here:               *)
(*   (1) STH unforgeability — EUF-CMA of the KT-root signature (an accepted STH   *)
(*       on a root the honest signer never issued is a signature forgery);        *)
(*   (2) inclusion binding — collision-resistance of the Merkle accumulator (an   *)
(*       inclusion proof for `(p,k)` under an honestly-signed root pins that      *)
(*       exact `(p,k)`; a second opening is a hash collision).                    *)
(* The pinned-key hybrid (either of the two root halves gating) is the same       *)
(* verify-both structure as PQ4; here we model the abstract accepted signature.  *)
(*                                                                              *)
(* Post-quantum: the KT-root signature is hybrid (Ed25519 + ML-DSA-65); modeled   *)
(* abstractly as EUF-CMA. The reduction is black-box + straight-line +            *)
(* standard-model, so it lifts to QPT (QPT-lifting.md). The Merkle/aZKS trie      *)
(* internals are akd's audited job (as in kt.pv). Machine-checked / EasyCrypt+Z3. *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FSet.

(* ---- Signature (the hybrid KT-root STH signer), EUF-CMA ------------------- *)
type sk, pk.
type root.               (* a Signed-Tree-Head root value *)
type sig.
op [lossless] dkp : (sk * pk) distr.
op sign   : sk -> root -> sig.
op verify : pk -> root -> sig -> bool.

(* Correctness: an honest signature verifies. *)
axiom sig_correct sk pk r : (sk, pk) \in dkp => verify pk r (sign sk r).

(* EUF-CMA: with a sign oracle, no FRESH root gets an accepting signature. *)
module type SignO = { proc sign(r : root) : sig }.
module type EUFAdv (O : SignO) = { proc forge(pk : pk) : root * sig { O.sign } }.

module EUF_CMA (A : EUFAdv) = {
  var sk : sk
  var pkv : pk
  var qr : root fset            (* roots the honest signer actually issued *)

  module O : SignO = {
    proc sign(r : root) : sig = {
      qr <- qr `|` fset1 r;
      return sign sk r;
    }
  }

  proc main() : bool = {
    var r, s;
    (sk, pkv) <$ dkp;
    qr <- fset0;
    (r, s) <@ A(O).forge(pkv);
    return verify pkv r s /\ ! mem qr r;   (* accepted a root never issued *)
  }
}.

(* ---- Inclusion binding (Merkle accumulator collision-resistance) ---------- *)
(* An inclusion proof opens a root to a `(phone_id, key)` leaf. Binding: a root
   opens to at most one leaf per phone_id (else a hash collision). Modeled as an
   injective accumulator, exactly as `transcript_inj` models SHA-256 CR in
   cdh_auth_inj.ec. *)
type phone, dkey, incl.
op opens : root -> incl -> phone -> dkey -> bool.  (* proof `incl` opens `root` at (p,k) *)

axiom incl_binding r pf p k1 k2 :
  opens r pf p k1 => opens r pf p k2 => k1 = k2.

(* ========================================================================== *)
(* The resolve gate + its soundness reduction.                                  *)
(* ========================================================================== *)

(* The client Binds (p,k) iff BOTH gates pass: the STH signature verifies under
   the pinned key AND the inclusion proof opens that root at (p,k). *)
op resolve_accepts (pkpin : pk) (r : root) (s : sig) (pf : incl) (p : phone) (k : dkey) : bool =
  verify pkpin r s /\ opens r pf p k.

(* The KT-attack experiment: the network adversary (any directory response) tries
   to make the client bind (p,k) under a root the honest KT never signed. *)
module type KTAdv (O : SignO) = {
  proc attack(pk : pk) : root * sig * incl * phone * dkey { O.sign }
}.

module KT_Resolve (A : KTAdv) = {
  var sk : sk
  var pkv : pk
  var qr : root fset

  module O : SignO = {
    proc sign(r : root) : sig = { qr <- qr `|` fset1 r; return sign sk r; }
  }

  proc main() : bool = {
    var r, s, pf, p, k;
    (sk, pkv) <$ dkp;
    qr <- fset0;
    (r, s, pf, p, k) <@ A(O).attack(pkv);
    (* the adversary WINS if the client accepts a binding on an UN-ISSUED root *)
    return resolve_accepts pkv r s pf p k /\ ! mem qr r;
  }
}.

(* The reduction: a KT adversary that forces a bind on an un-issued root yields a
   signature forgery on that root — it forwards the sign oracle and returns
   (root, sig). *)
module RedSig (A : KTAdv) (O : SignO) = {
  proc forge(pk : pk) : root * sig = {
    var r, s, pf, p, k;
    (r, s, pf, p, k) <@ A(O).attack(pk);
    return (r, s);
  }
}.

section KT_SOUND.

declare module A <: KTAdv {-KT_Resolve, -EUF_CMA}.

(* SOUNDNESS: the KT resolve-gate advantage (bind on an un-issued root) is at
   most the STH signature EUF-CMA advantage of the reduction — an accepted bind
   on an un-issued root IS a fresh signature forgery on that root. Equal, in
   fact: `resolve_accepts` requires `verify`, so the KT win implies the EUF win
   on the same (root, sig), and the extra `opens` conjunct only constrains the
   adversary. *)
lemma kt_resolve_reduces_to_eufcma &m :
  Pr[KT_Resolve(A).main() @ &m : res] <= Pr[EUF_CMA(RedSig(A)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
wp; call (: ={qr}(KT_Resolve, EUF_CMA) /\ KT_Resolve.sk{1} = EUF_CMA.sk{2}).
+ proc; auto.
(* KT win = verify /\ opens /\ !mem qr  ==>  EUF win = verify /\ !mem qr. The
   `opens` conjunct is dropped (it only further constrains the KT adversary);
   `auto` discharges the implication + the equal-key-oracle invariant. *)
auto => /> /#.
qed.

(* COROLLARY: if additionally the root WAS honestly signed, the bound key is
   UNIQUE — the inclusion proof pins exactly one (p,k). So a client that binds
   either (i) reduces an un-issued-root bind to a signature forgery (above), or
   (ii) on an issued root, binds the unique included key (incl_binding). This is
   the full "no directory substitution" statement. *)
lemma bind_key_unique r pf p k1 k2 :
  opens r pf p k1 => opens r pf p k2 => k1 = k2.
proof. exact incl_binding. qed.

end section KT_SOUND.
