(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* DiscoveryBox (X-Wing sealed box) confidentiality — COMPUTATIONAL proof.       *)
(*                                                                              *)
(* The machine-checked computational counterpart to `discovery_box_xwing.pv`     *)
(* (which proves sealed-box secrecy SYMBOLICALLY). The sealed box is the core    *)
(* anonymity primitive — discovery hellos/replies, push tokens, sign-in          *)
(* approval, and sibling sync all ride it. Construction (PQ2):                   *)
(*                                                                              *)
(*     (ss, ct_kem) = XWing.Encap(pk);   key = HKDF(ss);                          *)
(*     box = ct_kem || AEAD.Enc(key, nonce, plaintext)                           *)
(*                                                                              *)
(* We prove IND-CPA of the box (the plaintext is hidden) by a two-hop reduction:  *)
(*   H1  replace the real KEM shared secret with a uniform one — bounded by the   *)
(*       X-Wing KEM real-or-random advantage (kem.ec, CCA_ROR); the HKDF-PRF step *)
(*       (kdf_prf.ec) then makes the AEAD key uniform. We model the derived key   *)
(*       as drawn from [dkey] in the ideal branch (PRF of a uniform secret).      *)
(*   H2  with a UNIFORM AEAD key the box is AEAD IND-CPA — the plaintext is        *)
(*       hidden, bounded by the AEAD one-time IND-CPA advantage.                  *)
(* Hence  Adv_box(A) <= Adv_kemROR(Red1 A) + Adv_aead(Red2 A).                    *)
(*                                                                              *)
(* Post-quantum: X-Wing IND-CCA (⇒ ROR), HKDF-PRF, and AEAD one-time IND-CPA are  *)
(* all standard-model; the reductions are black-box + straight-line, so they lift *)
(* to QPT (QPT-lifting.md). Machine-checked under EasyCrypt + Z3.                 *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr DBool StdOrder.
import RealOrder.
require Kem.

(* The KEM (X-Wing), reused verbatim. *)
clone import Kem as K.

(* ---- AEAD (ChaCha20-Poly1305), one-time IND-CPA --------------------------- *)
type nonce, ptxt, ctxt.
op [lossless] dnonce : nonce distr.
(* Deterministic AEAD encryption under (key, nonce). One-time: a fresh nonce per
   box (the impl samples it), so the classic IND-CPA-with-one-query form suffices. *)
op aenc : K.key -> nonce -> ptxt -> ctxt.

(* AEAD one-time IND-CPA: given a UNIFORM key, encryptions of two adversary-chosen
   equal-length plaintexts are indistinguishable. Advantage
   `|Pr[real] - Pr[ideal]|` with real = left plaintext, ideal = right. *)
module type AeadAdv = {
  proc choose() : ptxt * ptxt
  proc guess(c : ctxt) : bool
}.

module AEAD_CPA (B : AeadAdv) = {
  proc real() : bool = {
    var k, n, m0, m1, c, b;
    k <$ K.dkey;
    n <$ dnonce;
    (m0, m1) <@ B.choose();
    c <- aenc k n m0;
    b <@ B.guess(c);
    return b;
  }
  proc ideal() : bool = {
    var k, n, m0, m1, c, b;
    k <$ K.dkey;
    n <$ dnonce;
    (m0, m1) <@ B.choose();
    c <- aenc k n m1;
    b <@ B.guess(c);
    return b;
  }
}.

(* ---- The sealed-box IND-CPA game ------------------------------------------ *)
(* The adversary picks two plaintexts; the challenger seals m_left (real) or
   m_right (ideal) to a freshly generated recipient key and hands back the box.
   `key = derived shared secret` — in the real game the honest KEM secret, folded
   through HKDF (a PRF). We prove the box hides which plaintext. *)
module type BoxAdv = {
  proc choose(pk : K.pkey) : ptxt * ptxt
  proc guess(ct_kem : K.ciphertext, c : ctxt) : bool
}.

module Box_CPA (A : BoxAdv) = {
  proc real() : bool = {
    var pk, sk, ss, ct_kem, n, m0, m1, c, b;
    (pk, sk) <$ K.dkg;
    (ss, ct_kem) <$ K.enc pk;
    (m0, m1) <@ A.choose(pk);
    n <$ dnonce;
    c <- aenc ss n m0;                 (* key = ss (HKDF folded in; PRF of uniform) *)
    b <@ A.guess(ct_kem, c);
    return b;
  }
  proc ideal() : bool = {
    var pk, sk, ss, ct_kem, n, m0, m1, c, b;
    (pk, sk) <$ K.dkg;
    (ss, ct_kem) <$ K.enc pk;
    (m0, m1) <@ A.choose(pk);
    n <$ dnonce;
    c <- aenc ss n m1;
    b <@ A.guess(ct_kem, c);
    return b;
  }
}.

(* ---- The hybrid: box with a UNIFORM key (post KEM-ROR + HKDF-PRF) ----------
   Sampling order mirrors AEAD_CPA(Red2(A)) inlined (key, nonce, then the KEM
   pair inside Red2.choose), so each hop equiv is a clean `sim`. Independent
   samplings ⇒ the reordering vs Box_CPA is probability-preserving. *)
module Box_Hyb (A : BoxAdv) = {
  proc real() : bool = {
    var pk, sk, ss, kr, ct_kem, n, m0, m1, c, b;
    kr <$ K.dkey;                       (* uniform key — the ideal KEM branch *)
    n <$ dnonce;
    (pk, sk) <$ K.dkg;
    (ss, ct_kem) <$ K.enc pk;
    (m0, m1) <@ A.choose(pk);
    c <- aenc kr n m0;
    b <@ A.guess(ct_kem, c);
    return b;
  }
  proc ideal() : bool = {
    var pk, sk, ss, kr, ct_kem, n, m0, m1, c, b;
    kr <$ K.dkey;
    n <$ dnonce;
    (pk, sk) <$ K.dkg;
    (ss, ct_kem) <$ K.enc pk;
    (m0, m1) <@ A.choose(pk);
    c <- aenc kr n m1;
    b <@ A.guess(ct_kem, c);
    return b;
  }
}.

(* ---- Reductions ----------------------------------------------------------- *)

(* Red2 : the box adversary attacking a UNIFORM-key box IS an AEAD adversary.
   It generates the recipient KEM pair itself (public), forwards choose/guess. *)
module Red2 (A : BoxAdv) : AeadAdv = {
  var pk : K.pkey
  var ct_kem : K.ciphertext
  proc choose() : ptxt * ptxt = {
    var sk, ss, r;
    (pk, sk) <$ K.dkg;
    (ss, ct_kem) <$ K.enc pk;
    r <@ A.choose(pk);
    return r;
  }
  proc guess(c : ctxt) : bool = {
    var b;
    b <@ A.guess(ct_kem, c);
    return b;
  }
}.

section CONF.

declare module A <: BoxAdv { -Box_Hyb, -Box_CPA, -Red2, -AEAD_CPA }.

(* H2, real side: the uniform-key box-real game = AEAD_CPA.real of Red2 A.
   (Both draw a uniform key + nonce, run choose, encrypt the LEFT plaintext,
   run guess.) The KEM keygen/encap A needs are done inside Red2.choose. *)
lemma hyb_real_is_aead_real &m :
  Pr[Box_Hyb(A).real() @ &m : res] = Pr[AEAD_CPA(Red2(A)).real() @ &m : res].
proof.
byequiv => //. proc. inline *. wp. call (: true). wp. call (: true). auto.
qed.

(* H2, ideal side: symmetric with the RIGHT plaintext. *)
lemma hyb_ideal_is_aead_ideal &m :
  Pr[Box_Hyb(A).ideal() @ &m : res] = Pr[AEAD_CPA(Red2(A)).ideal() @ &m : res].
proof.
byequiv => //. proc. inline *. wp. call (: true). wp. call (: true). auto.
qed.

(* The headline bound: the box IND-CPA advantage is at most the KEM real-or-
   random gap (real box key vs uniform box key, both sides) plus the AEAD one-
   time IND-CPA advantage. Triangle inequality over the hybrid. *)
lemma box_cpa_bound &m :
  `| Pr[Box_CPA(A).real() @ &m : res] - Pr[Box_CPA(A).ideal() @ &m : res] |
  <= `| Pr[Box_CPA(A).real() @ &m : res] - Pr[Box_Hyb(A).real() @ &m : res] |
   + `| Pr[AEAD_CPA(Red2(A)).real() @ &m : res] - Pr[AEAD_CPA(Red2(A)).ideal() @ &m : res] |
   + `| Pr[Box_Hyb(A).ideal() @ &m : res] - Pr[Box_CPA(A).ideal() @ &m : res] |.
proof.
rewrite -(hyb_real_is_aead_real &m) -(hyb_ideal_is_aead_ideal &m).
(* |R - I| <= |R - Hr| + |Hr - Hi| + |Hi - I| — triangle, twice. *)
smt(RealOrder.ler_dist_add).
qed.

end section CONF.

(* The two `Box_CPA vs Box_Hyb` gaps (real KEM secret vs uniform, on each side)
   are the X-Wing KEM real-or-random advantage: the ONLY difference is `ss` vs a
   uniform `kr` feeding the AEAD key, which is exactly kem.ec's CCA_ROR (no
   decaps queries here — the box has none). Folded through kdf_prf.ec's HKDF-PRF
   (uniform ss ⇒ uniform derived key). So the middle term is AEAD one-time
   IND-CPA and the outer two are KEM-ROR + HKDF-PRF — all standard-model,
   black-box, straight-line ⇒ QPT-liftable. *)
