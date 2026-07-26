(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the IND-CCA hop for forward secrecy (frontier).                         *)
(*                                                                              *)
(* cdh_fs.ec MODELS the surviving secret as a fresh uniform value. This file      *)
(* DISCHARGES that: it proves the honest protocol secret (the ephemeral KEM       *)
(* shared secret ss_E, encapsulated to ek_A) is indistinguishable from uniform,   *)
(* reduced to the KEM's IND-CCA security. Composing the two, forward secrecy       *)
(* reduces to X-Wing IND-CCA + KDF-PRF, WITHOUT assuming uniformity.              *)
(*                                                                              *)
(* The reduction embeds the IND-CCA challenge pk / ct / key as the ephemeral       *)
(* ek_A_pub / ct_E / ss_E. It makes NO decapsulation queries — in a matching        *)
(* session the ephemeral receives exactly the one honest ciphertext — so IND-CPA   *)
(* would already suffice; we use the (stronger) IND-CCA game we have.             *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.

(* A session-key distinguisher in the IND-CCA-hop shape: it chooses the
   COMPROMISED secrets (ss_H, ss_R) and the non-ephemeral transcript parts, then —
   given the ephemeral public key, ct_E, and the session key — tries to tell a
   real session key from one built on a uniform ss_E. *)
module type SKAdv = {
  proc setup() : key * key * pkey * pkey * ciphertext * ciphertext * cid
  proc distinguish(ekpub : pkey, ctE : ciphertext, k : ckey) : bool
}.

(* The two experiments differ only in whether ss_E is the honest encapsulated
   secret (real) or a fresh uniform key (ideal). *)
module SKExp (A : SKAdv) = {
  proc real() : bool = {
    var ekp, eks, ssE, ctE, ssH, ssR, dka, dkb, ctH, ctR, cidv, h, k, b;
    (ekp, eks) <$ dkg;                    (* caller ephemeral keypair *)
    (ssE, ctE) <$ enc ekp;                (* callee encapsulates ss_E to it *)
    (ssH, ssR, dka, dkb, ctH, ctR, cidv) <@ A.setup();
    h <- transcript dka dkb ekp ctH ctR ctE cidv;
    k <- k_sess ssH ssR ssE h;
    b <@ A.distinguish(ekp, ctE, k);
    return b;
  }
  proc ideal() : bool = {
    var ekp, eks, ssE, ctE, ssE', ssH, ssR, dka, dkb, ctH, ctR, cidv, h, k, b;
    (ekp, eks) <$ dkg;
    (ssE, ctE) <$ enc ekp;
    ssE' <$ dkey;                         (* ss_E replaced by uniform *)
    (ssH, ssR, dka, dkb, ctH, ctR, cidv) <@ A.setup();
    h <- transcript dka dkb ekp ctH ctR ctE cidv;
    k <- k_sess ssH ssR ssE' h;
    b <@ A.distinguish(ekp, ctE, k);
    return b;
  }
}.

(* Reduction: a session-key distinguisher becomes an IND-CCA adversary. It plants
   the KEM challenge at the ephemeral and never queries the decapsulation oracle. *)
module RedCCA (A : SKAdv) (O : CCA_Oracle) = {
  proc guess(pk : pkey, cs : ciphertext, kc : key) : bool = {
    var ssH, ssR, dka, dkb, ctH, ctR, cidv, h, k, b;
    (ssH, ssR, dka, dkb, ctH, ctR, cidv) <@ A.setup();
    h <- transcript dka dkb pk ctH ctR cs cidv;   (* ephemeral pubkey = pk, ct_E = cs *)
    k <- k_sess ssH ssR kc h;                      (* session key using ss_E = challenge kc *)
    b <@ A.distinguish(pk, cs, k);
    return b;
  }
}.

(* Real challenge key reproduces the real session key. *)
equiv cca_real (A <: SKAdv{-CCA_ROR}) :
  CCA_ROR(RedCCA(A)).real ~ SKExp(A).real : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto.
qed.

(* Random challenge key reproduces the uniform-ss_E session key. *)
equiv cca_ideal (A <: SKAdv{-CCA_ROR}) :
  CCA_ROR(RedCCA(A)).ideal ~ SKExp(A).ideal : ={glob A} ==> ={res}.
proof.
proc; inline *; wp.
call (_: true); wp; call (_: true); auto.
qed.

(* IND-CCA HOP: the advantage of distinguishing a real session key from one built
   on a uniform ss_E EQUALS the IND-CCA advantage of the reduction. Discharges the
   uniformity assumption cdh_fs.ec makes — forward secrecy reduces to X-Wing
   IND-CCA (this file) + KDF-PRF (cdh_fs.ec). *)
lemma sk_indcca &m (A <: SKAdv{-CCA_ROR}) :
  `| Pr[SKExp(A).real() @ &m : res] - Pr[SKExp(A).ideal() @ &m : res] |
  = `| Pr[CCA_ROR(RedCCA(A)).real()  @ &m : res]
     - Pr[CCA_ROR(RedCCA(A)).ideal() @ &m : res] |.
proof.
have h1 : Pr[CCA_ROR(RedCCA(A)).real()  @ &m : res] = Pr[SKExp(A).real()  @ &m : res]
  by byequiv (cca_real A).
have h2 : Pr[CCA_ROR(RedCCA(A)).ideal() @ &m : res] = Pr[SKExp(A).ideal() @ &m : res]
  by byequiv (cca_ideal A).
by rewrite h1 h2.
qed.
