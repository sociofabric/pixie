(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the combined forward-secrecy theorem (frontier).                        *)
(*                                                                              *)
(* Composes the two hops into one self-contained statement:                      *)
(*   hop 1 (cdh_fs_cca): honest ss_E ~ uniform ss_E          <= IND-CCA          *)
(*   hop 2 (here):       uniform ss_E -> session key         =  KDF-PRF          *)
(* By the triangle inequality the session-key distinguishing advantage is        *)
(* bounded by IND-CCA + KDF-PRF, with NO uniformity assumption. This is forward   *)
(* secrecy for the ephemeral (ss_E) slot: the session key of a session that       *)
(* completed before corruption stays indistinguishable from random even after     *)
(* BOTH long-term keys leak, because the ephemeral secret is erased.             *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr StdOrder.
require import Kem Cdh_proto Cdh_fs_cca.
import RealOrder.

(* Uniform session key (the random branch). *)
op [lossless] dsk : ckey distr.

(* Uniform-session-key experiment (same SKAdv interface as SKExp). *)
module ExpRand (A : SKAdv) = {
  proc main() : bool = {
    var ekp, eks, ssE, ctE, ssH, ssR, dka, dkb, ctH, ctR, cidv, h, k, b;
    (ekp, eks) <$ dkg;
    (ssE, ctE) <$ enc ekp;
    (ssH, ssR, dka, dkb, ctH, ctR, cidv) <@ A.setup();
    h <- transcript dka dkb ekp ctH ctR ctE cidv;
    k <$ dsk;
    b <@ A.distinguish(ekp, ctE, k);
    return b;
  }
}.

(* ---- The PRF hop (uniform ss_E -> random session key) --------------------- *)
(* Single-query PRF keyed on the (uniform) ss_E, output at purpose PSess. Real
   answers with the honest session key; ideal with a uniform key. *)
module type PO = {
  proc f(ekp : pkey, ctE : ciphertext, ssH ssR : key, h : htrans) : ckey
}.

module type PDist (O : PO) = {
  proc run() : bool { O.f }
}.

module PReal : PO = {
  var kk : key                                 (* the uniform ss_E *)
  proc init() : unit = { kk <$ dkey; }
  proc f(ekp : pkey, ctE : ciphertext, ssH ssR : key, h : htrans) : ckey = {
    return k_sess ssH ssR kk h;
  }
}.

module PIdeal : PO = {
  proc f(ekp : pkey, ctE : ciphertext, ssH ssR : key, h : htrans) : ckey = {
    var r; r <$ dsk; return r;
  }
}.

module PIND (D : PDist) = {
  proc real()  : bool = { var b; PReal.init(); b <@ D(PReal).run();  return b; }
  proc ideal() : bool = { var b;               b <@ D(PIdeal).run(); return b; }
}.

(* Reduction: a session-key distinguisher becomes a PRF distinguisher making a
   single query. It samples the ephemeral itself (for the transcript) and queries
   the oracle for the session key. *)
module Red2 (A : SKAdv) (O : PO) = {
  proc run() : bool = {
    var ekp, eks, ssE, ctE, ssH, ssR, dka, dkb, ctH, ctR, cidv, h, k, b;
    (ekp, eks) <$ dkg;
    (ssE, ctE) <$ enc ekp;
    (ssH, ssR, dka, dkb, ctH, ctR, cidv) <@ A.setup();
    h <- transcript dka dkb ekp ctH ctR ctE cidv;
    k <@ O.f(ekp, ctE, ssH, ssR, h);
    b <@ A.distinguish(ekp, ctE, k);
    return b;
  }
}.

equiv prf_real (A <: SKAdv{-PReal}) :
  PIND(Red2(A)).real ~ SKExp(A).ideal : ={glob A} ==> ={res}.
proof.
proc; inline *; swap{1} 1 2; wp.
call (_: true); wp; call (_: true); auto=> />; smt().
qed.

equiv prf_ideal (A <: SKAdv) :
  PIND(Red2(A)).ideal ~ ExpRand(A).main : ={glob A} ==> ={res}.
proof.
proc; inline *; sim.
qed.

lemma prf_hop &m (A <: SKAdv{-PReal}) :
  `| Pr[SKExp(A).ideal() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  = `| Pr[PIND(Red2(A)).real() @ &m : res] - Pr[PIND(Red2(A)).ideal() @ &m : res] |.
proof.
have h1 : Pr[PIND(Red2(A)).real()  @ &m : res] = Pr[SKExp(A).ideal() @ &m : res]
  by byequiv (prf_real A).
have h2 : Pr[PIND(Red2(A)).ideal() @ &m : res] = Pr[ExpRand(A).main() @ &m : res]
  by byequiv (prf_ideal A).
by rewrite h1 h2.
qed.

(* ==== FORWARD SECRECY (ephemeral slot) ==================================== *)
(* The session-key distinguishing advantage is bounded by IND-CCA (X-Wing) plus
   KDF-PRF, with NO uniformity assumption. Corruption of both long-term keys is
   captured by handing ss_H, ss_R to the distinguisher (A.setup chooses them);
   the ephemeral secret ss_E is never revealed (it is erased), which is what keeps
   the session key secret. *)
lemma forward_secrecy &m (A <: SKAdv{-CCA_ROR, -PReal}) :
  `| Pr[SKExp(A).real() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  <= `| Pr[CCA_ROR(RedCCA(A)).real() @ &m : res]
      - Pr[CCA_ROR(RedCCA(A)).ideal() @ &m : res] |
   + `| Pr[PIND(Red2(A)).real() @ &m : res]
      - Pr[PIND(Red2(A)).ideal() @ &m : res] |.
proof.
have hcca := sk_indcca &m A.
have hprf := prf_hop &m A.
have tri :
  `| Pr[SKExp(A).real() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  <= `| Pr[SKExp(A).real() @ &m : res]  - Pr[SKExp(A).ideal() @ &m : res] |
   + `| Pr[SKExp(A).ideal() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  by apply ler_dist_add.
by rewrite -hcca -hprf.
qed.
