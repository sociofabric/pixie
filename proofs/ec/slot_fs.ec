(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Generalized forward-secrecy SLOT theorem (frontier).                          *)
(*                                                                              *)
(* The session key is k_sess = KDF(ss_H, ss_R, ss_E). If ANY ONE of the three     *)
(* secrets survives (its KEM keypair uncorrupted / ephemeral unrevealed), the      *)
(* key is indistinguishable from random. This file proves that ONCE, abstractly:   *)
(* the surviving secret is the "challenged" slot; the other two are adversary-      *)
(* known. `place` inserts the challenge KEM public key + ciphertext into the        *)
(* transcript at that slot's position; `mix` places the challenge secret at that     *)
(* slot's KDF argument. Cloning this theory three times (ss_E / ss_H / ss_R) gives   *)
(* forward secrecy for every surviving-secret case — the full eCK AND-structure.     *)
(*                                                                              *)
(* Result: `forward_secrecy` -- session-key advantage <= X-Wing IND-CCA + KDF-PRF.  *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr StdOrder.
require import Kem Cdh_proto.
import RealOrder.

(* The transcript fields OTHER than the challenged KEM public key / ciphertext. *)
type ctx.

(* Abstract session-key OUTPUT type: instantiate to ckey (single key) or to a
   triple (ckey*ckey*ckey) for the multi-query case where the sibling conf keys
   are also revealed. *)
type oty.
(* Insert the challenge (pk, ct) into the transcript at this slot's position. *)
op place : pkey -> ciphertext -> ctx -> htrans.
(* Place the challenge secret at this slot's KDF argument (o1, o2 = the two known). *)
op mix : key -> key -> key -> htrans -> oty.

(* Uniform session key (the random branch). *)
op [lossless] dsk : oty distr.

(* A slot distinguisher: chooses the two KNOWN secrets and the transcript context,
   then — given the surviving slot's public key, ciphertext, and the session key —
   tries to tell a real session key from random. *)
module type SlotAdv = {
  proc setup() : key * key * ctx
  proc distinguish(pk : pkey, ct : ciphertext, k : oty) : bool
}.

(* Real vs uniform SURVIVING secret. *)
module SKExp (A : SlotAdv) = {
  proc real() : bool = {
    var pk, sk, ss, ct, o1, o2, c, h, k, b;
    (pk, sk) <$ dkg;
    (ss, ct) <$ enc pk;
    (o1, o2, c) <@ A.setup();
    h <- place pk ct c;
    k <- mix ss o1 o2 h;
    b <@ A.distinguish(pk, ct, k);
    return b;
  }
  proc ideal() : bool = {
    var pk, sk, ss, ct, ss', o1, o2, c, h, k, b;
    (pk, sk) <$ dkg;
    (ss, ct) <$ enc pk;
    ss' <$ dkey;
    (o1, o2, c) <@ A.setup();
    h <- place pk ct c;
    k <- mix ss' o1 o2 h;
    b <@ A.distinguish(pk, ct, k);
    return b;
  }
}.

module ExpRand (A : SlotAdv) = {
  proc main() : bool = {
    var pk, sk, ss, ct, o1, o2, c, h, k, b;
    (pk, sk) <$ dkg;
    (ss, ct) <$ enc pk;
    (o1, o2, c) <@ A.setup();
    h <- place pk ct c;
    k <$ dsk;
    b <@ A.distinguish(pk, ct, k);
    return b;
  }
}.

(* ---- IND-CCA hop: real surviving secret ~ uniform, reduced to IND-CCA ------ *)
module RedCCA (A : SlotAdv) (O : CCA_Oracle) = {
  proc guess(pk : pkey, ct : ciphertext, kc : key) : bool = {
    var o1, o2, c, h, k, b;
    (o1, o2, c) <@ A.setup();
    h <- place pk ct c;
    k <- mix kc o1 o2 h;
    b <@ A.distinguish(pk, ct, k);
    return b;
  }
}.

equiv cca_real (A <: SlotAdv{-CCA_ROR}) :
  CCA_ROR(RedCCA(A)).real ~ SKExp(A).real : ={glob A} ==> ={res}.
proof. proc; inline *; wp; call (_: true); wp; call (_: true); auto. qed.

equiv cca_ideal (A <: SlotAdv{-CCA_ROR}) :
  CCA_ROR(RedCCA(A)).ideal ~ SKExp(A).ideal : ={glob A} ==> ={res}.
proof. proc; inline *; wp; call (_: true); wp; call (_: true); auto. qed.

lemma sk_indcca &m (A <: SlotAdv{-CCA_ROR}) :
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

(* ---- PRF hop: uniform surviving secret -> random session key -------------- *)
module type PO = {
  proc f(pk : pkey, ct : ciphertext, o1 o2 : key, h : htrans) : oty
}.
module type PDist (O : PO) = { proc run() : bool { O.f } }.

module PReal : PO = {
  var kk : key
  proc init() : unit = { kk <$ dkey; }
  proc f(pk : pkey, ct : ciphertext, o1 o2 : key, h : htrans) : oty = {
    return mix kk o1 o2 h;
  }
}.
module PIdeal : PO = {
  proc f(pk : pkey, ct : ciphertext, o1 o2 : key, h : htrans) : oty = {
    var r; r <$ dsk; return r;
  }
}.
module PIND (D : PDist) = {
  proc real()  : bool = { var b; PReal.init(); b <@ D(PReal).run();  return b; }
  proc ideal() : bool = { var b;               b <@ D(PIdeal).run(); return b; }
}.

module Red2 (A : SlotAdv) (O : PO) = {
  proc run() : bool = {
    var pk, sk, ss, ct, o1, o2, c, h, k, b;
    (pk, sk) <$ dkg;
    (ss, ct) <$ enc pk;
    (o1, o2, c) <@ A.setup();
    h <- place pk ct c;
    k <@ O.f(pk, ct, o1, o2, h);
    b <@ A.distinguish(pk, ct, k);
    return b;
  }
}.

equiv prf_real (A <: SlotAdv{-PReal}) :
  PIND(Red2(A)).real ~ SKExp(A).ideal : ={glob A} ==> ={res}.
proof.
proc; inline *; swap{1} 1 2; wp.
call (_: true); wp; call (_: true); auto=> />; smt().
qed.

equiv prf_ideal (A <: SlotAdv) :
  PIND(Red2(A)).ideal ~ ExpRand(A).main : ={glob A} ==> ={res}.
proof. proc; inline *; sim. qed.

lemma prf_hop &m (A <: SlotAdv{-PReal}) :
  `| Pr[SKExp(A).ideal() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  = `| Pr[PIND(Red2(A)).real() @ &m : res] - Pr[PIND(Red2(A)).ideal() @ &m : res] |.
proof.
have h1 : Pr[PIND(Red2(A)).real()  @ &m : res] = Pr[SKExp(A).ideal() @ &m : res]
  by byequiv (prf_real A).
have h2 : Pr[PIND(Red2(A)).ideal() @ &m : res] = Pr[ExpRand(A).main() @ &m : res]
  by byequiv (prf_ideal A).
by rewrite h1 h2.
qed.

(* ==== FORWARD SECRECY for this slot ======================================= *)
lemma forward_secrecy &m (A <: SlotAdv{-CCA_ROR, -PReal}) :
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
