(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — mutual PERFECT deniability (Slice 7).                                    *)
(*                                                                              *)
(* Offline deniability = simulatability: a transcript proves nothing because the *)
(* accused party's counterpart could have fabricated it ALONE, without the       *)
(* accused's long-term secret. Because CDH authenticates with KEM+MAC (no        *)
(* signature) and every ciphertext is a public encapsulation, either party can   *)
(* reproduce the whole transcript. We prove the simulation is PERFECT (identical  *)
(* distributions), even with the accuser's secret key in the distinguisher's      *)
(* view — so it is deniable against ANY judge, classical or quantum.             *)
(*                                                                              *)
(*   caller_deniable:  Real ~ Sim_B   (callee B fabricates; caller A can deny)    *)
(*   callee_deniable:  Real ~ Sim_A   (caller A fabricates; callee B can deny)    *)
(*                                                                              *)
(* The gap between Real and Sim is: Real DECAPSULATES with the fabricator-absent  *)
(* secret; Sim ENCAPSULATES to the public key. KEM correctness makes the two      *)
(* views coincide -> perfect equivalence (probability-0 difference).             *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto.

(* The judge's view: the full public transcript, the session key (designated-
   verifier: the verifier learns it), AND the accuser's long-term secret. *)
type view =
  pkey * pkey * pkey * ciphertext * ciphertext * ciphertext * cid * M.tag * M.tag * ckey.

(* ---- Caller-side deniability (accuser = callee B, holds skB) --------------- *)
module CallerDen = {
  (* Honest run: A holds skA/eks and DECAPSULATES ct_R, ct_E; B decapsulates ct_H. *)
  proc real(cidv : cid) : view * skey = {
    var pkA, skA, pkB, skB, ekp, eks;
    var ssH, ctH, ssR, ctR, ssE, ctE, ssHb, ssRa, ssEa, h, tB, tA, ks;
    (pkA, skA) <$ dkg; (pkB, skB) <$ dkg; (ekp, eks) <$ dkg;
    (ssH, ctH) <$ enc pkB;                 (* A encapsulates ss_H to B  *)
    (ssR, ctR) <$ enc pkA;                 (* B encapsulates ss_R to A  *)
    (ssE, ctE) <$ enc ekp;                 (* B encapsulates ss_E to ekA *)
    ssHb <- odflt witness (dec skB ctH);   (* B decapsulates ss_H       *)
    ssRa <- odflt witness (dec skA ctR);   (* A decapsulates ss_R (skA) *)
    ssEa <- odflt witness (dec eks ctE);   (* A decapsulates ss_E (eks) *)
    h  <- transcript pkA pkB ekp ctH ctR ctE cidv;
    tB <- tauB ssHb ssR ssE h;             (* B's tau_B  *)
    tA <- tauA ssH ssRa ssEa h;            (* A's tau_A  *)
    ks <- k_sess ssH ssRa ssEa h;
    return ((pkA, pkB, ekp, ctH, ctR, ctE, cidv, tB, tA, ks), skB);
  }

  (* Simulation by the callee B alone: B knows skB and the public keys; it
     ENCAPSULATES ss_R to pkA and ss_E to ekp itself — never using skA/eks. *)
  proc simB(cidv : cid) : view * skey = {
    var pkA, skA, pkB, skB, ekp, eks;
    var ssH, ctH, ssR, ctR, ssE, ctE, ssHb, h, tB, tA, ks;
    (pkA, skA) <$ dkg; (pkB, skB) <$ dkg; (ekp, eks) <$ dkg;
    (ssH, ctH) <$ enc pkB;
    (ssR, ctR) <$ enc pkA;
    (ssE, ctE) <$ enc ekp;
    ssHb <- odflt witness (dec skB ctH);
    h  <- transcript pkA pkB ekp ctH ctR ctE cidv;
    tB <- tauB ssHb ssR ssE h;
    tA <- tauA ssH ssR ssE h;              (* uses ENCAPSULATED ss_R,ss_E — no skA/eks *)
    ks <- k_sess ssH ssR ssE h;
    return ((pkA, pkB, ekp, ctH, ctR, ctE, cidv, tB, tA, ks), skB);
  }
}.

(* PERFECT caller deniability: identical output distributions. skA (A's long-term
   secret) is sampled but NEVER used by simB — that is exactly the deniability.   *)
equiv caller_deniable :
  CallerDen.real ~ CallerDen.simB : ={cidv} ==> ={res}.
proof.
proc; auto; smt(decap_eq).
qed.

(* ---- Callee-side deniability (accuser = caller A, holds skA) --------------- *)
module CalleeDen = {
  (* Honest run again, now revealing skA to the judge and having B decapsulate. *)
  proc real(cidv : cid) : view * skey = {
    var pkA, skA, pkB, skB, ekp, eks;
    var ssH, ctH, ssR, ctR, ssE, ctE, ssHb, ssRa, ssEa, h, tB, tA, ks;
    (pkA, skA) <$ dkg; (pkB, skB) <$ dkg; (ekp, eks) <$ dkg;
    (ssH, ctH) <$ enc pkB; (ssR, ctR) <$ enc pkA; (ssE, ctE) <$ enc ekp;
    ssHb <- odflt witness (dec skB ctH);   (* B decapsulates ss_H (skB) *)
    ssRa <- odflt witness (dec skA ctR);
    ssEa <- odflt witness (dec eks ctE);
    h  <- transcript pkA pkB ekp ctH ctR ctE cidv;
    tB <- tauB ssHb ssR ssE h;
    tA <- tauA ssH ssRa ssEa h;
    ks <- k_sess ssH ssRa ssEa h;
    return ((pkA, pkB, ekp, ctH, ctR, ctE, cidv, tB, tA, ks), skA);
  }

  (* Simulation by the caller A alone: A knows skA (decapsulates ss_R) and picks
     the ephemeral; it ENCAPSULATES ss_H to pkB itself — never using skB.        *)
  proc simA(cidv : cid) : view * skey = {
    var pkA, skA, pkB, skB, ekp, eks;
    var ssH, ctH, ssR, ctR, ssE, ctE, ssRa, ssEa, h, tB, tA, ks;
    (pkA, skA) <$ dkg; (pkB, skB) <$ dkg; (ekp, eks) <$ dkg;
    (ssH, ctH) <$ enc pkB; (ssR, ctR) <$ enc pkA; (ssE, ctE) <$ enc ekp;
    ssRa <- odflt witness (dec skA ctR);
    ssEa <- odflt witness (dec eks ctE);
    h  <- transcript pkA pkB ekp ctH ctR ctE cidv;
    tB <- tauB ssH ssRa ssEa h;            (* uses ENCAPSULATED ss_H — no skB *)
    tA <- tauA ssH ssRa ssEa h;
    ks <- k_sess ssH ssRa ssEa h;
    return ((pkA, pkB, ekp, ctH, ctR, ctE, cidv, tB, tA, ks), skA);
  }
}.

(* PERFECT callee deniability. skB is sampled but never used by simA. *)
equiv callee_deniable :
  CalleeDen.real ~ CalleeDen.simA : ={cidv} ==> ={res}.
proof.
proc; auto; smt(decap_eq).
qed.
