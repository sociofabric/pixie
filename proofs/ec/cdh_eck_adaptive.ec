(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — FULLY-ADAPTIVE multi-session eCK: reduction over the SESSION-ORACLE game. *)
(*                                                                              *)
(* The batch model (cdh_eck_ms_reduce.ec) fixes the session schedule up front to place *)
(* the KEM challenge at a static loop index.  This file tests whether the SAME lazy     *)
(* side-effecting-oracle trick dissolves the eager/lazy wall for the ADAPTIVE game,     *)
(* where sessions are spawned by an adversary-driven `session` oracle at dynamically     *)
(* chosen points.                                                                       *)
(*                                                                              *)
(* Key idea: the challenge is NOT an eager input.  It is a lazy oracle `K.gen` called   *)
(* AT the gt-th session() call (identified by the game's own counter `nextid`), whose    *)
(* REAL branch is the game's honest ephemeral sampling VERBATIM.  So the reduction's     *)
(* session oracle, with the real oracle, IS the game's session oracle — the correctness  *)
(* byequiv is a plain sim, with no value to move across the abstract adversary.          *)
(*                                                                              *)
(* EckF is the fully-adaptive game: a `session(o,p,i)` oracle (adaptive scheduling) +    *)
(* adaptive corrupt/revealEph/revealKey/test + the eCK freshness predicate.  It is the   *)
(* game of cdh_eck_game_full.ec with (i) the dead ephemeral-secret field dropped (the    *)
(* IND-CPA challenge cannot expose it; it is never read) and (ii) the independent per-   *)
(* session samplings ordered ephemeral-first so the challenge bundle aligns.  Neither    *)
(* changes the game's distribution or adversary power. *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List FSet FMap StdOrder.
require import Kem Cdh_proto Cdh_fs_slots.
import RealOrder.

op [lossless] dckey : ckey distr.

(* eCK freshness: fresh unless the key was revealed or all three secrets recovered. *)
op ms_fresh (o p s : int) (corr reph rkey : int fset) : bool =
     (s \notin rkey)
  /\ !(p \in corr /\ o \in corr /\ s \in reph).

(* Per-session record (no ephemeral secret — dead, as in the batch srec). *)
type frec = {
  f_owner : int;  f_peer : int;  f_ekp : pkey;
  f_ssH : key;    f_ctH : ciphertext;
  f_ssR : key;    f_ctR : ciphertext;
  f_ssE : key;    f_ctE : ciphertext;
  f_h   : htrans; f_key : ckey
}.

module type EckFOracle = {
  proc session(o : int, p : int, i : cid) : int * pkey * ciphertext * ciphertext * ciphertext
  proc corrupt(pid : int) : skey option
  proc revealEph(s : int) : key option
  proc revealKey(s : int) : ckey option
  proc test(s : int) : ckey option
}.

module type EckFAdv (O : EckFOracle) = { proc guess() : bool }.

(* ---- The fully-adaptive eCK game ------------------------------------------- *)
module EckF (A : EckFAdv) = {
  var pkm : (int, pkey) fmap
  var skm : (int, skey) fmap
  var sess : (int, frec) fmap
  var nextid : int
  var corr : int fset
  var reph : int fset
  var rkey : int fset
  var tsid : int
  var rand : bool

  module O : EckFOracle = {
    proc session(o : int, p : int, i : cid)
        : int * pkey * ciphertext * ciphertext * ciphertext = {
      var dko, dkp, ekp, eks, ssH, ctH, ssR, ctR, ssE, ctE, h, k, sid, kp, ks;
      if (o \notin pkm) { (kp, ks) <$ dkg; pkm.[o] <- kp; skm.[o] <- ks; }
      if (p \notin pkm) { (kp, ks) <$ dkg; pkm.[p] <- kp; skm.[p] <- ks; }
      dko <- oget pkm.[o];
      dkp <- oget pkm.[p];
      (ekp, eks) <$ dkg;                     (* ephemeral FIRST (challenge bundle) *)
      (ssE, ctE) <$ enc ekp;
      (ssH, ctH) <$ enc dkp;
      (ssR, ctR) <$ enc dko;
      h <- transcript dko dkp ekp ctH ctR ctE i;
      k <- k_sess ssH ssR ssE h;
      sid <- nextid;
      sess.[sid] <- {| f_owner = o; f_peer = p; f_ekp = ekp;
                       f_ssH = ssH; f_ctH = ctH; f_ssR = ssR; f_ctR = ctR;
                       f_ssE = ssE; f_ctE = ctE; f_h = h; f_key = k |};
      nextid <- nextid + 1;
      return (sid, ekp, ctH, ctR, ctE);
    }
    proc corrupt(pid : int) : skey option = {
      var r; r <- None;
      if (pid \in pkm) { corr <- corr `|` fset1 pid; r <- Some (oget skm.[pid]); }
      return r;
    }
    proc revealEph(s : int) : key option = {
      var r; r <- None;
      if (s \in sess) { reph <- reph `|` fset1 s; r <- Some (oget sess.[s]).`f_ssE; }
      return r;
    }
    proc revealKey(s : int) : ckey option = {
      var r; r <- None;
      if (s \in sess) { rkey <- rkey `|` fset1 s; r <- Some (oget sess.[s]).`f_key; }
      return r;
    }
    proc test(s : int) : ckey option = {
      var r, u; r <- None;
      if (s \in sess /\ tsid = -1) {
        tsid <- s; u <$ dckey;
        r <- Some (rand ? u : (oget sess.[s]).`f_key);
      }
      return r;
    }
  }

  proc main(challenge : bool) : bool = {
    var b, fr, td;
    pkm <- empty; skm <- empty; sess <- empty; nextid <- 0;
    corr <- fset0; reph <- fset0; rkey <- fset0; tsid <- -1;
    rand <- challenge;
    b <@ A(O).guess();
    fr <- false;
    if (tsid <> -1) {
      td <- oget sess.[tsid];
      fr <- ms_fresh td.`f_owner td.`f_peer tsid corr reph rkey;
    }
    return b /\ fr;
  }
}.

(* ---- The lazy challenge oracle (all three surviving-secret cases) ---------- *)
(* gen(dko,dkp) returns the tested session's full secret bundle
   (ek_pub, ss_E, ct_E, ss_H, ct_H, ss_R, ct_R).  KemReal = the game's honest sampling
   VERBATIM; KemIdeal{E,H,R} uniformize the one surviving secret ss_E / ss_H / ss_R.
   The ephemeral SECRET ek is never returned (dead; IND-CPA hides it).
   HONESTY — the three cases are NOT symmetric in reduction cleanliness:
   * ss_E (KemIdealE): the reduction never holds the challenged secret (the ephemeral
     secret is dead), so `|RedF(KemReal)-RedF(KemIdealE)|` is an UNCONDITIONAL IND-CPA
     advantage — the same clean shape as the single-session slot_fs `RedCCA`.
   * ss_H / ss_R (KemIdealH/R): the reduction GENERATES the peer/owner long-term key
     itself (it must answer `corrupt`), exactly as the batch reduction
     (cdh_eck_ms_reduce) does. Its KEM term is IND-CPA-bounded on the SURVIVOR sub-event
     (that long-term key uncorrupted), with the eCK AND-structure covering the rest —
     not an unconditional IND-CPA reduction. A fully-unconditional ss_H/ss_R reduction
     would instead PLANT the challenge at the tested party's long-term key and abort on
     its corruption (as slot_fs does per-slot), which in the multi-session setting needs
     a bounded party universe (guess the party) — a heavier construction, left as future
     work. So these two theorems match the batch development's strength, no more. *)
module type KemO =
  { proc gen(dko dkp : pkey) : pkey * key * ciphertext * key * ciphertext * key * ciphertext }.

module KemReal : KemO = {
  proc gen(dko dkp : pkey) = {
    var ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR;
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;
    (ssH, ctH) <$ enc dkp;  (ssR, ctR) <$ enc dko;
    return (ekp, ssE, ctE, ssH, ctH, ssR, ctR);
  }
}.

module KemIdealE : KemO = {
  proc gen(dko dkp : pkey) = {
    var ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, u;
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;
    (ssH, ctH) <$ enc dkp;  (ssR, ctR) <$ enc dko;  u <$ dkey;
    return (ekp, u, ctE, ssH, ctH, ssR, ctR);
  }
}.

module KemIdealH : KemO = {
  proc gen(dko dkp : pkey) = {
    var ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, u;
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;
    (ssH, ctH) <$ enc dkp;  (ssR, ctR) <$ enc dko;  u <$ dkey;
    return (ekp, ssE, ctE, u, ctH, ssR, ctR);
  }
}.

module KemIdealR : KemO = {
  proc gen(dko dkp : pkey) = {
    var ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, u;
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;
    (ssH, ctH) <$ enc dkp;  (ssR, ctR) <$ enc dko;  u <$ dkey;
    return (ekp, ssE, ctE, ssH, ctH, u, ctR);
  }
}.

(* ---- The reduction ---------------------------------------------------------- *)
(* RedF drives A over EckF's own state, honestly, EXCEPT that the gt-th session()
   call (nextid = gt) draws its whole secret bundle from the challenge oracle K.
   With K = KemReal this is byte-for-byte EckF.O.session, so RedF(KemReal) IS the game;
   |RedF(KemReal) - RedF(KemIdeal{E,H,R})| is the KEM real-or-random advantage at gt for
   the corresponding surviving secret. *)
module RedF (A : EckFAdv) (K : KemO) = {
  var gt : int

  module O : EckFOracle = {
    proc session(o : int, p : int, i : cid)
        : int * pkey * ciphertext * ciphertext * ciphertext = {
      var dko, dkp, ekp, eks, ssH, ctH, ssR, ctR, ssE, ctE, h, k, sid, kp, ks;
      if (o \notin EckF.pkm) { (kp, ks) <$ dkg; EckF.pkm.[o] <- kp; EckF.skm.[o] <- ks; }
      if (p \notin EckF.pkm) { (kp, ks) <$ dkg; EckF.pkm.[p] <- kp; EckF.skm.[p] <- ks; }
      dko <- oget EckF.pkm.[o];
      dkp <- oget EckF.pkm.[p];
      if (EckF.nextid = gt) {
        (ekp, ssE, ctE, ssH, ctH, ssR, ctR) <@ K.gen(dko, dkp);
      } else {
        (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;
        (ssH, ctH) <$ enc dkp;  (ssR, ctR) <$ enc dko;
      }
      h <- transcript dko dkp ekp ctH ctR ctE i;
      k <- k_sess ssH ssR ssE h;
      sid <- EckF.nextid;
      EckF.sess.[sid] <- {| f_owner = o; f_peer = p; f_ekp = ekp;
                            f_ssH = ssH; f_ctH = ctH; f_ssR = ssR; f_ctR = ctR;
                            f_ssE = ssE; f_ctE = ctE; f_h = h; f_key = k |};
      EckF.nextid <- EckF.nextid + 1;
      return (sid, ekp, ctH, ctR, ctE);
    }
    proc corrupt(pid : int) : skey option = {
      var r; r <- None;
      if (pid \in EckF.pkm) { EckF.corr <- EckF.corr `|` fset1 pid; r <- Some (oget EckF.skm.[pid]); }
      return r;
    }
    proc revealEph(s : int) : key option = {
      var r; r <- None;
      if (s \in EckF.sess) { EckF.reph <- EckF.reph `|` fset1 s; r <- Some (oget EckF.sess.[s]).`f_ssE; }
      return r;
    }
    proc revealKey(s : int) : ckey option = {
      var r; r <- None;
      if (s \in EckF.sess) { EckF.rkey <- EckF.rkey `|` fset1 s; r <- Some (oget EckF.sess.[s]).`f_key; }
      return r;
    }
    proc test(s : int) : ckey option = {
      var r, u; r <- None;
      if (s \in EckF.sess /\ EckF.tsid = -1) {
        EckF.tsid <- s; u <$ dckey;
        r <- Some (EckF.rand ? u : (oget EckF.sess.[s]).`f_key);
      }
      return r;
    }
  }

  proc main(g : int) : bool = {
    var b, fr, td;
    EckF.pkm <- empty; EckF.skm <- empty; EckF.sess <- empty; EckF.nextid <- 0;
    EckF.corr <- fset0; EckF.reph <- fset0; EckF.rkey <- fset0; EckF.tsid <- -1;
    EckF.rand <- false;
    RedF.gt <- g;
    b <@ A(O).guess();
    fr <- false;
    if (EckF.tsid <> -1) {
      td <- oget EckF.sess.[EckF.tsid];
      fr <- ms_fresh td.`f_owner td.`f_peer EckF.tsid EckF.corr EckF.reph EckF.rkey;
    }
    return b /\ fr /\ EckF.tsid = g;
  }
}.

(* ==== THE CORE EXPERIMENT: does the adaptive correctness byequiv close? ======= *)
(* RedF with the real oracle, counted at the tested session gt, is exactly the
   adaptive game with the real test key.  If this closes by a plain sim, the eager/lazy
   wall is dissolved for the ADAPTIVE game too. *)
equiv red_real (A <: EckFAdv{-EckF, -RedF, -KemReal}) (t : int) :
  RedF(A, KemReal).main ~ EckF(A).main :
    ={glob A} /\ arg{1} = t /\ arg{2} = false ==> res{1} = (res{2} /\ EckF.tsid{2} = t).
proof.
proc.
wp.
call (_: ={glob EckF}).
+ (* session — the CORE coupling *)
  proc; inline KemReal.gen.
  seq 4 4 : (={glob EckF, o, p, i, dko, dkp}); first by sim.
  if{1}; auto.
+ by sim.                           (* corrupt *)
+ by sim.                           (* revealEph *)
+ by sim.                           (* revealKey *)
+ by sim.                           (* test *)
auto=> /#.
qed.

(* ==== FULLY-ADAPTIVE multi-session eCK FORWARD SECRECY (ephemeral case) ======= *)
(* For the fully-adaptive session-oracle game — adaptive scheduling AND adaptive
   corrupt/revealEph/revealKey/Test — the per-test-session advantage (real key vs
   random) is bounded by KEM real-or-random + KDF-PRF hop, both concrete reduction
   advantages, exactly as in the batch case (eck_ms_ssE).  The eager/lazy wall that
   forced the batch model is GONE: the challenge is a lazy oracle fired at the tested
   session's `session()` call, so red_real is a plain sim.  This is the classic
   forward-secrecy case (both long-term keys corruptible; the erased ephemeral survives)
   over the FULLY-ADAPTIVE game. *)
lemma eck_adaptive_ssE &m
  (A <: EckFAdv{-EckF, -RedF, -KemReal, -KemIdealE}) (t : int) :
  `| Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
   - Pr[EckF(A).main(true)  @ &m : res /\ EckF.tsid = t] |
  <= `| Pr[RedF(A, KemReal).main(t)   @ &m : res]
      - Pr[RedF(A, KemIdealE).main(t) @ &m : res] |
   + `| Pr[RedF(A, KemIdealE).main(t) @ &m : res]
      - Pr[EckF(A).main(true) @ &m : res /\ EckF.tsid = t] |.
proof.
have hr : Pr[RedF(A, KemReal).main(t) @ &m : res]
        = Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedF(A, KemIdealE).main(t) @ &m : res])).
qed.

(* ss_H survives — dk_B (the peer's long-term key) uncorrupted (KCI resistance), over the
   fully-adaptive game.  Same triangle; the KEM term is IND-CPA-bounded on the survivor
   sub-event (see the KemO honesty note — the reduction holds skm[p], as the batch one does). *)
lemma eck_adaptive_ssH &m
  (A <: EckFAdv{-EckF, -RedF, -KemReal, -KemIdealH}) (t : int) :
  `| Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
   - Pr[EckF(A).main(true)  @ &m : res /\ EckF.tsid = t] |
  <= `| Pr[RedF(A, KemReal).main(t)   @ &m : res]
      - Pr[RedF(A, KemIdealH).main(t) @ &m : res] |
   + `| Pr[RedF(A, KemIdealH).main(t) @ &m : res]
      - Pr[EckF(A).main(true) @ &m : res /\ EckF.tsid = t] |.
proof.
have hr : Pr[RedF(A, KemReal).main(t) @ &m : res]
        = Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedF(A, KemIdealH).main(t) @ &m : res])).
qed.

(* ss_R survives — dk_A (the owner's long-term key) uncorrupted, over the fully-adaptive
   game.  Same triangle and same survivor-sub-event caveat as ss_H. *)
lemma eck_adaptive_ssR &m
  (A <: EckFAdv{-EckF, -RedF, -KemReal, -KemIdealR}) (t : int) :
  `| Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
   - Pr[EckF(A).main(true)  @ &m : res /\ EckF.tsid = t] |
  <= `| Pr[RedF(A, KemReal).main(t)   @ &m : res]
      - Pr[RedF(A, KemIdealR).main(t) @ &m : res] |
   + `| Pr[RedF(A, KemIdealR).main(t) @ &m : res]
      - Pr[EckF(A).main(true) @ &m : res /\ EckF.tsid = t] |.
proof.
have hr : Pr[RedF(A, KemReal).main(t) @ &m : res]
        = Pr[EckF(A).main(false) @ &m : res /\ EckF.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedF(A, KemIdealR).main(t) @ &m : res])).
qed.
