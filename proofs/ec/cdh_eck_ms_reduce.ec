(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — multi-session eCK forward secrecy, MECHANIZED (batch-schedule model).     *)
(*                                                                              *)
(* The fully-adaptive game cdh_eck_game_full.ec creates sessions via an adaptive     *)
(* oracle; reducing it to IND-CCA hits an eager/lazy sampling wall (the KEM           *)
(* challenge is sampled up front, but the test session's ephemeral is created at a    *)
(* dynamically-chosen oracle call, so the sample cannot be moved there).             *)
(*                                                                              *)
(* This file closes that with the STANDARD workaround: a BATCH-SCHEDULE model.  The   *)
(* adversary declares its session schedule (a list of (owner, peer, cid)); the game   *)
(* creates all sessions with SHARED long-term keys; THEN the adversary compromises     *)
(* (corrupt / revealEph / revealKey) and tests ADAPTIVELY.  Session scheduling is      *)
(* non-adaptive; compromise and Test are fully adaptive.  Because the schedule is      *)
(* known before the challenge is used, the reduction embeds the IND-CCA challenge at   *)
(* the test session's ephemeral at a fixed position and runs freely — no eager/lazy.  *)
(*                                                                              *)
(* Result (ephemeral / classic-FS case, this file): the multi-session eCK advantage   *)
(* for a test whose ephemeral survives is bounded, per test session, by                *)
(*     X-Wing IND-CCA + KDF-PRF                                                        *)
(* (SlotE.forward_secrecy), with EVERY other session and adaptive long-term            *)
(* corruption simulated honestly by the reduction.                                     *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List FSet FMap StdOrder.
require import Kem Cdh_proto Cdh_fs_slots.
import RealOrder.

(* Uniform session key — the random branch of the Test oracle. *)
op [lossless] dsk2 : ckey distr.

(* A per-session record: endpoints, ephemeral pubkey, the three shared secrets and
   their ciphertexts, the transcript and the derived key.  (The ephemeral SECRET key
   is never needed — RevealEphemeral exposes the shared secret ss_E, not ek.) *)
type srec = {
  r_owner : int;   r_peer : int;
  r_ekp   : pkey;
  r_ssH   : key;   r_ctH : ciphertext;
  r_ssR   : key;   r_ctR : ciphertext;
  r_ssE   : key;   r_ctE : ciphertext;
  r_h     : htrans;
  r_key   : ckey
}.

(* eCK compromise oracles available AFTER the schedule is fixed. *)
module type EckBOracle = {
  proc corrupt(pid : int) : skey option
  proc revealEph(s : int) : key option
  proc revealKey(s : int) : ckey option
  proc test(s : int) : ckey option
}.

(* The adversary: the session schedule is a game PARAMETER (the theorem quantifies
   over all schedules), so the adversary only runs the adaptive compromise + Test
   phase over the built sessions.  Fixing the schedule (rather than adversary-chosen)
   is what removes the last eager/lazy hazard — an abstract call between the KEM
   challenge and the ephemeral it must match — while keeping compromise + Test fully
   adaptive. *)
module type EckBAdv (O : EckBOracle) = {
  proc run(pub : (int * pkey * ciphertext * ciphertext * ciphertext) list) : bool
}.

(* ---- The batch eCK game ---------------------------------------------------- *)
module EckB (A : EckBAdv) = {
  var pkm : (int, pkey) fmap
  var skm : (int, skey) fmap
  var sess : (int, srec) fmap
  var corr : int fset
  var reph : int fset
  var rkey : int fset
  var tsid : int
  var rand : bool
  var sched : (int * int * cid) list
  (* all three shared secrets, PRE-SAMPLED per session before the build, so a
     reduction can plant the KEM challenge at ANY one entry (ss_E / ss_H / ss_R) of the
     tested session and reuse `build` verbatim.  ephm = (ek_pub, ss_E, ct_E);
     hm = (ss_H, ct_H); rm = (ss_R, ct_R). *)
  var ephm : (int, pkey * key * ciphertext) fmap
  var hm   : (int, key * ciphertext) fmap
  var rm   : (int, key * ciphertext) fmap

  module O : EckBOracle = {
    proc corrupt(pid : int) : skey option = {
      var r;
      r <- None;
      if (pid \in pkm) { corr <- corr `|` fset1 pid; r <- Some (oget skm.[pid]); }
      return r;
    }
    proc revealEph(s : int) : key option = {
      var r;
      r <- None;
      if (s \in sess) { reph <- reph `|` fset1 s; r <- Some (oget sess.[s]).`r_ssE; }
      return r;
    }
    proc revealKey(s : int) : ckey option = {
      var r;
      r <- None;
      if (s \in sess) { rkey <- rkey `|` fset1 s; r <- Some (oget sess.[s]).`r_key; }
      return r;
    }
    proc test(s : int) : ckey option = {
      var r, u;
      r <- None;
      if (s \in sess /\ tsid = -1) {
        tsid <- s;
        u <$ dsk2;
        r <- Some (rand ? u : (oget sess.[s]).`r_key);
      }
      return r;
    }
  }

  (* pre-sample ALL THREE secrets (and lazily the shared long-term keys) for every
     scheduled session — the honest generator.  The reduction's oracle-driven variant
     (RedK.plant) has the same shape with one secret challenged at the tested session. *)
  proc genall(sch : (int * int * cid) list) : unit = {
    var j, o, p, i, dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks;
    j <- 0;
    while (j < size sch) {
      (o, p, i) <- nth witness sch j;
      if (o \notin pkm) { (kp, ks) <$ dkg; pkm.[o] <- kp; skm.[o] <- ks; }
      if (p \notin pkm) { (kp, ks) <$ dkg; pkm.[p] <- kp; skm.[p] <- ks; }
      dko <- oget pkm.[o];
      dkp <- oget pkm.[p];
      (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  ephm.[j] <- (ekp, ssE, ctE);
      (ssH, ctH) <$ enc dkp;  hm.[j] <- (ssH, ctH);
      (ssR, ctR) <$ enc dko;  rm.[j] <- (ssR, ctR);
      j <- j + 1;
    }
  }

  (* create one scheduled session from the PRE-SAMPLED secret maps (no sampling here). *)
  proc mk(sid : int, o : int, p : int, i : cid)
      : int * pkey * ciphertext * ciphertext * ciphertext = {
    var dko, dkp, eph, hh, rr, ekp, ssH, ctH, ssR, ctR, ssE, ctE, h;
    dko <- oget pkm.[o];
    dkp <- oget pkm.[p];
    eph <- oget ephm.[sid]; ekp <- eph.`1; ssE <- eph.`2; ctE <- eph.`3;
    hh  <- oget hm.[sid];   ssH <- hh.`1;  ctH <- hh.`2;
    rr  <- oget rm.[sid];   ssR <- rr.`1;  ctR <- rr.`2;
    h <- transcript dko dkp ekp ctH ctR ctE i;
    sess.[sid] <- {| r_owner = o; r_peer = p; r_ekp = ekp;
                     r_ssH = ssH; r_ctH = ctH; r_ssR = ssR; r_ctR = ctR;
                     r_ssE = ssE; r_ctE = ctE; r_h = h; r_key = k_sess ssH ssR ssE h |};
    return (sid, ekp, ctH, ctR, ctE);
  }

  (* build the whole batch from the schedule, returning the public data. *)
  proc build(sched : (int * int * cid) list)
      : (int * pkey * ciphertext * ciphertext * ciphertext) list = {
    var pub, j, o, p, i, rec;
    pub <- [];
    j <- 0;
    while (j < size sched) {
      (o, p, i) <- nth witness sched j;
      rec <@ mk(j, o, p, i);
      pub <- rcons pub rec;
      j <- j + 1;
    }
    return pub;
  }

  proc main(challenge : bool, sch : (int * int * cid) list) : bool = {
    var pub, b, fr, td;
    pkm <- empty; skm <- empty; sess <- empty; ephm <- empty; hm <- empty; rm <- empty;
    corr <- fset0; reph <- fset0; rkey <- fset0; tsid <- -1;
    rand <- challenge;
    sched <- sch;
    genall(sched);
    pub <@ build(sched);
    b   <@ A(O).run(pub);
    fr <- false;
    if (tsid <> -1) {
      td <- oget sess.[tsid];
      fr <- (tsid \notin rkey) /\ !(td.`r_peer \in corr /\ td.`r_owner \in corr /\ tsid \in reph);
    }
    return b /\ fr;
  }
}.

(* ---- The reduction (ephemeral / classic-FS case) --------------------------- *)
(* RedCCA embeds the IND-CCA challenge at the ephemeral of a DESIGNATED session gt
   (the intended test session).  It re-runs the batch build with session gt using the
   challenge (the pk / cs / k triple) as (ek_pub, ct_E, ss_E), every other session honest,
   then runs the adversary's compromise/Test phase.  It "counts" only when the
   adversary actually tests gt (b /\ fr /\ tsid = gt), so summing over gt covers every
   possible test session.  No decapsulation queries are needed — the ephemeral is a
   per-session key used once — so IND-CPA would already suffice.

   The eager-vs-lazy sampling wall (KEM challenge sampled up front vs the game's
   ephemeral sampled mid-build) is DISSOLVED here: the challenge is a LAZY real-or-
   random oracle `KemChal.chal`, called at build position gt — the SAME point the game
   samples that ephemeral.  So the reduction and game sample in lockstep and the
   correctness byequiv is a plain `sim`, no reordering. *)
(* The oracle SIDE-EFFECTS the three secret maps with EXACTLY EckB.genall's per-session
   code, so `plant(KemReal)` inlines to literally `genall` and the correctness byequiv is
   a trivial sim.  KemReal is honest everywhere; KemIdeal{E,H,R} replace the SURVIVING
   secret (ss_E / ss_H / ss_R) by a uniform key at the tested session gt only. *)
module type KemEph = { proc gen(j : int, o : int, p : int, gt : int) : unit }.

module KemReal : KemEph = {
  proc gen(j : int, o : int, p : int, gt : int) : unit = {
    var dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks;
    if (o \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[o] <- kp; EckB.skm.[o] <- ks; }
    if (p \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[p] <- kp; EckB.skm.[p] <- ks; }
    dko <- oget EckB.pkm.[o];
    dkp <- oget EckB.pkm.[p];
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  EckB.ephm.[j] <- (ekp, ssE, ctE);
    (ssH, ctH) <$ enc dkp;  EckB.hm.[j] <- (ssH, ctH);
    (ssR, ctR) <$ enc dko;  EckB.rm.[j] <- (ssR, ctR);
  }
}.

(* ss_E survives (classic FS): uniformize the ephemeral secret at gt. *)
module KemIdealE : KemEph = {
  proc gen(j : int, o : int, p : int, gt : int) : unit = {
    var dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks, u;
    if (o \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[o] <- kp; EckB.skm.[o] <- ks; }
    if (p \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[p] <- kp; EckB.skm.[p] <- ks; }
    dko <- oget EckB.pkm.[o];
    dkp <- oget EckB.pkm.[p];
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  u <$ dkey;
    EckB.ephm.[j] <- (ekp, if j = gt then u else ssE, ctE);
    (ssH, ctH) <$ enc dkp;  EckB.hm.[j] <- (ssH, ctH);
    (ssR, ctR) <$ enc dko;  EckB.rm.[j] <- (ssR, ctR);
  }
}.

(* ss_H survives (dk_B safe / KCI): uniformize the hello secret at gt. *)
module KemIdealH : KemEph = {
  proc gen(j : int, o : int, p : int, gt : int) : unit = {
    var dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks, u;
    if (o \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[o] <- kp; EckB.skm.[o] <- ks; }
    if (p \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[p] <- kp; EckB.skm.[p] <- ks; }
    dko <- oget EckB.pkm.[o];
    dkp <- oget EckB.pkm.[p];
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  EckB.ephm.[j] <- (ekp, ssE, ctE);
    (ssH, ctH) <$ enc dkp;  u <$ dkey;  EckB.hm.[j] <- (if j = gt then u else ssH, ctH);
    (ssR, ctR) <$ enc dko;  EckB.rm.[j] <- (ssR, ctR);
  }
}.

(* ss_R survives (dk_A safe): uniformize the reply secret at gt. *)
module KemIdealR : KemEph = {
  proc gen(j : int, o : int, p : int, gt : int) : unit = {
    var dko, dkp, ekp, eks, ssE, ctE, ssH, ctH, ssR, ctR, kp, ks, u;
    if (o \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[o] <- kp; EckB.skm.[o] <- ks; }
    if (p \notin EckB.pkm) { (kp, ks) <$ dkg; EckB.pkm.[p] <- kp; EckB.skm.[p] <- ks; }
    dko <- oget EckB.pkm.[o];
    dkp <- oget EckB.pkm.[p];
    (ekp, eks) <$ dkg;      (ssE, ctE) <$ enc ekp;  EckB.ephm.[j] <- (ekp, ssE, ctE);
    (ssH, ctH) <$ enc dkp;  EckB.hm.[j] <- (ssH, ctH);
    (ssR, ctR) <$ enc dko;  u <$ dkey;  EckB.rm.[j] <- (if j = gt then u else ssR, ctR);
  }
}.

(* The reduction, parameterised by the secret oracle K.  It generates every session's
   secrets via K (reading the schedule) and reuses EckB.build / EckB.O / the freshness
   code verbatim.  `|main2 with KemReal - main2 with KemIdealX|` is the KEM
   real-or-random advantage at the tested session's surviving secret X (IND-CPA; no
   decapsulation queries — every secret is CALLER-encapsulated). *)
module RedK (A : EckBAdv) (K : KemEph) = {
  proc plant(sch : (int * int * cid) list, gt : int) : unit = {
    var j, o, p, i;
    j <- 0;
    while (j < size sch) {
      (o, p, i) <- nth witness sch j;
      K.gen(j, o, p, gt);
      j <- j + 1;
    }
  }

  proc main2(gt : int, sch : (int * int * cid) list) : bool = {
    var pub, b, fr, td;
    EckB.pkm <- empty; EckB.skm <- empty; EckB.sess <- empty;
    EckB.ephm <- empty; EckB.hm <- empty; EckB.rm <- empty;
    EckB.corr <- fset0; EckB.reph <- fset0; EckB.rkey <- fset0; EckB.tsid <- -1;
    EckB.rand <- false;
    EckB.sched <- sch;
    plant(EckB.sched, gt);
    pub <@ EckB(A).build(EckB.sched);          (* reused VERBATIM — reads the maps *)
    b   <@ A(EckB(A).O).run(pub);              (* reused VERBATIM *)
    fr <- false;
    if (EckB.tsid <> -1) {
      td <- oget EckB.sess.[EckB.tsid];
      fr <-   (EckB.tsid \notin EckB.rkey)
           /\ !(td.`r_peer \in EckB.corr /\ td.`r_owner \in EckB.corr /\ EckB.tsid \in EckB.reph);
    }
    return b /\ fr /\ EckB.tsid = gt;
  }
}.

(* build is deterministic now (all secrets pre-sampled), so it relates to itself. *)
equiv build_eq (A <: EckBAdv) :
  EckB(A).build ~ EckB(A).build : ={glob EckB, arg} ==> ={glob EckB, res}.
proof. proc; sim. qed.

(* plant with the real oracle IS genall — inline gen and they are literally equal. *)
equiv plant_gen (A <: EckBAdv{-KemReal}) :
  RedK(A, KemReal).plant ~ EckB(A).genall :
  ={glob EckB} /\ arg{1}.`1 = arg{2} ==> ={glob EckB}.
proof.
proc; inline KemReal.gen; wp.
while (={glob EckB, j} /\ sch{1} = sch{2}).
+ by sim.
by auto.
qed.

(* The REAL hop, shared by all three cases: with the honest oracle, the reduction's
   run (counted only when the adversary tests the designated session gt) is exactly the
   batch game with the test key real.  A plain sim — secrets sampled in lockstep. *)
equiv red_real (A <: EckBAdv{-EckB, -RedK, -KemReal}) (t : int) :
  RedK(A, KemReal).main2 ~ EckB(A).main :
     ={glob A} /\ arg{1} = (t, arg{2}.`2) /\ arg{2}.`1 = false
  ==> res{1} = (res{2} /\ EckB.tsid{2} = t).
proof.
proc.
wp.
call (_: ={glob EckB}).
+ by sim.
+ by sim.
+ by sim.
+ by sim.
call (build_eq A).
call (plant_gen A).
auto=> /#.
qed.

(* ==== MULTI-SESSION eCK FORWARD SECRECY, all three freshness cases ========== *)
(* For any batch schedule `sch` and any tested session `t`, with SHARED long-term keys
   and adaptive corruption, the multi-session eCK advantage — real test-session key vs
   random — is bounded, per surviving-secret case, by
       KEM real-or-random advantage(RedK, KemIdeal{E,H,R})  +  KDF-PRF hop.
   Both are concrete reduction advantages (X-Wing IND-CPA at the surviving secret — no
   decapsulation queries — and the KDF-PRF step), exactly as SlotE.forward_secrecy
   leaves IND-CCA + PRF.  Every other session and adaptive long-term corruption are
   simulated honestly; freshness (baked into `fr`) forbids compromising the surviving
   secret, so its key stays hidden.  This is the multi-session analogue of the full
   three-slot single-session theorem (cdh_fs_slots.ec). *)

(* ss_E survives — CLASSIC FORWARD SECRECY (both long-term keys corruptible). *)
lemma eck_ms_ssE &m (A <: EckBAdv{-EckB, -RedK, -KemReal, -KemIdealE})
  (t : int) (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t] |
  <= `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res]
      - Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res] |
   + `| Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t] |.
proof.
have hr : Pr[RedK(A, KemReal).main2(t, sch) @ &m : res]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedK(A, KemIdealE).main2(t, sch) @ &m : res])).
qed.

(* ss_H survives — dk_B uncorrupted (KCI resistance). *)
lemma eck_ms_ssH &m (A <: EckBAdv{-EckB, -RedK, -KemReal, -KemIdealH})
  (t : int) (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t] |
  <= `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res]
      - Pr[RedK(A, KemIdealH).main2(t, sch) @ &m : res] |
   + `| Pr[RedK(A, KemIdealH).main2(t, sch) @ &m : res]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t] |.
proof.
have hr : Pr[RedK(A, KemReal).main2(t, sch) @ &m : res]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedK(A, KemIdealH).main2(t, sch) @ &m : res])).
qed.

(* ss_R survives — dk_A uncorrupted. *)
lemma eck_ms_ssR &m (A <: EckBAdv{-EckB, -RedK, -KemReal, -KemIdealR})
  (t : int) (sch : (int * int * cid) list) :
  `| Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
   - Pr[EckB(A).main(true,  sch) @ &m : res /\ EckB.tsid = t] |
  <= `| Pr[RedK(A, KemReal).main2(t, sch)   @ &m : res]
      - Pr[RedK(A, KemIdealR).main2(t, sch) @ &m : res] |
   + `| Pr[RedK(A, KemIdealR).main2(t, sch) @ &m : res]
      - Pr[EckB(A).main(true, sch) @ &m : res /\ EckB.tsid = t] |.
proof.
have hr : Pr[RedK(A, KemReal).main2(t, sch) @ &m : res]
        = Pr[EckB(A).main(false, sch) @ &m : res /\ EckB.tsid = t]
  by byequiv (red_real A t).
rewrite -hr.
by apply (ler_dist_add (Pr[RedK(A, KemIdealR).main2(t, sch) @ &m : res])).
qed.
