(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the FULL adaptive multi-session eCK game (no case decomposition).         *)
(*                                                                              *)
(* This is the comprehensive eCK experiment the earlier per-slot games abstracted: *)
(* a fixed set of parties with SHARED long-term keys, arbitrarily many concurrent   *)
(* sessions among them, and ADAPTIVE compromise oracles + a runtime freshness        *)
(* predicate over the actual oracle log.                                            *)
(*                                                                              *)
(*   parties       — each has one long-term X-Wing keypair, shared across sessions.  *)
(*   `session o p` — start a session (owner o, peer p); the honest handshake runs,   *)
(*                   producing ss_H = Encaps(dk_p), ss_R = Encaps(dk_o), ss_E =       *)
(*                   Encaps(ek_o) and the session key; returns the public transcript. *)
(*   `corrupt pid` — CorruptLongTerm: return party pid's long-term secret.           *)
(*   `revealEph s` — RevealEphemeral: return session s's ephemeral secret.           *)
(*   `revealKey s` — RevealSessionKey.                                              *)
(*   `test s`      — real-or-random challenge on session s's key.                    *)
(*                                                                              *)
(* Freshness (over the log): session s (owner o, peer p) is fresh iff its key was     *)
(* not revealed AND the adversary did not recover ALL THREE of its shared secrets —   *)
(*   ss_H iff p corrupted, ss_R iff o corrupted, ss_E iff s's ephemeral revealed.     *)
(* Only the full three-way compromise breaks the session key; any single survivor     *)
(* keeps it ~ random.                                                               *)
(*                                                                              *)
(* Active injection is captured by IND-CCA's decapsulation oracle (as in every KEM-   *)
(* AKE proof); sessions here run the honest schedule and the adversary schedules      *)
(* which parties talk, corrupts adaptively, and tests.                              *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr List FSet FMap.
require import Kem Cdh_proto.

(* Uniform session key — the random branch of the Test oracle. *)
op [lossless] dckey : ckey distr.

(* The eCK freshness predicate, over the final compromise log of a run: the tested
   session s (owner o, peer p) is fresh iff its key was not revealed and NOT all
   three of its shared secrets are recoverable —
     ss_H iff p corrupted, ss_R iff o corrupted, ss_E iff s's ephemeral revealed. *)
op ms_fresh (o p s : int) (corr reph rkey : int fset) : bool =
     (s \notin rkey)
  /\ !(p \in corr /\ o \in corr /\ s \in reph).

(* Per-session record: the two endpoints, the ephemeral keypair, the three shared
   secrets and their ciphertexts, the transcript, and the derived key. *)
type sdata = {
  s_owner : int;
  s_peer  : int;
  s_ekp   : pkey;      s_eks : skey;
  s_ssH   : key;       s_ctH : ciphertext;
  s_ssR   : key;       s_ctR : ciphertext;
  s_ssE   : key;       s_ctE : ciphertext;
  s_h     : htrans;
  s_key   : ckey
}.

(* The public correlation id for a session (adversary-schedulable). *)
type scid = cid.

module type EckMSOracle = {
  proc session(o : int, p : int, i : scid) : int * pkey * ciphertext * ciphertext * ciphertext
  proc corrupt(pid : int) : skey option
  proc revealEph(s : int) : key option
  proc revealKey(s : int) : ckey option
  proc test(s : int) : ckey option
}.

module type EckMSAdv (O : EckMSOracle) = {
  proc guess() : bool
}.

(* The experiment, parameterised by the challenge bit `rand`: when rand = false the
   test oracle returns the real session key, when true an independent uniform key.
   eCK advantage of A = |Pr[EckMS(A).main(false)] - Pr[EckMS(A).main(true)]| over the
   FRESH test session. *)
module EckMS (A : EckMSAdv) = {
  (* long-term keys, generated lazily per party index (shared across sessions) *)
  var pkm : (int, pkey) fmap
  var skm : (int, skey) fmap
  (* session store and next id *)
  var sess : (int, sdata) fmap
  var nextid : int
  (* compromise logs *)
  var corr : int fset          (* corrupted parties *)
  var reph : int fset          (* sessions whose ephemeral was revealed *)
  var rkey : int fset          (* sessions whose key was revealed *)
  var tsid : int               (* the tested session (-1 = none yet) *)
  var rand : bool              (* challenge bit: test returns uniform when true *)

  module O : EckMSOracle = {
    proc session(o : int, p : int, i : scid)
        : int * pkey * ciphertext * ciphertext * ciphertext = {
      var dko, dkp, ekp, eks, ssH, ctH, ssR, ctR, ssE, ctE, h, k, sid, kp, ks;
      if (o \notin pkm) { (kp, ks) <$ dkg; pkm.[o] <- kp; skm.[o] <- ks; }
      if (p \notin pkm) { (kp, ks) <$ dkg; pkm.[p] <- kp; skm.[p] <- ks; }
      dko <- oget pkm.[o];                  (* shared long-term keys (per party) *)
      dkp <- oget pkm.[p];
      (ekp, eks) <$ dkg;                    (* fresh per-session ephemeral *)
      (ssH, ctH) <$ enc dkp;                (* caller -> callee long-term *)
      (ssR, ctR) <$ enc dko;                (* callee -> caller long-term *)
      (ssE, ctE) <$ enc ekp;                (* callee -> caller ephemeral *)
      h <- transcript dko dkp ekp ctH ctR ctE i;
      k <- k_sess ssH ssR ssE h;
      sid <- nextid;
      sess.[sid] <- {| s_owner = o; s_peer = p; s_ekp = ekp; s_eks = eks;
                       s_ssH = ssH; s_ctH = ctH; s_ssR = ssR; s_ctR = ctR;
                       s_ssE = ssE; s_ctE = ctE; s_h = h; s_key = k |};
      nextid <- nextid + 1;
      return (sid, ekp, ctH, ctR, ctE);
    }

    proc corrupt(pid : int) : skey option = {
      var r;
      r <- None;
      if (pid \in pkm) {
        corr <- corr `|` fset1 pid;
        r <- Some (oget skm.[pid]);   (* the long-term secret key (decapsulation power) *)
      }
      return r;
    }

    proc revealEph(s : int) : key option = {
      var r;
      r <- None;
      if (s \in sess) {
        reph <- reph `|` fset1 s;
        r <- Some (oget sess.[s]).`s_ssE;
      }
      return r;
    }

    proc revealKey(s : int) : ckey option = {
      var r;
      r <- None;
      if (s \in sess) {
        rkey <- rkey `|` fset1 s;
        r <- Some (oget sess.[s]).`s_key;
      }
      return r;
    }

    proc test(s : int) : ckey option = {
      var r, u;
      r <- None;
      if (s \in sess /\ tsid = -1) {
        tsid <- s;
        u <$ dckey;
        r <- Some (rand ? u : (oget sess.[s]).`s_key);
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
    (* the adversary wins only on a FRESH test session (the eCK advantage). *)
    fr <- false;
    if (tsid <> -1) {
      td <- oget sess.[tsid];
      fr <- ms_fresh td.`s_owner td.`s_peer tsid corr reph rkey;
    }
    return b /\ fr;
  }
}.

(* fresh always leaves a surviving secret. *)
lemma ms_fresh_survivor (o p s : int) (corr reph rkey : int fset) :
  ms_fresh o p s corr reph rkey =>
  (s \notin reph) \/ (p \notin corr) \/ (o \notin corr).
proof. rewrite /ms_fresh; smt(). qed.

(* Non-vacuity: an honest run (no compromise) keeps every tested session fresh —
   the model is reachable, not a contradiction. *)
lemma ms_fresh_honest (o p s : int) : ms_fresh o p s fset0 fset0 fset0.
proof. by rewrite /ms_fresh; smt(in_fset0). qed.
