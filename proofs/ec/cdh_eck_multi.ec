(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the multi-session hybrid STEP (frontier).                               *)
(*                                                                              *)
(* Multi-session forward secrecy follows from the single-session reduction by a   *)
(* hybrid over sessions (Hybrid.ec / IMDEA EUROCRYPT'15): replace the tested       *)
(* sessions' keys with random ONE AT A TIME; each adjacent hybrid differs in one   *)
(* session and reduces to the single-session core `forward_secrecy`.              *)
(*                                                                              *)
(* This file mechanizes the INDUCTIVE STEP on a two-session game: replacing one    *)
(* session's key with random, while the other runs honestly, is bounded by        *)
(* X-Wing IND-CCA + KDF-PRF via the single-session reduction. Iterating the step   *)
(* N times gives N-session forward secrecy <= N * (IND-CCA + KDF-PRF).            *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr.
require import Kem Cdh_proto Cdh_fs_cca Cdh_fs_full.

type sinfo = key * key * pkey * pkey * ciphertext * ciphertext * cid.
type view  = pkey * ciphertext * ckey.

(* A two-session adversary: sets up two sessions, then sees both session views
   (ephemeral pubkey, ct_E, session key) and distinguishes. *)
module type Adv2 = {
  proc setups() : sinfo * sinfo
  proc guess(v1 v2 : view) : bool
}.

(* Two-session key game, as explicit case procedures (session 2 laid out first so
   the reduction embedding session 2 aligns). run_FF: both keys real. run_FT:
   session 1 real, session 2 uniform — the adjacent hybrid this file bounds. *)
module G2 (A : Adv2) = {
  proc run_FF() : bool = {
    var s1, s2, ekp1, eks1, ssE1, ctE1, ekp2, eks2, ssE2, ctE2, h1, h2, k1, k2, b;
    (ekp2, eks2) <$ dkg; (ssE2, ctE2) <$ enc ekp2;
    (s1, s2) <@ A.setups();
    h2 <- transcript s2.`3 s2.`4 ekp2 s2.`5 s2.`6 ctE2 s2.`7;
    k2 <- k_sess s2.`1 s2.`2 ssE2 h2;
    (ekp1, eks1) <$ dkg; (ssE1, ctE1) <$ enc ekp1;
    h1 <- transcript s1.`3 s1.`4 ekp1 s1.`5 s1.`6 ctE1 s1.`7;
    k1 <- k_sess s1.`1 s1.`2 ssE1 h1;
    b <@ A.guess((ekp1, ctE1, k1), (ekp2, ctE2, k2));
    return b;
  }

  proc run_FT() : bool = {
    var s1, s2, ekp1, eks1, ssE1, ctE1, ekp2, eks2, ssE2, ctE2, h1, h2, k1, k2, b;
    (ekp2, eks2) <$ dkg; (ssE2, ctE2) <$ enc ekp2;
    (s1, s2) <@ A.setups();
    h2 <- transcript s2.`3 s2.`4 ekp2 s2.`5 s2.`6 ctE2 s2.`7;
    k2 <$ dsk;
    (ekp1, eks1) <$ dkg; (ssE1, ctE1) <$ enc ekp1;
    h1 <- transcript s1.`3 s1.`4 ekp1 s1.`5 s1.`6 ctE1 s1.`7;
    k1 <- k_sess s1.`1 s1.`2 ssE1 h1;
    b <@ A.guess((ekp1, ctE1, k1), (ekp2, ctE2, k2));
    return b;
  }
}.

(* Reduction for the session-2 hybrid step: embed session 2 in the single-session
   experiment, simulate session 1 honestly (real key). *)
module R2 (A : Adv2) : SKAdv = {
  var s1 : sinfo

  proc setup() : sinfo = {
    var s2;
    (s1, s2) <@ A.setups();
    return s2;
  }

  proc distinguish(ekp2 : pkey, ctE2 : ciphertext, k2 : ckey) : bool = {
    var ekp1, eks1, ssE1, ctE1, h1, k1, b;
    (ekp1, eks1) <$ dkg; (ssE1, ctE1) <$ enc ekp1;
    h1 <- transcript R2.s1.`3 R2.s1.`4 ekp1 R2.s1.`5 R2.s1.`6 ctE1 R2.s1.`7;
    k1 <- k_sess R2.s1.`1 R2.s1.`2 ssE1 h1;
    b <@ A.guess((ekp1, ctE1, k1), (ekp2, ctE2, k2));
    return b;
  }
}.

(* Session 2 real reproduces run_FF; session 2 uniform reproduces run_FT. *)
equiv step_real (A <: Adv2{-CCA_ROR, -PReal, -R2}) :
  SKExp(R2(A)).real ~ G2(A).run_FF : ={glob A} ==> ={res}.
proof. proc; inline *; wp; call (_: true); auto; call (_: true); auto=> />; smt(). qed.

equiv step_ideal (A <: Adv2{-CCA_ROR, -PReal, -R2}) :
  ExpRand(R2(A)).main ~ G2(A).run_FT : ={glob A} ==> ={res}.
proof. proc; inline *; wp; call (_: true); auto; call (_: true); auto=> />; smt(). qed.

(* THE HYBRID STEP: replacing session 2's key with uniform (session 1 honest) is
   bounded by the single-session forward-secrecy advantage — X-Wing IND-CCA plus
   KDF-PRF. Iterating over sessions gives N-session forward secrecy. *)
lemma hybrid_step &m (A <: Adv2{-CCA_ROR, -PReal, -R2}) :
  `| Pr[G2(A).run_FF() @ &m : res] - Pr[G2(A).run_FT() @ &m : res] |
  <= `| Pr[CCA_ROR(RedCCA(R2(A))).real() @ &m : res]
      - Pr[CCA_ROR(RedCCA(R2(A))).ideal() @ &m : res] |
   + `| Pr[PIND(Red2(R2(A))).real() @ &m : res]
      - Pr[PIND(Red2(R2(A))).ideal() @ &m : res] |.
proof.
have hr : Pr[SKExp(R2(A)).real() @ &m : res] = Pr[G2(A).run_FF() @ &m : res]
  by byequiv (step_real A).
have hi : Pr[ExpRand(R2(A)).main() @ &m : res] = Pr[G2(A).run_FT() @ &m : res]
  by byequiv (step_ideal A).
rewrite -hr -hi.
exact (forward_secrecy &m (R2(A))).
qed.
