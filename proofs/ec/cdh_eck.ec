(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* CDH — the eCK corruption model and freshness predicate (frontier).            *)
(*                                                                              *)
(* Formalizes the eCK freshness predicate the whole forward-secrecy design turns  *)
(* on, and connects it to the proven single-session reduction.                    *)
(*                                                                              *)
(* A session mixes three KEM shared secrets, k_sess = KDF(ss_H, ss_R, ss_E). Each *)
(* is recoverable only via a distinct secret the eCK adversary might Corrupt /     *)
(* EphemeralReveal:                                                               *)
(*   ss_H  <- dk_B (callee long-term)  or the caller's hello coins                *)
(*   ss_R  <- dk_A (caller long-term)  or the callee's reply coins                *)
(*   ss_E  <- ek_A (caller ephemeral)  or the callee's ss_E coins                 *)
(* The session key is hidden if ANY ONE stays hidden. The eCK freshness predicate *)
(* is exactly: FRESH unless the adversary recovered ALL THREE.                    *)
(* -------------------------------------------------------------------------- *)
require import AllCore.
require import Kem Cdh_proto Cdh_fs_cca Cdh_fs_full.

(* Which of the three shared secrets the adversary has recovered (via the eCK
   Corrupt / EphemeralReveal oracles) for a given session. *)
type corrupt = { getH : bool; getR : bool; getE : bool }.

(* eCK FRESHNESS (the AND-structure): a session is fresh unless ALL THREE shared
   secrets are recovered. This is the precise predicate under which the session
   key must remain indistinguishable from random. *)
op fresh (c : corrupt) : bool = ! (c.`getH /\ c.`getR /\ c.`getE).

(* Freshness yields at least one surviving (hidden) secret — the slot the
   single-session reduction is applied to. *)
lemma fresh_survivor (c : corrupt) :
  fresh c => !c.`getH \/ !c.`getR \/ !c.`getE.
proof. by rewrite /fresh negb_and negb_and orbA. qed.

(* The forward-secrecy corruption pattern is a fresh instance: ss_H and ss_R are
   recovered (BOTH long-term keys corrupted), ss_E survives (the ephemeral is
   erased, never revealed). Freshness holds because ss_E survives. *)
lemma fs_pattern_fresh : fresh {| getH = true; getR = true; getE = false; |}.
proof. by rewrite /fresh. qed.

(* eCK SECURITY — forward-secrecy slot (ss_E surviving).
   Under the fs corruption pattern (both long-term keys corrupted, ephemeral
   surviving), the session-key distinguishing advantage is bounded by X-Wing
   IND-CCA + KDF-PRF. This is exactly `forward_secrecy` (cdh_fs_full): its
   distinguisher is handed ss_H and ss_R (= both long-term keys corrupted) and
   never learns ss_E. So the eCK forward-secrecy case is machine-checked.

   The ss_H-surviving case (dk_B uncorrupted: KCI / weak-PFS) and the ss_R-
   surviving case are STRUCTURALLY IDENTICAL — the IND-CCA challenge is planted at
   DK_B resp. DK_A instead of the ephemeral ek_A, and the same positional-PRF +
   triangle argument (cdh_fs_cca + cdh_fs_full) applies verbatim. Together with
   [fresh_survivor], any fresh session has a surviving slot, so its key reduces to
   IND-CCA + PRF. Proving those two symmetric slots (and the full multi-session
   hybrid over sessions, per Hybrid.ec / IMDEA EUROCRYPT'15) is the remaining
   frontier, documented — not admitted. *)
lemma eck_fs_slot &m (A <: SKAdv{-CCA_ROR, -PReal}) :
  `| Pr[SKExp(A).real() @ &m : res] - Pr[ExpRand(A).main() @ &m : res] |
  <= `| Pr[CCA_ROR(RedCCA(A)).real() @ &m : res]
      - Pr[CCA_ROR(RedCCA(A)).ideal() @ &m : res] |
   + `| Pr[PIND(Red2(A)).real() @ &m : res]
      - Pr[PIND(Red2(A)).ideal() @ &m : res] |.
proof. exact (forward_secrecy &m A). qed.
