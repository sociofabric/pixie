(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* Envelope v4 sender-MAC binding — COMPUTATIONAL (game-based) proof.            *)
(*                                                                              *)
(* The machine-checked computational counterpart to `sealed_sender_envelope.pv` *)
(* (which proves the same binding SYMBOLICALLY). PQ W1.1 replaced the inner      *)
(* Ed25519 `sender_signature` with `sender_mac = HMAC(k_chan, header)` under the *)
(* pairwise CHANNEL KEY (the CDH `k_session`, or the sibling key). This file     *)
(* proves, by reduction to the MAC's SUF-CMA game (mac.ec), the two properties   *)
(* that make v4 sound:                                                          *)
(*                                                                              *)
(*   (1) TAMPER-EVIDENCE — the recipient recomputes the header preimage from the *)
(*       RECEIVED routing fields; changing ANY field (to, cert_id, ttl, …)       *)
(*       yields a different preimage, so an accepted MAC forces every field to   *)
(*       equal what was authenticated OR is a fresh forgery (Bind, below).       *)
(*   (2) UNFORGEABILITY — making the recipient accept a header no channel-key    *)
(*       holder authenticated is a FRESH (message,tag) pair that verifies = a     *)
(*       break of SUF-CMA. Stated as an EXPLICIT reduction `Red` with            *)
(*       `Pr[EnvBind] = Pr[SUF_CMA o Red]` (byequiv; sim), so the bound is        *)
(*       mechanized, not merely cited.                                          *)
(*                                                                              *)
(* Post-quantum: HMAC is a standard-model SUF-CMA MAC (no random oracle), and    *)
(* the reduction is black-box + straight-line, so it lifts to QPT adversaries    *)
(* by the EasyPQC argument (see QPT-lifting.md). Deniability is UNAFFECTED — a    *)
(* MAC is symmetric, so either channel endpoint (indeed any device of either     *)
(* account) could have produced the tag; the tag is not a transferable proof.    *)
(* Machine-checked under EasyCrypt + Z3.                                         *)
(* -------------------------------------------------------------------------- *)
require import AllCore Distr FSet.
require Mac.

(* ---- Envelope routing fields (the v4 MAC scope) --------------------------- *)
(* version ‖ envelope_id ‖ to ‖ wake_class ‖ created_at ‖ ttl ‖ cert_id — the
   fields the recipient authenticates. Abstract types; only their (in)equality
   matters for binding. *)
type ver, eid, addr, wcl, u64t, cid.

(* The header preimage: the flat, domain-tagged byte concatenation the sender
   MACs. It is an INJECTIVE encoding of the routing fields (the impl uses a
   fixed-width, length-tagged concat under the "pixie:envelope-mac:v4"
   domain tag — genuinely collision-free by construction, exactly like
   `transcript_inj` in cdh_auth_inj.ec). *)
type ehdr.
op enc_hdr : ver -> eid -> addr -> wcl -> u64t -> u64t -> cid -> ehdr.

axiom enc_hdr_inj v1 e1 a1 w1 c1 l1 i1 v2 e2 a2 w2 c2 l2 i2 :
  enc_hdr v1 e1 a1 w1 c1 l1 i1 = enc_hdr v2 e2 a2 w2 c2 l2 i2 =>
  (v1, e1, a1, w1, c1, l1, i1) = (v2, e2, a2, w2, c2, l2, i2).

(* The MAC theory instantiated at the envelope header message type. *)
clone import Mac as M with type msg <- ehdr.

(* ========================================================================== *)
(* (0) COMPLETENESS — an honestly MAC'd envelope verifies.                      *)
(* ========================================================================== *)
lemma env_mac_verifies k v e a w c l i :
  M.verify k (enc_hdr v e a w c l i) (M.mac k (enc_hdr v e a w c l i)).
proof. by rewrite M.verify_mac. qed.

(* ========================================================================== *)
(* (1) TAMPER-EVIDENCE (determinism half) — if a tag that equals the HONEST tag *)
(* on fields (v,e,a,w,c,l,i) is accepted on RECEIVED fields (v',…), then either  *)
(* every field matches, or the two distinct headers MAC-collide (which the       *)
(* Bind game below charges to SUF-CMA). Concretely: acceptance of the honest tag *)
(* on different fields forces a preimage collision.                             *)
(* ========================================================================== *)
lemma env_accept_forces_fields
  k (v1 v2 : ver) (e1 e2 : eid) (a1 a2 : addr) (w1 w2 : wcl)
  (c1 c2 l1 l2 : u64t) (i1 i2 : cid) :
  M.verify k (enc_hdr v2 e2 a2 w2 c2 l2 i2) (M.mac k (enc_hdr v1 e1 a1 w1 c1 l1 i1)) =>
  M.mac k (enc_hdr v2 e2 a2 w2 c2 l2 i2) = M.mac k (enc_hdr v1 e1 a1 w1 c1 l1 i1).
proof. by rewrite M.verify_unique => ->. qed.

(* No SECOND accepting tag for a fixed key + header (designated-verifier
   determinism — the tag is a function of (key,header)). *)
lemma env_unique_accepting_tag k h (t1 t2 : M.tag) :
  M.verify k h t1 => M.verify k h t2 => t1 = t2.
proof. by rewrite !M.verify_unique => -> ->. qed.

(* ========================================================================== *)
(* (2) UNFORGEABILITY — an explicit reduction to SUF-CMA.                        *)
(*                                                                              *)
(* EnvBind: the network adversary sees honest sender MACs (the `send` oracle IS  *)
(* the SUF-CMA mac oracle — the honest sender producing `sender_mac` on the      *)
(* envelopes it emits) and wins by getting the recipient to ACCEPT an (h,t) it   *)
(* never honestly emitted — a forged OR tampered envelope. This is exactly the   *)
(* SUF-CMA experiment at msg = ehdr, so `Red` is the identity forwarder and the  *)
(* advantages are EQUAL.                                                         *)
(* ========================================================================== *)

module type EnvAdv (O : M.SUFCMA_Oracle) = {
  proc forge() : ehdr * M.tag { O.mac }
}.

(* The envelope-binding experiment: honest channel key; adversary queries the
   honest sender's MAC (`send`) and wins on a fresh accepted (header,tag). *)
module EnvBind (A : EnvAdv) = {
  var k  : M.mkey
  var qs : (ehdr * M.tag) fset

  module O : M.SUFCMA_Oracle = {
    proc mac(h : ehdr) : M.tag = {
      var t;
      t  <- M.mac k h;
      qs <- qs `|` fset1 (h, t);
      return t;
    }
  }

  proc main() : bool = {
    var h, t;
    k  <$ M.dmkey;
    qs <- fset0;
    (h, t) <@ A(O).forge();
    return M.verify k h t /\ ! mem qs (h, t);
  }
}.

(* The reduction: forward the SUF-CMA oracle straight through. An EnvAdv IS a
   SUFCMA_Adv (same oracle interface, same win), so Red is the identity
   forwarder — the oracle is a MODULE parameter, exactly as SUFCMA_Adv expects. *)
module Red (A : EnvAdv) (O : M.SUFCMA_Oracle) = {
  proc forge() : ehdr * M.tag = {
    var r;
    r <@ A(O).forge();
    return r;
  }
}.

(* THE THEOREM: envelope-binding advantage EQUALS SUF-CMA advantage of the
   reduction — an accepted forged/tampered envelope is a fresh MAC forgery, and
   vice versa. Both games sample the key, run A against the same MAC oracle,
   and accept on the same fresh-verifying condition, so they are equal by a
   straight-line `sim`. *)
lemma envelope_binding_reduces_to_sufcma (A <: EnvAdv {-EnvBind, -M.SUF_CMA}) &m :
  Pr[EnvBind(A).main() @ &m : res] = Pr[M.SUF_CMA(Red(A)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
(* Both experiments: sample k, init qs, run A against an oracle that appends
   (h, mac k h); accept on verify /\ ! mem qs. The oracle bodies and the win
   condition coincide field-for-field. *)
wp.
call (: ={qs}(EnvBind, M.SUF_CMA) /\ EnvBind.k{1} = M.SUF_CMA.k{2}).
+ proc; auto.
auto.
qed.

(* Corollary — the headline v4 property, in words the gate can cite:
   for ANY (quantum, per QPT-lifting.md) network adversary the chance of an
   accepted envelope the honest sender never authenticated is at most the
   SUF-CMA advantage of the (black-box, straight-line) reduction. Tamper-
   evidence (env_accept_forces_fields + enc_hdr_inj) is the special case where
   the "forged" header is a single-field mutation of an honest one. *)
lemma envelope_binding_bound (A <: EnvAdv {-EnvBind, -M.SUF_CMA}) &m :
  Pr[EnvBind(A).main() @ &m : res] <= Pr[M.SUF_CMA(Red(A)).main() @ &m : res].
proof. by rewrite (envelope_binding_reduces_to_sufcma A &m). qed.
