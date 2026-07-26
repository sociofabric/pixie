(* SPDX-License-Identifier: Apache-2.0 *)
(* -------------------------------------------------------------------------- *)
(* voprf_round2_exact.ec — Route B (WS5 / RB-10): the chosen-`l_r` probe, closed *)
(* as a theorem rather than a metadata heuristic.                               *)
(*                                                                              *)
(* WHAT THIS REPLACES.  The design brief for this OPRF defended cheat #2         *)
(* — the chosen-`l_r` probe — with a *metadata-correlation heuristic*: PIR hides *)
(* the query and answer, so the server "has no usable oracle" to read the        *)
(* perturbed bit back out.  That is an argument about what an attacker can       *)
(* OBSERVE.  This file proves the observation-independent statement: under the   *)
(* Route-B clause there is no observable perturbation to begin with.  The only   *)
(* deviation an accepting server can induce in the client's output is a UNIFORM  *)
(* ADDITIVE CONSTANT, which carries zero information about the client's low      *)
(* byte.  A channel whose output is independent of the secret has zero capacity, *)
(* whatever the adversary can see.                                              *)
(*                                                                              *)
(* THE PROTOCOL (backend/pixie-oprf/src/round.rs:9-19, transcribed).             *)
(*   After the OLE the client holds `u`, the server holds `r`, `u - r = a_x·s`   *)
(*   (mod q = 2^16).  With `cu = (u + 128) mod q = 256·h_cu + l_cu` and          *)
(*   `r = 256·h_r + l_r`, the rounded output is                                  *)
(*       round_p(v) = (h_cu - h_r - [l_cu < l_r]) mod p,      p = 2^8.           *)
(*   The server sends `T[j] = (-h_r - [j < l_r]) mod p` (`build_table`), OT-      *)
(*   masked so the client opens exactly `T[l_cu]`, and outputs                   *)
(*   `(h_cu + T[l_cu]) mod p` (`combine_coeff`).                                 *)
(*                                                                              *)
(* THE CHEAT.  `T` is an independent server message.  A server keeping `h_r`      *)
(* honest but building the table with a chosen `l_r' <> l_r` shifts the output by *)
(* one exactly when `l_r <= l_cu < l_r'` — i.e. turns the output into a          *)
(* THRESHOLD COMPARISON on the victim's low byte, binary-searchable across        *)
(* sessions.  The threshold is the attacker's to choose, so the leak is adaptive. *)
(*                                                                              *)
(* THE CLAUSE AS BUILT (RB-4, backend/pixie-oprf/src/nizk.rs, verbatim):         *)
(*     256·h_r + l_r + t·carry = Σ_j (−1)^j·R[i+jN],     t = 2^16,               *)
(* one `DotZConstraint` per rounded coefficient, over the SAME committed `R` the  *)
(* E0 rows bind to the wire ciphertext.  `dotz` is a dot-product-over-ℤ prover     *)
(* (pixie-labrador/src/dotz.rs), so this is an identity over the INTEGERS, not a  *)
(* congruence — that is what makes the argument below work.                       *)
(*                                                                              *)
(* WHAT IS PROVED HERE (every lemma closes with `qed`; zero `admit`):             *)
(*   lo_pinned      the clause alone forces `l_r mod 256` — with NO range bound   *)
(*                  on any witness.  `l_r` is the probe's threshold, so this is   *)
(*                  the privacy-critical half and it is unconditional.            *)
(*   hi_pinned      `h_r mod 256` is forced ONLY with the one-sided bound         *)
(*                  `0 <= l_r < 256`.                                            *)
(*   hi_not_pinned  and that hypothesis is NECESSARY: an explicit second witness  *)
(*                  satisfying the clause and the shipped SIGNED ∞-norm bound,    *)
(*                  with a different `h_r mod 256`.                              *)
(*   output_shift   but an `h_r` deviation moves the output by a CONSTANT.        *)
(*   borrow_exact   the base-256 borrow identity the sketch rests on.             *)
(*   round_exact    the honest table computes exactly `round_p(v)` — Route B is   *)
(*                  output-preserving, so it is not a directory re-key (RB-2).    *)
(*   no_threshold_leak                                                           *)
(*                  THE THEOREM.  For any two witnesses satisfying the clause     *)
(*                  against the same committed fold, the two client outputs       *)
(*                  differ by a constant that does not depend on the client's     *)
(*                  share.  No accepting server can make the output a function of *)
(*                  `l_cu`; the chosen-`l_r` probe transmits zero bits.           *)
(*   output_unique  with the one-sided bound, the deviation is not merely         *)
(*                  uninformative but zero: the output is exactly `round_p(v)`.   *)
(*                                                                              *)
(* Note what the shipped loose bounds do and do not cost.  `h_r`/`l_r` carry only *)
(* one ∞-norm bound per PACKED ring element, enforced through an aggregate ℓ2     *)
(* check dominated by the `R` and carry blocks — they are not the tight per-      *)
(* coefficient gadgets the plan calls for.  `hi_not_pinned` shows that really     *)
(* does leave `h_r mod 256` free.  `no_threshold_leak` shows that freedom is      *)
(* confined to a constant offset: it corrupts the output (a correctness /         *)
(* availability matter) but leaks nothing.  The tight gadget is worth having;     *)
(* the privacy theorem does not depend on it.                                    *)
(*                                                                              *)
(* THE HYPOTHESIS THIS THEOREM NEEDS, AND HOW FAR IT IS DISCHARGED.              *)
(*   Every statement below quantifies over the table `htab (h %% p) (l %% p)`     *)
(*   built from the witness the PROOF binds.  Transferring the conclusion to the  *)
(*   wire needs the table the client opens to be that table.  Two separate        *)
(*   questions hide in that: WHEN the table is fixed, and WHAT it is fixed to.    *)
(*                                                                              *)
(*   WHEN — discharged (RB-5, built).  The masked tables are fully determined at  *)
(*   round 1, so the server now commits to them in `OprfChallenge::table_digest`, *)
(*   which is folded into the proof's statement digest                           *)
(*   (`packed_ole_stmt_digest`, domain `…:v2`), and `OprfClient::finish` refuses  *)
(*   any round-2 message whose tables miss that commitment.  The table is         *)
(*   therefore fixed before the client's OT columns reveal `l_cu`, and a proof    *)
(*   cannot be spliced onto a session that served different tables.  An ADAPTIVE  *)
(*   server — one choosing the threshold as a function of the victim's low byte,  *)
(*   which is the binary-search attack — is closed outright.  Regression:         *)
(*   `wire::tests::route_b_table_swap_rejects`.                                   *)
(*                                                                              *)
(*   WHAT — NOT discharged, and not cheaply dischargeable.  The commitment fixes  *)
(*   the table; it does not tie it to the proven `(h, l)`.  A server may commit,  *)
(*   in round 1 and blind to `l_cu`, to a table built from a different threshold.  *)
(*   That residual is NON-ADAPTIVE: the server must choose the threshold before   *)
(*   learning anything, and then still needs an out-of-band channel to observe    *)
(*   the perturbed output — which is where the canary belt (`batch.rs`) and the   *)
(*   oblivious PIR lookup remain the defence.                                     *)
(*                                                                              *)
(*   Two obstructions apply TO THIS PROTOCOL AS BUILT.  Neither is fundamental —  *)
(*   see the correction below, which supersedes an earlier version of this note.   *)
(*     (a) The client opens exactly ONE entry of a 256-entry table, and its only   *)
(*         round-2 inputs are the masked table and its own OT keys.  Neither       *)
(*         constrains the value, and checking `T[l_cu]` directly would need        *)
(*         `(h_r, l_r)` — the one-time pad.  So within this protocol a             *)
(*         single-entry deviation is undetectable by the client.                   *)
(*     (b) Making it unprovable within this protocol means the relation must cover *)
(*         the TRANSMITTED (masked) bytes, and the mask is `SHAKE(8 OT keys)` —    *)
(*         Route A, in-circuit hashing, rejected as categorically infeasible       *)
(*         (~4·10^8 constraints/session).  Replacing it with an arithmetic mask    *)
(*         does not work either: with additive masks the 256 public masked bytes   *)
(*         give 256 equations in the 16 unknown key-shares, and the table takes     *)
(*         only TWO distinct values, so the system is massively overdetermined and *)
(*         solves for `h_r` and `l_r`.  The hash mask is load-bearing for OT       *)
(*         hiding.                                                                 *)
(*                                                                              *)
(*   CORRECTION (2026-07-26).  An earlier revision of this note concluded from (a) *)
(*   that the deviation is "undetectable by the client whatever the protocol does" *)
(*   and that the defence therefore had to make it unprovable rather than          *)
(*   detectable.  That was too strong, and the literature disproves it.  Give the  *)
(*   client an INFORMATION-THEORETIC MAC on the table entries — a VOLE over        *)
(*   `Z_{2^k}` with the client holding the MAC key and the server the values and   *)
(*   tags (SPDZ2k, CRYPTO 2018; MozZ^{2^k}arella, ePrint 2022/819) — and have the  *)
(*   server prove in VOLE-ZK (QuickSilver, ePrint 2021/076) that the AUTHENTICATED *)
(*   table matches the M-SIS-committed `(h_r, l_r)`.  Then:                        *)
(*     - (a) dissolves: the client checks the opened entry against its MAC key,    *)
(*       never learning `(h_r, l_r)`; the ZK proof hides the pad while proving the *)
(*       relation.                                                                 *)
(*     - (b) dissolves: the MAC is checked AFTER unmasking, on the plaintext       *)
(*       value, so the mask never enters any relation and no hash is in-circuit.   *)
(*   Cost: entries grow from 1 byte to 1 + s/8, a VOLE setup, and a designated-    *)
(*   verifier proof (the client is the verifier, so succinctness is not needed).   *)
(*   Residual: the MAC check FAILS exactly when the client's `l_cu` hits a          *)
(*   corrupted slot, so the same one bit leaks through a selective ABORT — but     *)
(*   detectably, which under a one-strike policy bounds lifetime leakage at 1 bit. *)
(*                                                                              *)
(*   That reframes the target.  For a DETERMINISTIC OPRF over an ENUMERABLE input  *)
(*   domain — which `presence_id = F_s(phone)` is — no construction can make the   *)
(*   failure event independent of the input, because the adversary can re-evaluate *)
(*   any predicate offline against candidate inputs.  The achievable goal is not   *)
(*   "no leak" but "deviation is DETECTABLE, so leakage is one-shot and bounded".  *)
(*   Note this codebase already forces one-shot by construction: `PresenceIDCache` *)
(*   resolves each phone exactly once per install, so what is missing is detection, *)
(*   not prevention.                                                               *)
(*                                                                              *)
(* NOT IN SCOPE, deliberately: that the NIZK is sound (that is                    *)
(* `voprf_fs_qrom.ec`: special-soundness + M-SIS binding); that the ℤ-identity    *)
(* does not wrap the RNS modulus (∏primes ≈ 2^94, argued from the witness bounds, *)
(* untested for this triple); that `s` is honestly generated; the OT's own        *)
(* malicious-server surface.  This file is the ARITHMETIC layer: given the clause *)
(* holds over ℤ, what freedom is left in the client's output.                     *)
(* -------------------------------------------------------------------------- *)

require import AllCore IntDiv.

(* ==========================================================================
   Parameters.  p = 2^8 (output byte), q = 2^16 = p*p (share modulus),
   t = 2^16 = the fold modulus `1 << params.log_t` (nizk.rs:63, log_t = 16).
   ========================================================================== *)

op p : int = 256.
op q : int = 65536.
op t : int = 65536.

lemma pgt0 : 0 < p by rewrite /p.
lemma qgt0 : 0 < q by rewrite /q.
lemma q_pp : q = p * p by rewrite /q /p.
lemma t_q  : t = q by rewrite /t /q.

(* Byte split. *)
op hi (x : int) : int = x %/ p.
op lo (x : int) : int = x %% p.

(* Reducing `p*a + b` mod q keeps the low byte `b` and folds `a` mod p. *)
lemma split_mod_q (a b : int) :
      0 <= b < p => (p * a + b) %% q = (a %% p) * p + b.
proof.
move=> hb.
have hd : a = a %/ p * p + a %% p by apply divz_eq.
have ha : p * a + b = (a %/ p) * q + ((a %% p) * p + b).
  by rewrite q_pp {1}hd; ring.
have hlt : 0 <= (a %% p) * p + b < q by smt(modz_ge0 ltz_pmod pgt0 q_pp).
by rewrite ha modzMDl pmod_small.
qed.

lemma hi_mod_q (a b : int) :
      0 <= b < p => (p * a + b) %% q %/ p = a %% p.
proof.
move=> hb.
rewrite split_mod_q // divzMDl 1:/# pdiv_small 1:/#.
by rewrite addz0.
qed.

lemma lo_mod_q (a b : int) :
      0 <= b < p => (p * a + b) %% q %% p = b.
proof. by move=> hb; rewrite split_mod_q // modzMDl pmod_small 1:/#. qed.

(* ==========================================================================
   1. What the Route-B clause pins.

   `route_b_clause h l c f` is exactly nizk.rs:354-372: the byte-split identity
   against `f`, the committed fold `Σ_j (−1)^j·R[i+jN]`, over the integers.
   ========================================================================== *)

op route_b_clause (h l c f : int) : bool = p * h + l + t * c = f.

(* The threshold `l_r` is pinned mod 256 by the clause ALONE — no range bound on
   h, l or carry is needed.  Since the probe IS the choice of threshold, this is
   the privacy-critical half of Route B, and it is unconditional. *)
lemma lo_pinned (h l c f : int) :
      route_b_clause h l c f => l %% p = f %% p.
proof.
rewrite /route_b_clause => <-.
have -> : p * h + l + t * c = l + (h + p * c) * p by rewrite /t /p; ring.
by rewrite modzMDr.
qed.

(* `h_r` is pinned only if `l_r` is known to be a genuine byte. *)
lemma hi_pinned (h l c f : int) :
      0 <= l < p =>
      route_b_clause h l c f =>
      h %% p = (f %% q) %/ p /\ l = (f %% q) %% p.
proof.
move=> [hl0 hlp]; rewrite /route_b_clause => <-.
have -> : p * h + l + t * c = p * (h + c * p) + l by rewrite /t /p; ring.
rewrite (hi_mod_q (h + c * p) l) 1:/# (lo_mod_q (h + c * p) l) 1:/#.
by rewrite modzMDr.
qed.

(* And that hypothesis is NECESSARY, not decorative.  The shipped bound on the
   h_r / l_r blocks is a SIGNED ∞-norm (`|x| < 256`; pixie-labrador/src/dotz.rs
   samples `-bound..=bound`), not the one-sided `0 <= x < 256`.  Under the signed
   bound the witness is not unique: here are two, both satisfying the clause and
   both within the shipped bound, disagreeing on `h_r mod 256`.  This is
   acceptance vector B-e ("slack range gadget") exhibited concretely.

   The real enforcement is looser still — the `h_r`/`l_r` blocks carry one ∞-norm
   bound per PACKED ring element, checked through an aggregate ℓ2 test whose mass
   is dominated by the `R` and carry blocks — so the counterexample below is the
   CHARITABLE reading.  It does not matter for the privacy claim: `lo_pinned`
   needs no bound at all, so the probe stays closed however loose the range
   enforcement is.  What the slack costs is `h_r`, and `no_threshold_leak` bounds
   that to a constant offset. *)
lemma hi_not_pinned :
      exists (h1 l1 h2 l2 f : int),
        route_b_clause h1 l1 0 f /\ route_b_clause h2 l2 0 f /\
        `|h1| < p /\ `|l1| < p /\ `|h2| < p /\ `|l2| < p /\
        h1 %% p <> h2 %% p.
proof.
exists 0 255 1 (-1) 255.
by rewrite /route_b_clause /p /t /=.
qed.

(* ==========================================================================
   2. The base-256 borrow identity.
   ========================================================================== *)

lemma borrow_exact (x r : int) :
      0 <= x < q => 0 <= r < q =>
      (x - r) %% q %/ p = (hi x - hi r - (if lo x < lo r then 1 else 0)) %% p.
proof.
move=> [hx0 hxq] [hr0 hrq].
have hlx : 0 <= lo x < p by smt(modz_ge0 ltz_pmod pgt0).
have hlr : 0 <= lo r < p by smt(modz_ge0 ltz_pmod pgt0).
have hxd : x = hi x * p + lo x by rewrite /hi /lo; apply divz_eq.
have hrd : r = hi r * p + lo r by rewrite /hi /lo; apply divz_eq.
case: (lo r <= lo x) => hc.
+ have -> : x - r = p * (hi x - hi r) + (lo x - lo r) by smt().
  by rewrite hi_mod_q 1:/# /#.
+ have -> : x - r = p * (hi x - hi r - 1) + (lo x - lo r + p) by smt().
  by rewrite hi_mod_q 1:/# /#.
qed.

(* ==========================================================================
   3. The protocol maps, transcribed from round.rs.
   ========================================================================== *)

(* build_table (round.rs:87-92): T[j] = (-h - [j < l]) mod p. *)
op htab (h l j : int) : int = (- h - (if j < l then 1 else 0)) %% p.

(* round_p(v) — what the client must obtain. *)
op roundp (v : int) : int = (v + 128) %% q %/ p.

(* combine_coeff (round.rs:134-140): the client's output from share u, table T. *)
op combine (u : int) (T : int -> int) : int =
  ((u + 128) %% q %/ p + T ((u + 128) %% q %% p)) %% p.

(* The honest table computes exactly the rounding: Route B preserves the OPRF
   output, so shipping it is a protocol fork and not a directory re-key. *)
lemma round_exact (v r : int) :
      0 <= v < q => 0 <= r < q =>
      combine ((v + r) %% q) (htab (hi r) (lo r)) = roundp v.
proof.
move=> hv hr.
pose cu := ((v + r) %% q + 128) %% q.
have hcu : 0 <= cu < q by smt(modz_ge0 ltz_pmod qgt0).
have hcu' : cu = (v + r + 128) %% q.
  by rewrite /cu modzDml; congr; ring.
have hsub : (cu - r) %% q = (v + 128) %% q.
  by rewrite hcu' modzDml /#.
have hb : 0 <= (v + 128) %% q %/ p < p.
  by smt(divz_ge0 ltz_divLR modz_ge0 ltz_pmod pgt0 qgt0 q_pp).
rewrite /combine /htab /roundp -/cu modzDmr.
have hbe := borrow_exact cu r hcu hr.
rewrite hsub in hbe.
rewrite hbe /hi /lo.
by smt().
qed.

(* ==========================================================================
   4. THE THEOREM.
   ========================================================================== *)

(* An `h_r` deviation is a UNIFORM shift: it moves every table entry, hence the
   output, by the same constant — independently of which entry the client opens. *)
lemma table_shift (a b m j : int) :
      htab a m j = (htab b m j + (b - a)) %% p.
proof.
rewrite /htab modzDml.
have -> : - b - (if j < m then 1 else 0) + (b - a)
        = - a - (if j < m then 1 else 0) by ring.
done.
qed.

lemma output_shift (u a b m : int) :
      combine u (htab a m) = (combine u (htab b m) + (b - a)) %% p.
proof.
rewrite /combine (table_shift a b m) modzDmr modzDml.
by smt().
qed.

(* NO THRESHOLD LEAK — the statement that replaces the metadata heuristic.
   Take any two witnesses satisfying the Route-B clause against the same
   committed fold `f` (so: any two strategies whose proofs the client accepts).
   The two client outputs differ by `(h2 - h1) mod p`, a constant that does not
   mention the client's share `u`.  Hence no accepting server can make the
   client's output depend on `l_cu`, and the chosen-`l_r` probe — whose whole
   mechanism is making the output a threshold comparison on `l_cu` — transmits
   nothing.  The bound is information-theoretic: it holds against an UNBOUNDED
   server.  The only computational ingredient anywhere is the NIZK soundness
   that establishes the clause in the first place (voprf_fs_qrom.ec). *)
lemma no_threshold_leak (h1 l1 c1 h2 l2 c2 f u : int) :
      route_b_clause h1 l1 c1 f =>
      route_b_clause h2 l2 c2 f =>
      combine u (htab (h1 %% p) (l1 %% p))
        = (combine u (htab (h2 %% p) (l2 %% p)) + (h2 %% p - h1 %% p)) %% p.
proof.
move=> c1' c2'.
have hl : l1 %% p = l2 %% p by rewrite (lo_pinned h1 l1 c1 f) // (lo_pinned h2 l2 c2 f).
by rewrite hl; apply output_shift.
qed.

(* OUTPUT UNIQUENESS — with the one-sided range gadget the residual constant is
   itself zero, so the output is exactly the honest rounding for every share. *)
lemma output_unique (h l c f v r : int) :
      0 <= v < q => 0 <= r < q => 0 <= l < p =>
      r = f %% q =>
      route_b_clause h l c f =>
      combine ((v + r) %% q) (htab (h %% p) l) = roundp v.
proof.
move=> hv hr hl hrf cl.
have [e1 e2] := hi_pinned h l c f hl cl.
have -> : h %% p = hi r by rewrite e1 /hi hrf.
have -> : l = lo r by rewrite e2 /lo hrf.
by apply round_exact.
qed.
