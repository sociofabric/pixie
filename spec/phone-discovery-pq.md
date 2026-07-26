# Phone-discovery — the post-quantum, enumeration frontier (WL2)

> **STATUS (mid-2026): the oblivious PQ eval (§9) SHIPPED.** Contact discovery no
> longer uses the ristretto OPRF at all — the sole discovery path is the **lattice
> oblivious verifiable OPRF** (`pixie-oprf`, Ring-LWR `F_s`; the ristretto
> `oprf.rs` and its C ABI are deleted). The client derives `presence_id = F_s(phone)`
> obliviously (server never sees the phone) and checks the server used its committed
> key; the directory is keyed by the re-keyed symmetric `presence_id`. So the
> harvest-now/decrypt-later wire residual §9 was written to close is **closed**.
> References below to "the ristretto blind" / "the interim keeps the ristretto OPRF"
> are the historical design record, not the current wire — see §8/§9 status notes.

*The design record for contact discovery under a post-quantum + everlasting-privacy
threat model. It supersedes an earlier ristretto255 PSI construction, now retired: that OPRF
has been **replaced** by the lattice oblivious eval, and the **stored**
directory, its harvest-resistance, and the privacy claims are rebuilt. This document
states the threat, the impossibility result that bounds what any construction can
achieve, the escape space, and the concrete construction we build.*

---

## 1. The threat (why v2 is not enough for 2035)

v2's `phone_id = SHA256(k·H2C(phone))` (ristretto OPRF, key `k`) has a **harvest-now,
decrypt-later** leak: `k` is an Edwards-curve scalar and the blind-evaluate transcript
`(B, E = k·B)` is a discrete-log relation. A 2035 CRQC runs Shor on recorded transcripts
→ recovers `k`. Because the E.164 space is low-entropy (~2^33 numbers), the attacker then
enumerates every number → `k·H2C(phone)` → `phone_id`, and **inverts the entire stored
directory back to phone numbers — the complete "which numbers use the app" map plus, if
the directory links `phone_id → account`, the identity/social graph — retroactively.**
This is the identical shape as KT's ECVRF (WL1), which we already replaced.

## 2. The impossibility (what NO construction can do)

> **Cold, one-sided contact discovery over a public, low-entropy identifier is
> enumeration-equivalent to its own honest functionality.**

Discovery is a correct function `F(n, S) → b = [n ∈ registered]` that delivers the
membership *bit* to any party that can name `n`. Over a public enumerable domain, naming
`n` is free and **unverifiable**: statistically, "I hold `n` because it's my friend" is
identical to "I guessed `n`" — there is no witness distinguishing them. So any correct
protocol is, to an adversary-who-is-a-legitimate-client, a full-domain membership oracle
`O(n) := b` evaluable on all ~2^33 numbers. The sharpest statement:

> The honest friend and the enumerator submit **statistically identical inputs** (a phone
> number, nothing else). Any mechanism's output is a function of its input, so it is
> identical for both. **You cannot blind the adversary without equally blinding the
> friend — enumeration-resistance and honest utility are the same parameter.**

No transcript-level tool touches this: OPRF, PIR, FHE, ORAM, ZK, PQ-sealing all bind the
*transcript* (who-sees-what during the computation, i.e. the server's view). The client
is *definitionally entitled to the output bit*, and the client is the adversary. (The
OPRF "one-more"/unpredictability assumption literally presupposes high-entropy inputs —
the premise phone numbers violate — so it is silent about enumeration by construction.)

**Searched and refuted** (each keeps one-sided semantics; none escapes without a cost
bound): differential-privacy/noisy membership (fresh noise → majority-vote over repeats;
frozen noise → recoverable directory — same knob is utility and resistance); PIR/keyword-
PIR (hides the query, *delivers* the answer); ORAM/structured-encryption (server-side
only, vacuous vs a client enumerator); k-anonymity/HIBP buckets (download the bucket →
the set); silent/push (only resists when it *becomes* reciprocal); batching (diff attack);
"all inboxes materialized" (an empty inbox ≡ a non-existent one — hides nothing; the leak
is in *which have messages* and *who reads*, not in inbox existence).

## 3. The escape triangle — relax exactly one axis

Enumeration-resistance requires breaking one premise; there is provably **no fourth
axis** (a defense needs a witness `w`, `Verify(n,w)=1`, bound to `n` and unsynthesizable
given `n`; over a public low-entropy domain the only such `w` is knowledge of `n`, unless
`w` lives on the counterparty or off the domain):

| Axis | Relaxation | Cost | In scope? |
|---|---|---|---|
| **Cost** | rate-limit / PoW the oracle by a Sybil-bounded credential | operational; doesn't make it *impossible*, just expensive | out (not a solution) |
| **Counterparty** | mutual/reciprocal: the answer depends on the *queried* party's private state (they hold you) | loses forward edges — can't find a stranger who saved your number one-way; fails the "met at a party, they haven't saved me" case | rejected for the phone path |
| **Entropy** | capability: discover by a ≥128-bit tag (QR / link / username-with-hidden-tag) off the 2^33 domain | abandons address-book auto-discovery; needs out-of-band tag exchange | the clean, complete escape — see §5 |

## 4. Irreducible vs avoidable — the harm decomposition

For the **phone path** we accept the one irreducible leak and eliminate everything above it:

- **Irreducible (Harm A):** the *presence bit* — "number N is registered" — and, under mass
  enumeration, the *set of registered numbers*. No phone-retaining construction removes it.
- **Avoidable (Harm B), which we close:**
  - `phone_id → account/identity/pubkey` linkage (the real damage: targeting a *named*
    person, mapping the graph).
  - **Harvest** (at-rest + wire): closed by a *symmetric* PRF — no discrete log for Shor.
  - **Quantum:** a symmetric key (or no key + high entropy) has nothing for Shor; size
    entropy for Grover (see §7).
  - **Enrollment linkage:** the server learns `phone → account` at registration unless it's
    ZK-unlinkable.
  - **Routing metadata:** re-links `phone_id → account` unless reads are ephemeral/anonymous.

## 5. The construction

### 5a. Phone path (harm-minimal — hits the theorem floor)

Four components, each closing a distinct surface (removing any one re-opens it):

1. **Symmetric oblivious `phone_id`.** `phone_id = PRF_sym(k_psi, phone)`, a symmetric
   committed-PRF (Poseidon2/KoalaBear), evaluated *obliviously* (VOLE-OPRF with ML-KEM
   base-OTs, or a 2PC of the existing Poseidon2 committed-PRF circuit) so the server never
   sees the phone. Symmetric ⇒ harvest-safe (nothing for Shor); oblivious ⇒ real-time
   private. **This shipped** (see the §9 status): the lattice oblivious verifiable OPRF is the
   live discovery path, so the server never sees the phone on the wire. *Interim history (WL2
   slice 1):* the first slice kept the (then-ristretto) blind for real-time and additionally
   stored `presence_id = Poseidon2(k_psi, phone_id)` at rest — closing the *at-rest* harvest
   surface (a Shor-recovered OPRF `k` could not invert the stored directory, because
   `presence_id` needs the independent symmetric `k_psi`); the oblivious eval then closed the
   wire too. `k_psi` remains as at-rest defense-in-depth: a **dedicated, independent** seed
   (`PHONE_PRESENCE_SEED`) — never the OPRF key, never the KT seed, never a discrete-log value;
   a fixed `gen_seeds` value on dev, a KMS secret in prod, kept separate from the DB,
   fail-closed at boot, and **designed threshold-shareable from day one** (§6).
2. **Identity-decoupled presence ledger of pseudonymous dead-drops.** The directory is a
   set of `phone_id → sealed dead-drop pointer`, **never `phone_id → account`.** Presence =
   "does `phone_id` have a dead-drop." Reaching someone = *write* a sealed X-Wing hello into
   their dead-drop; the recipient's identity/pubkey is revealed only inside that E2EE
   handshake, never stored server-side linked to the phone.
3. **ZK-unlinkable, cert-gated registration.** To insert `phone_id`, the registrant proves
   in zero knowledge *"`phone_id = PRF(k_psi, phone)` **and** I hold a valid
   `PhoneOwnershipCert(phone)`"* (reusing the committed-PRF + Merkle-membership STARK), so
   the server inserts `phone_id` **without learning which phone or which account.** This is
   the hardest, highest-value piece — it's where the `phone → account` link lives or dies.
4. **Ephemeral anonymous routing.** The dead-drop is pure-ephemeral; the recipient fetches
   it anonymously (no authed session that re-links `phone_id → account` via access pattern),
   and messaging never reuses the discovery pseudonym. Premium (compulsion-hardened) option:
   a **cover-traffic + PIR mailbox** (every inbox holds an indistinguishable blob, reads via
   PIR) so a static server dump reveals neither who's registered nor who's contacted (§6).

**Net:** leaks *exactly* the presence bit (and, under mass enumeration, the number-set),
and nothing above it — no identity, graph, persistent reachability, harvest, or quantum.

### 5b. Capability path (the enumeration-proof complement)

For the interactions that matter (the "we just met" moment), offer discovery by a ≥256-bit
capability: a random tag behind a QR code / `app.link` / username-with-hidden-tag. Directory
leaf = `H_PQ(tag)` (or `PRF(k, tag)`). Enumeration costs 2^256 (2^128 under Grover) — **no
bit, no set, no key, nothing to compel or Shor.** This is the *only* construction that beats
the floor; it handles the party case *better* (scan a code) and it's Signal's shape
(usernames/links for private discovery, phones as the convenient onramp). It does not make
the phone path better — it makes the raw phone number *optional* as the discoverable object.

## 6. Compulsion of the number-set (the one thing the phone path can't close alone)

The registered-*number* set stays enumerable online and disclosable under compulsion —
that's the irreducible bit aggregated. **Encryption/hashing cannot fix it for phones:**
an *unkeyed* hash (`SHA256`/PQ-hash) of a 2^33 number is a dictionary attack (invert in
CPU-hours; Grover makes it *easier*, 2^16.5); a *keyed* `PRF(k, phone)` is useless without
`k`, but **compulsion of the operator gets `k` too** (the operator must hold `k` to answer
queries; a warrant for the ledger is a warrant for the capability). To make a compelled
*dump* useless you must split the answering capability so **no single compellable party can
invert it**:

- **Threshold/distributed PRF (DPRF)** across *non-colluding* operators (jurisdiction /
  vendor / cloud diversity — the mechanism is MPC, the trust is realized by independence;
  "one company, three VMs" does **not** count). Compelled dump + `<t` shares = useless.
  Caveats: heavy; **does not stop online enumeration** (the live `t`-party service still
  answers). Must be **PQ-instantiated** (symmetric-PRF-via-MPC with lattice OTs, or a
  Legendre/lattice DPRF) — a DL-based threshold OPRF is *still Shor-broken*: distribution
  is orthogonal to quantum safety.
- **Cover-traffic + PIR mailbox** (§5a.4) hardens a *static dump* on the metadata side
  (uniform inboxes + oblivious reads) at ~10 TB+ padding + PIR-at-scale cost; a *live* tap
  still watches reads unless the PIR is strong.

## 7. Post-quantum instantiation rules

- **Entropy sizing (Grover):** 128-bit → ~2^64 quantum (out of reach in 2035); **256-bit →
  ~2^128 quantum (conservative)**. Use ≥256-bit capability tags.
- **The quantum weak point is never the entropy and never the "distribution" — it's the
  key, and only if it's discrete-log.** Use a PQ key (symmetric committed-PRF, or lattice/
  Legendre for a DPRF), or **no key + high entropy** (keyless PQ hash of a ≥256-bit tag,
  which has nothing to break and nothing to compel).
- The oblivious substrate's own base primitives (OT/VOLE) must be PQ (ML-KEM/lattice OT).

## 8. Status / residuals

### Shipped — slice 1 (symmetric at-rest re-key)

Every persistent phone-derived key across the backend is now stored as the symmetric
`presence_id = Poseidon2(k_psi, phone_id)`, not the wire `phone_id` verbatim:
- **identity-svc** `discovery_inboxes` + `kt_phone_versions` (the discovery directory).
- **phone-verify-svc** `phone_issuance` (the issuance/rate-limit ledger — the
  whole ever-registered-number set; it shared the same OPRF `phone_id`).

`k_psi` is a **dedicated, independent** symmetric seed (`PHONE_PRESENCE_SEED`), *not*
derived from the OPRF key or the KT seed — a fixed value from `gen_seeds` on dev, KMS in
prod. Both services **fail closed** if it is missing while the OPRF is active, so a real
stack can never silently persist raw `phone_id`s. The wire is unchanged (the client still
sends `phone_id`; the server re-keys internally). A 2035 Shor-recovery of the OPRF `k` no
longer inverts *any* at-rest set — permanent OR transient (the pending-queue label is
sealed too, see below) — it needs `k_psi`, which has no discrete log. The cutover wipes the
pre-re-key directory + KT log (pre-launch migrations `0015` / `0002`) so no orphaned
raw-keyed rows and no reset-version aZKS-label reuse survive.

### Confirmed residuals (adversarially verified)

- **Irreducible (accepted, Harm A):** mass-enumerable *number-set* + presence bit for the
  phone path. Only the capability path (§5b) or a non-colluding threshold DPRF (§6) touch
  it. If `k_psi` itself is compelled/compromised, `presence_id` is enumerable over the
  ~2^33 domain — the threshold-DPRF (§6) is exactly what removes that single point.
- **Transient pending-queue leak — CLOSED.** `kt_pending_entries.label_input` (the raw
  `phone_id ‖ version` a namespace-D publish queues until the epoch drain) is now SEALED
  at rest: `nonce ‖ (label ⊕ Poseidon2-keystream(k_pending, nonce))`, with `k_pending`
  derived from `k_psi` (env/KMS, not on the DB). A passive dump of the queue — even one
  caught mid-epoch or with a wedged scheduler — yields only ciphertext, and the
  `(inbox, xwing)` join to `discovery_inboxes` no longer reveals the phone. The aZKS label
  itself *must* stay `phone_id`-based (the client rebuilds it to resolve), so it is unsealed
  in-process only at the drain; there is now **no raw `phone_id` at rest anywhere** —
  permanent or transient. (Confidentiality-at-rest only; the server is trusted not to
  tamper its own queue, so no MAC.)
- **Wire eval (server-trust) — CLOSED.** Formerly: publish/lookup transmitted the raw
  `phone_id` and the OPRF evaluator saw the (ristretto-)blinded query, so a server actively
  logging its own PRF inputs could build a `phone → presence_id` map. The oblivious PQ eval
  (§9) removed this: the client derives `presence_id = F_s(phone)` via the lattice verifiable
  OPRF and transmits only that — the server never receives `phone` and never applies its key
  to a value it can tie to a phone (it only answers the blinded query it cannot invert). What
  remains is the *irreducible* enumeration bit above (the server holds `s`, so it can still
  enumerate the ~2^33 domain offline) — accepted Harm A, escaped only by §5b, not a wire leak.

### Build order

(1) symmetric-at-rest + identity-decoupled ledger **[SHIPPED — both services, incl. the
sealed pending queue; live-validated]**, (2) oblivious eval **[SHIPPED, §9 — the lattice
verifiable VOPRF is the sole discovery path; live-validated on an iOS-27 sim]**,
(3) ZK-unlinkable cert-gated registration **[unblocked — §9 shipped; the server never
receives the phone, so it never learns which phone or account a `presence_id` came from]**,
(4) ephemeral/anonymous routing
**[verified — the dead-drop read is unauthenticated/ephemeral, the reply-channel pubkey
reuse is a deliberate push-wake tradeoff, not a phone/graph leak]**, (5) capability tags
over the sealed handshake **[§5b/§9.5 — the only escape from Harm A; ships independently of
§9]**. `k_psi` is kept as a threshold-ready seam throughout.

## 9. The oblivious PQ eval — SHIPPED (construction)

> **This shipped.** What was "the remaining frontier" is now the live discovery path: the
> lattice verifiable oblivious OPRF (`pixie-oprf`). The server no longer builds a
> `phone → presence_id` map even by actively logging its own inputs — it receives only the
> blinded query and returns the eval; the client unblinds to `presence_id = F_s(phone)` and
> verifies the server used its committed key `Com(s)`. After slice 1 closed bulk/compelled
> harvest, this closed the last one — the eval itself. The construction below is the design
> record; §9.4 notes what actually shipped vs the two routes originally specced.

Formerly the one un-shipped phone-path component, and the only thing between the prior state
and a server that cannot build a `phone → presence_id` map *even by actively logging its own
inputs*.

### 9.1 The tension (why it is genuinely hard)

Obliviousness by algebraic blinding wants a **group-homomorphic** key (client blinds → server
applies the key → client unblinds) — i.e. a discrete-log key, which Shor recovers. PQ-safety
wants a **symmetric** key (Poseidon2) — which has no homomorphism to blind through. The two
pull in opposite directions; resolving them *is* a **post-quantum oblivious evaluation of a
symmetric PRF**. No algebraic shortcut exists — which is why the interim *kept* the ristretto
blind (oblivious-but-not-PQ, made moot at rest by slice 1) rather than pretending a cheap
symmetric OPRF exists. The shipped resolution (§9.4) is the lattice route: a Ring-LWR PRF
whose *near key-homomorphism* gives exactly the blinding hook a symmetric sponge lacks,
evaluated obliviously over ML-KEM OT — post-quantum AND oblivious, no discrete log.

### 9.2 Construction — 2PC of the Poseidon2 committed-PRF over a PQ-based OT

- **Parties / IO:** client input `phone` (private); server input `k_psi` (private); output to
  the client only `presence_id = Poseidon2(k_psi, phone)`; the server learns nothing.
- **Substrate:** a maliciously-secure OT-extension (SoftSpokenOT / hardened IKNP) whose **base
  OTs are ML-KEM-instantiated** (post-quantum), driving an authenticated-share arithmetic 2PC
  of the Poseidon2 permutation over KoalaBear. Poseidon2's fixed round structure + low
  multiplication count keeps the circuit bounded, and it is the *same* permutation
  `pixie-zk` already implements, so client and server share one definition.
- **Alternative:** a VOLE-OPRF (Wolverine/QuickSilver line) with the OPRF output re-committed
  to the directory format; identical PQ-base-OT requirement. Pick by benchmark once built.

### 9.3 Integration (and why it also unblocks component 3)

The oblivious eval **replaces** the ristretto OPRF + server-side re-key with a single round
that hands the client `presence_id` directly; the client then publishes / looks up by
`presence_id`, and the server never receives `phone` **or** `phone_id`. That simultaneously
delivers component 1's wire-obliviousness and unblocks component 3 (ZK-unlinkable
registration): once the server never sees the phone, "insert `presence_id` without learning
which phone or account" is immediate — no separate `k_psi`-in-the-witness ZK proof needed.

### 9.4 What shipped (and how the soundness risk was handled)

The concern here was that a from-scratch obliviousness build carries real soundness risk, and
shipping an *unsound* version would advertise an obliviousness guarantee it does not deliver —
worse than an honest residual. That gate was respected: rather than the raw semi-honest
2PC, what shipped is the **lattice-OPRF route** (`pixie-oprf`) hardened to a **verifiable**
OPRF — the server commits to its key (`Com(s)`), and the client's reply-proof check
(Route B round-2 NIZK, with a special-soundness extractor in the formal corpus) fails closed
if the server deviates from the committed key. The oblivious evaluation runs over the
ML-KEM-based OT substrate (`pixie-pqot` base OTs + `pixie-otext` extension) and a
BFV-OLE inner product; a sublinear verifier keeps the client check practical (~0.8 s at
M=4096). This is the "VOLE-OPRF / re-committed output" alternative sketched in §9.2, chosen
over the 2PC-of-Poseidon2 route by what was actually buildable-and-checkable. The formal
soundness work (EasyPQC / LB-VRF class) is the accompanying gate, not a blocker that kept it
un-shipped.

### 9.5 The complementary escape (§5b) — the remaining privacy frontier

With §9 shipped, the phone path is post-quantum and wire-oblivious; the one thing it still
does not beat is the *irreducible enumeration floor* (§4, Harm A). The capability path is the
only construction that does: it removes the phone as the discoverable object entirely
(≥256-bit tags, `H_PQ(tag)` directory, 2^256 enumeration — no oracle to be oblivious about,
no presence bit, nothing to Shor or compel). It needs none of §9, so it is the higher-leverage
*next* build for privacy — it changes the discoverable object rather than hardening the phone
path, and is a privacy upgrade beyond the accepted floor, not a PQ gap.
