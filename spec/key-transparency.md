# Key Transparency (KT) v1 — Pixie

> **Status: specified and shipping.** The design follows the CONIKS /
> SEEMless family (CONIKS 2014/1004, SEEMless 2018/607, Parakeet 2023/081,
> RZKS 2022/1264, IETF KeyTrans, RFC 9381 ECVRF) rather than inventing a
> directory, and the append-only zero-knowledge set is Meta's audited
> [`akd`](https://github.com/facebook/akd) rather than a hand-rolled one.
>
> That choice is load-bearing enough to state plainly: there is no vetted Swift
> ECVRF, and an aZKS verifier is large and security-critical, so hand-rolling
> either would have traded a reviewed implementation for an unreviewed one. The
> client carries lookup, key-history and VRF verification; append-only and
> consistency verification are an auditor-side concern, which is the standard
> key-transparency trust split. Hashing is Blake3 via akd's configuration; where
> the text below sketches a SHA-256 leaf commitment, akd's scheme supersedes it.

## Why (what KT adds, and the residual it closes)

CDH v1 (`protocol/deniable-handshake.md`) proves the peer **controls the directory-resolved
discovery key** — but its named residual is **directory substitution**: if identity-svc returns
an *attacker's* `discovery_xwing_pubkey` for `phone_id(Bob)`, Alice seals to the attacker, who
genuinely controls its own key, so CDH "succeeds" against the MITM. CDH never questions where the
key came from. **KT is the complementary defense: even with a poisoned directory, the victim
detects it** — and it upgrades the current §5 "2b safety-number-changed" *warning* (detectable
only if a human compares out-of-band) to a **transparency proof** checked automatically.

## The invariant problem (why the naive design is forbidden)

An earlier design sketch proposed "an append-only log of `phone_id → pubkey` bindings."
Taken literally that **reintroduces exactly the §5 linkage we forbid** — a clear, *append-only,
publicly-downloadable* `phone_id → pubkey` map is a permanent offline-enumerable dump (worse than
today's transient online lookup). KT must give both CONIKS privacy properties:
**(a)** hide the *set* of identities in the tree; **(b)** hide the `id → key` mapping from anyone
not told the id. A plain hash label `H(phone_id)` gives neither (phone space is enumerable →
whole tree scrapeable). **Every serious KT uses a server-keyed VRF as the label** so positions
are not offline-derivable and each lookup is an online, rate-limitable, proof-carrying oracle.

**`phone_id = VOPRF_k(phone)` is the VRF *input*, not the label.** It is client-derivable (anyone
who runs the discovery PSI against a number), and the VOPRF is oblivious/DLEQ-shaped (wrong proof
object). Feed it into a **separate** server-keyed ECVRF with key `k_KT ≠ k`.

## 1. Construction

**SEEMless-family append-only zero-knowledge set (aZKS)** — a VRF-labeled Merkle prefix trie with
cryptographic append-only + non-membership proofs — operated in the **CONIKS trust model**
(each owner self-monitors its own binding; signed tree heads gossiped for non-equivocation).
Preferred engine: **Meta's `akd`** (github.com/facebook/akd, NCC-audited 2023) server-side, with
its lean verifier **`akd_client`** bound into iOS over the existing `pixie-mobile-ffi`
XCFramework. **Do not hand-roll**: there is no vetted Swift ECVRF (CryptoKit exposes none; the
blocker is constant-time hash-to-curve / Elligator2), and an aZKS verifier is large and
security-critical. This is the same "vendor vetted crypto over the FFI" decision as libsignal.
(Fallback if `akd_client` won't build for the FFI targets: a thin vendored ECVRF-verify crate +
an in-house RFC-6962 log-tree verifier — §7.)

## 2. Label / value — TWO namespaces

**Namespace `D` — discovery-key transparency (v1, ship this):**
- **Label input:** `phone_id ‖ u32(version)` (`version` = monotonic per-`phone_id` republish
  counter; `latest`/`previous` markers so a lookup proves "current version").
- **Tree position:** `ECVRF_prove(k_KT, "pixie:kt-D:v1" ‖ phone_id ‖ version) → (β, π)`;
  position derived from `β` (VRF output), proof `π` returned on lookup.
- **Leaf value (stored):** a **hiding commitment**
  `SHA-256("pixie:kt-leaf:v1" ‖ opening ‖ discovery_xwing_pubkey ‖ discovery_inbox ‖ u32(version))`,
  `opening = HKDF(β, "opening")`. The tree leaks nothing about the key even on path disclosure.
- **Why `phone_id` indexing is SAFE here:** identity-svc's `discovery_inboxes` (migration 0012)
  **already stores** `phone_id → (discovery_inbox, discovery_xwing_pubkey)`. KT commits to *that
  same pair and nothing else* → **zero new linkage**. It never binds `phone_id` to the account
  identity/messaging keys, `accountSigningPubkey`, or `user_id_hash`. The server-keyed VRF keeps
  it **no worse than the directory today** (already a PSI-gated online oracle).

**Namespace `I` — identity-key transparency + clone detection (v1.1 — IN IMPLEMENTATION 2026-07-11).**
Extends transparency from the *discovery* key (namespace D) to the *account identity root* (the
§14 account signing keys) + the device roster, so an unauthorized device/key insertion (a clone)
is **owner-self-detectable**.
- **`account_kt_handle` = a random 32-byte value the account mints at creation** (NOT
  `SHA-256(accountSigningPubkey)` — that would change on rotation and break history continuity /
  self-monitoring). Persisted + **sibling-replicated** exactly like the account signing key (§13/§14),
  and **carried in the handshake card** so a contact who received your card can look you up.
  **Stable across key rotations** (it's the identity, decoupled from the keys it commits).
- **Label input:** `"I" ‖ account_kt_handle ‖ u32(version)` (namespace-prefixed so D and I share one
  aZKS without collision; `version` = monotonic per-handle republish counter).
- **Leaf value (akd commitment):** commits `(accountSigningPubkey, accountSigningMldsaPubkey,
  roster_digest)` where `roster_digest` = the `peerDevices` Merkle root already computed for §13 sync
  (reuse `StateHash`). A new device or a rotated signing key → new `roster_digest`/keys → a new
  version → the owner's self-monitor flags it if unauthored.
- **Publish (the one genuinely NEW auth surface):** namespace D piggybacks the existing
  cert-gated discovery directory; the account keys have **no existing server directory**, so the
  account publishes its own I-entry via a new endpoint **`POST /v1/kt/publish-identity`**,
  authorized by a **hybrid Ed25519+ML-DSA-65 signature under the account's OWN `accountSigningKey`**
  (verify-both, fail-closed) over a canonical `(account_kt_handle, accountSigningPubkey,
  accountMldsaPubkey, roster_digest, version)` preimage. Only the account (holder of the account
  signing key) can publish/advance its own I-entry. Published at onboarding + on any account-key
  rotation or roster change.
- **Invariant (preserved):** NO phone is involved in namespace I → **no `phone → account` and no
  `phone → identity-key` linkage** is created. The server now holds VRF-blinded, hiding-commitment
  account-key entries keyed by a **non-enumerable** handle — a documented, acceptable tradeoff
  (the account signing pubkey is already shared in cards; the commitment + server-keyed VRF stop
  third-party enumeration; the handle can't be joined to a phone or a message graph). At-rest audit
  stays free of phone↔account.
- **Client composition — upgrades the §14 account-key TOFU:** when a contact pins a peer's account
  signing keys from the handshake card (§14), it ALSO verifies **namespace-I inclusion** (the card's
  `(accountSigningPubkey, handle)` must be in a legitimately-signed KT root) → fail-closed on a
  substituted identity root, same discipline as the namespace-D resolve-gate. **Self-monitor**
  extends to walk the device's OWN `account_kt_handle` history each epoch and assert every version's
  committed `(keys, roster_digest)` was self-authored → **clone / unauthorized-device-insertion
  detection** ("the authentication frontier neither Signal nor iMessage ships end-to-end").

**Namespace `K` — the OPRF key set (rate-limit-token issuing keys, SHIPPED).** Closes the last
gap in token anti-tagging (ARCHITECTURE §11). A token carries its issuing `key_id` in CLEARTEXT and
relay-svc reads it on every message, so a per-user OPRF key is a per-user tag the relay can bucket
on. credential-svc publishes the full live key list and the client refuses an unlisted key — but
nothing stopped it serving a *different* short list to each client. Committing the set here does.
- **Label input:** `"K" ‖ u32(version)` — 5 bytes, so it is length-disjoint from D (36) and I (37)
  and the three share one aZKS. There is exactly **one logical K row**: the key set is a single
  global object and `version` counts key-set generations (a rotation, an added purpose).
- **Leaf value:** `"pixie:kt-K-leaf:v1" ‖ key_set_digest`, where the digest is
  `pixie_proto::oprf_key_set::key_set_digest` — SHA-256 over a canonical, key_id-sorted,
  length-prefixed encoding of `(key_id, purpose, commitments)` for every live key. The digest is
  PUBLIC (every client fetches the list and recomputes it), so unlike I there is nothing to
  pre-commit client-side; the server commits the plaintext leaf like D.
- **Version binding is load-bearing.** K's label id-part is the constant byte `"K"`, so *every*
  generation lives under one directory id and only `version` separates them. `kt_verify_resolve`
  therefore compares the version in the queried label against the bundle's server-supplied
  `proof.version` and rejects a mismatch. It also rejects a version at or above the KoalaBear prime:
  the STARK binds `Val::new(version)`, so `v` and `v + p` are the same public value, and the K leaf
  (`tag ‖ digest`) is the one leaf shape that does not carry the version in its plaintext to catch
  it downstream. Without that check a proof for generation *M* satisfies a
  lookup for generation *N*: an operator publishes several honest-looking generations, hands a
  different one to each client, every client verifies, the tree never forks, and the gossip in §5
  sees nothing — i.e. the property this namespace exists for would not hold at all. (The same check
  also stops a D/I resolve being rolled back to a superseded version.)
- **Client keeps a monotonic floor.** The highest K version a device has verified is persisted; a
  lower one is treated as EVIDENCE, not staleness. Otherwise a server pins a victim at an old
  generation simply by declining one lookup.
- **Inclusion alone is NOT the property — `v+1` must be ABSENT.** Verifying that the served list is
  committed at version *v* proves only that *v* was published at some point. An operator can publish
  several perfectly honest generations and hand a different one to each cohort: every client
  verifies, no root forks, and the §5 gossip sees nothing. The floor does not help — it stops one
  device being walked backwards over time, not two devices being pinned to different generations.
  So the client additionally requires a **non-inclusion proof for `v+1` under the SAME signed root**
  (`POST /v1/kt/absence`, verified by `kt_verify_absent`). Under one root, `v+1` either exists or it
  does not, so every client that checks this agrees on which generation is latest — and splitting
  cohorts now requires showing them *different roots*, i.e. a fork, which is exactly what the STH
  chain and the cross-user gossip are built to catch. Constant size, unlike a full history proof
  whose cost grows with the version count.
- **Publish:** `POST /v1/kt/publish-key-set`, internal-token gated — and **fail-closed when no token
  is configured**, since this appends to the log. It is called by credential-svc at boot and on every
  rotation. The gate is not what carries the property; the CLIENT check is: it recomputes the digest
  of the list it was served and requires it to match the value committed at the version the server
  advertises alongside that list. A stolen internal token can append a bogus version (a denial of
  service — clients fail closed on the mismatch), not hand different users different keys. Idempotent
  on an unchanged digest, and **self-healing on that path only**: a version recorded in
  `kt_key_set_versions` but present in neither the tree nor the pending queue is re-queued. The
  "pending" state matters — checking only tree-membership right after staging fires on every healthy
  publish, double-stages the leaf, and inflates the signed `tree_size` past the distinct-leaf count.
- **Serve only what the log can prove.** credential-svc serves the last key set that is committed
  *and* folded, together with its K version, and gates issuance on it too. The live set changes the
  moment a key is minted or crosses `expires_at`, while the committed digest only moves when an epoch
  is cut, so serving the live set makes every client recompute a digest the log does not hold — a
  hard `.mismatch`, i.e. a fleet-wide fail-closed mint outage on every rotation and twice a day at
  expiry, against a completely honest server. Same rule as `discovery_published` (§4), same reason.
- **Why this is enough:** the log holds one value per version and serves it to everyone, and the
  existing cross-user STH gossip (§5) already detects a forked root. So equivocating on the key set
  requires equivocating on the whole tree. **No new wire field** — the gossip was already shipped.
- **Client verdicts** follow the resolve gate's discipline: refuse on EVIDENCE — the log commits a
  different set, the server walked us below our floor, or the STH itself is `compromised` (bad root
  signature, epoch rollback, same-epoch fork) — and degrade on UNAVAILABILITY (unreachable / nothing
  published / epoch lag). Refusing on unavailability would let a KT outage stop all messaging, since
  no tokens means no sends. Note `compromised` belongs on the REFUSE side: it is the strongest
  evidence the system can produce, and a blanket catch that folded it into "unavailable" meant the
  client minted tokens under a tailored key set precisely when it had proof the log was forked.
- **The verifier is not optional.** Every mint path passes it as a required argument. It was briefly
  an optional with a `nil` default, and the approve-on-device sign-in mint — a pre-session mint on a
  brand-new device, the single best moment to tag someone — shipped without it and without so much as
  a log line.

## 3. Epoch, roots, proofs

- **Heartbeat.** An epoch is cut on the hourly tick even with nothing pending, whenever the newest
  signed head is older than `KT_HEARTBEAT_SECS` (1h). An empty cut is a valid append-only no-op —
  the root does not move and existing proofs keep verifying — and it exists so the log keeps
  BEATING while idle. Without it a quiet directory and a directory that has stopped advancing *your*
  view are the same observation: an old-but-validly-signed head. The client bounds head age
  (`maxSTHAge`, 3 beats of headroom; `sthClockSkewTolerance` for a lagging device clock) and treats
  a stale head as UNAVAILABLE — never as evidence, because an honest log that is simply down looks
  identical, and refusing would stop all messaging. What the bound buys is that a stale root can no
  longer come back `.verified`. This matters most for namespace K: under a root old enough, an
  obsolete key-set generation genuinely *was* the latest, so the "prove `v+1` absent" check is
  satisfied HONESTLY and the tailored-generation attack reduces to a freeze. `timestamp` is covered
  by the STH signature, so it cannot be back-dated without the KT root key.
  RESIDUAL: a freeze shorter than `maxSTHAge` is still undetectable client-side; closing that needs
  the cross-user half — gossip already carries `{epoch, sth_hash}`, but `ingestGossip` currently
  ignores any epoch other than the one it trusts, so a peer who has moved on tells a frozen client
  nothing. Treating `epoch > trusted.epoch` as evidence after a grace window is the next step and
  needs no wire change.
- **Epoch = hourly** batch publish (our write rate is tiny; bounds "poison undetected" to ≤1 epoch
  for a monitoring victim). Configurable. A publish also **nudges** the scheduler
  (`KT_EPOCH_DEBOUNCE_SECS`, default 2s) so a registration folds in seconds — see the
  serve-only-what-is-proven rule in §4, which is what makes a short cadence safe.
- **Signed Tree Head (STH):** `{epoch:u64, root:32, prev_sth_hash:32, timestamp, tree_size}`,
  **hybrid Ed25519 + ML-DSA-65** (§4E: dual-signed, verify-both, fail-closed) under the reserved
  **KT-log root key** — pinned in the app like the phone-verify/credential keys (fixed dev seed so
  it can't drift; see the `dev_phone_verify_key_pin` discipline). STHs chain via `prev_sth_hash`.
- **Proof objects** (aZKS standard): **`LookupProof`** (VRF proof + trie membership path to the
  committed latest-version leaf + commitment opening); **`HistoryProof`** (ordered versions for
  *your own* label — self-monitoring); **`AppendOnlyProof`** (between two STHs, proves the
  dictionary only grew).

## 4. identity-svc: store + serve

- **Stores:** the aZKS trie state, the VRF key `k_KT` (KMS/HSM custody like the OPRF key), the
  KT-root signing key (offline/HSM — signs once/epoch), the STH history.
- **Ingest hook = the EXISTING gate.** `publish_discovery_inbox` already requires the pinned-key-
  verified `PhoneOwnershipCert` whose `phone_id` matches the row (this is what closes directory
  *poisoning* at the root). On success it **also** appends `(VRF(phone_id‖version), commit(...))`
  to the pending epoch. **No new authorization surface.**
- **New public, proof-carrying read endpoints:** `GET /v1/kt/sth/latest`, `/v1/kt/sth/:epoch`;
  `POST /v1/kt/lookup {namespace,label_input}` → `LookupProof`; `POST /v1/kt/history` →
  `HistoryProof`; `GET /v1/kt/consistency?from=&to=` → `AppendOnlyProof`.
- **Discovery serves only what the log can prove.** The resolve gate (§5) is fail-closed, so a
  binding served before its aZKS entry folds is indistinguishable to the resolver from a
  substituted one — it blocks and never sends the hello. Discovery therefore reads a **folded
  view** (`discovery_published`, written by the epoch drain in the same transaction as the STH),
  not `discovery_inboxes` + `kt_phone_versions`. The `(inbox, xwing, version)` triple a resolver
  is handed always opens the committed leaf at that exact version. Until the epoch cuts, the
  number simply reads as "not on Pixie" (honest, and never an alarm), and a republish keeps
  serving the previous provable binding rather than advertising the queued one.
  `/v1/discovery/own` (a device finding its OWN inbox) and the internal existence probe still read
  `discovery_inboxes` — neither is a KT-gated resolution.
- **At-rest audit stays clean:** the trie holds VRF-blinded labels → hiding commitments; no
  `phone_id`/pubkey/account is recoverable from it. `discovery_inboxes` is unchanged.

## 5. Client: verify, when, fail-closed

- **At resolve (Alice → Bob by number):** the directory lookup returns
  `(discovery_inbox, discovery_xwing_pubkey, version)` **+ a `LookupProof`**.
  Alice verifies: STH hybrid sig (both halves) vs. the pinned root; VRF proof; membership path →
  root; commitment opens to the served key. **Only then** seal the CDH hello. **Fail closed:**
  any failure / missing proof / served-key≠committed-key → **directory substitution: refuse to
  bind, hard warning, do not send** (distinct from today's soft "safety number changed").
- **Anchor each proof on its OWN epoch.** A `LookupProof` carries the epoch it was generated at;
  the client verifies it against `GET /v1/kt/sth/:epoch` for THAT epoch, not against whichever
  head happened to be latest a moment earlier. Demanding equality with the latest head made any
  epoch cut landing mid-check look like a root mismatch — which the version-probe paths could not
  distinguish from "absent" and reported as substitution. Rollback/fork protection is unchanged:
  the fetched head is hybrid-sig verified, must not precede the last trusted epoch, must not
  disagree at an epoch we already trust, and must chain by `prev_sth_hash` when consecutive.
- **On each new STH:** verify the hybrid sig + `AppendOnlyProof` from the last trusted STH; a
  broken consistency proof = fork/rewrite → alarm.
- **Self-monitor (each device, each epoch, background):** pull `HistoryProof` for its own
  `phone_id` (D) and later `account_kt_handle` (I); assert **every** published version was
  self-authored. An unrecognized binding = inserted key / clone → alarm + fail closed on that
  identity. This is what makes poisoning **victim-detectable automatically**.
- **Gossip / non-equivocation (v1):** embed the latest STH hash in the **encrypted inner payload**
  of a small fraction of ordinary sealed messages (rides existing E2EE; relay sees only ciphertext
  → **no social-graph leak**). A recipient whose embedded STH-hash disagrees with the directory's
  detects a split view. Cross-user witness/quorum gossip deferred.

## 6. Composition

- **CDH v1:** new resolve order **directory → KT `LookupProof` gate (fail closed) → CDH → pin**.
  CDH proves control of `DK_B`; KT proves `DK_B` is what the append-only, non-equivocating,
  self-monitored log binds to `phone_id(Bob)`. Deniability untouched (KT proofs carry no
  transferable conversation evidence; the CDH transcript stays simulatable).
- **§14 account-key TOFU:** because `D` secures `discovery_xwing_pubkey` and the card is delivered
  *inside* the channel sealed to it, KT on `D` **transitively hardens** the §14 card TOFU;
  namespace `I` later makes the account keys directly monitorable.
- **2b warning → transparency proof:** a re-resolve returning a new discovery key is accepted only
  if it is in the log with a valid inclusion proof and the owner's self-monitor didn't flag it
  (legitimate rotation → "key updated (verified in transparency log)"); not-in-log or
  consistency/monitor-flagged → attack, hard-fail. Manual safety-number compare stays as
  belt-and-suspenders.

### Cross-device publish ledger (namespace I, multi-device — DONE 2026-07-12)

The namespace-I publish is a **multi-device** operation: the account signing key is **shared** across
a user's devices, and a version's committed `roster_digest` diverges across siblings until §13
converges. So the naive design (a per-device monotonic counter + "self-authored iff in MY local
record or MY current roster") had two transient failures: (a) racing siblings collided on the
version → server `409`; (b) a sibling's *legitimate* publish read as an **unauthored clone** on the
other siblings' self-monitor (a version they didn't personally write, with a roster they hadn't yet
converged to). This is the **cross-device publish ledger**, resolving both.

- **Decision (SOTA-aligned, right-sized).** Surveyed the multi-device KT literature: **ELEKTRA/MVKD**
  (CCS'23 — a per-account *sigchain*, each device with its own key, device-adds authorized by an
  existing device's signature) and **WhatsApp/Messenger AKD** (per-*device* labels, each device key
  logged independently). Neither maps cleanly onto our **shared account key** (per-device account
  labels would re-architect the §14 single-key pin; a pure account-key sigchain adds ordering but no
  per-device authorization). But we *do* have distinct **per-device Ed25519 keys already in the
  roster** (`PeerDevice.devicePubkey` == the envelope-signing key). So the chosen design is an
  **ELEKTRA-aligned, device-signed sigchain** — scoped to fit, with **no new key material** and **no
  new server surface**.
- **The ledger** = a §13-synced namespace (`ktIdentityLedger`, `KTPublishEntry`): one immutable,
  append-only link per version, `entryHash`-chained, carrying the **full authorized device roster**
  (`rosterDigest` binds it) and **signed by the authoring device's envelope key**. The signed
  `canonicalBytes` = `("pixie:kt-publish-ledger:v1" ‖ handle ‖ u32(version) ‖ prevEntryHash ‖
  accountSigningPubkey ‖ accountMldsaPubkey ‖ rosterDigest)` — **author-independent** (the author
  pubkey is NOT in it); the device signs `canonicalBytes ‖ authorDevicePubkey`. Author-independence
  is load-bearing: a benign author-fork (two drivers publish `v` during a handoff overlap) yields the
  **same** `entryHash`, so the KT leaf and the §13-converged tip agree and the self-monitor never
  false-alarms. `entryHash = SHA-256(canonicalBytes)`. **The KT leaf commits the chain HEAD**
  (`KTLeafI.value(keys, chainHead = entryHash)`) — **not** the roster; the roster and its history ride
  §13 only. **Genesis (v1)** additionally carries the **account key's hybrid blessing**
  (Ed25519 + ML-DSA-65 over `("pixie:kt-genesis:v1" ‖ handle ‖ founderDevicePubkey)`), rooting the
  chain in the self-sovereign account key.
- **Single-publisher.** Publishing is **gated on the driver seat** (`DeviceRoleService.isDriving`),
  so one device advances the shared version — no race. The shared, synced max-version is the version
  source (not a per-device counter). The server `409`/`400` on the residual handoff-overlap is
  treated as a benign idempotent outcome (the winner's signed link syncs in and covers the state).
- **Self-monitor recognition (the false-positive fix).** A log version `v` is self-authored iff a
  §13-synced ledger entry for `v` **whose device signature verifies** commits exactly the opened
  leaf. A version **beyond our synced head** is held in a bounded **grace window** (pending §13
  delivery) rather than alarmed; a version **within** our synced head with no matching signed entry,
  or one stuck past grace, is a **real inserted version → clone alarm**.
- **Why the device signature is load-bearing.** A malicious directory holds the KT-root STH key (so
  it *can* insert a fake version into a validly-signed root — the clone the monitor exists to catch)
  but holds **no enrolled device signing key**, so it cannot forge a ledger entry the monitor
  accepts → the inserted version correctly alarms. This **strengthens clone detection to survive
  account-key theft** (the account key alone can't produce a device signature).
- **Invariant preserved.** The ledger (and `authorDevicePubkey`) rides §13 **only** — it never
  reaches the KT/identity server, so no `device → account` linkage is created server-side. The
  ledger entry's authenticity into a victim's store rests on the **sealed §13 transport** (X-Wing
  hybrid KEM → **PQ-safe**); the device Ed25519 signature is the **classical** hardening/non-
  repudiation layer. PQ soundness of clone detection does not rest on the classical device sig:
  minting the KT version needs the hybrid account-key publish (§2/`kt_identity.pv`), and injecting a
  ledger entry needs the PQ-safe sealed channel (`discovery_box_xwing.pv`).
- **Formal:** `formal/kt_ledger.pv` proves self-authorship soundness
  (`SelfAuthoredAccept(H,leaf) ⇒ DeviceAuthored(H,leaf)`, true) with a load-bearing **negative
  control** (a no-signature-check monitor accepts a directory-inserted version, false).
- **Surfaced tradeoff (accepted):** on a device-roster change made by a *non-driver*, the published
  entry's `roster_digest` is stale until the **driver's** next publish funnel
  (`refreshSelfDeviceState` on foreground/connect/silent-wake). This is benign — recognition is via
  the synced *ledger entry*, not roster-matching, so a stale published roster never false-alarms —
  and bounded far under the hourly epoch.

### Device-authorization chain — contact side (Head-Hash + E2EE Chain — DONE 2026-07-12)

The publish ledger above is what the **owner** publishes and self-monitors. The same device-signed
chain is also what a **contact** verifies before it will encrypt to a peer's device — closing the
last gap in roster trust. The design and its tradeoffs are set out in the comparison that follows.

- **What it adds over the §14 `DeviceCrossSig`.** §14 trusts a device on an **account-key** signature
  (`device_pubkey → user_id_hash`). That survives a malicious relay but **not account-key theft**: a
  thief forges a cross-sig for a rogue device and the contact would encrypt to it. The chain adds an
  independent rule the stolen account key **cannot** satisfy — a device enters the roster only via a
  link **signed by a device already in the prior roster** (`author ∈ prev-roster`), rooted at the
  account-blessed genesis. Extending the roster therefore needs an **enrolled device secret**, not
  just the account key (the ELEKTRA "device authorizes device" property).
- **Distribution (E2EE only).** The sender advertises its chain in the sealed `device_list`
  (`DeviceList.auth_chain`, an opaque `KTChainWire`-encoded `[KTPublishLedgerEntry]`). Additive +
  `skip_serializing_if none` → the `device_list` KAT bytes are unchanged; the relay **never parses
  it**. Any device advertises the §13-converged chain (read-only; only *advancing* it is
  driver-gated).
- **Verify + bind (fail-closed, tighten-only).** `KeyTransparencyService.verifyContactChain` returns
  the authorized roster **only when both** hold: (1) the chain **verifies under the pinned**
  (Ed25519 + ML-DSA-65) **account root** (`verifyChain`: contiguous versions, per-link device sigs,
  `author ∈ prev-roster`, genesis blessing); **and** (2) the chain **head is bound to the log** — a
  committed namespace-I version for the peer's handle commits exactly `(pinned keys, chain_head ==
  entryHash(tip))`. (1) alone proves the account key authorized the roster; (2) forces that
  authorization to be **publicly logged** — so a stolen account key can't hand a contact a *stealth*
  roster (an unlogged forgery returns nil → fall back to §14; a logged one is caught by the victim's
  own clone self-monitor).
- **Store + gate (fail-closed).** The verified roster is stashed on `Contact.chainAuthorizedRoster`;
  1:1 fan-out (`Contact.devicePubkeys` / `ComposeService.recipientDeviceSet`) is gated against it. A
  contact with **no bound roster yet** (first contact / legacy / before the first verify+bind) passes
  the full §14 set. Once a bound roster exists the gate is **fail-closed**: fan-out is
  `set ∩ authorizedRoster` with an **empty intersection honored** (no fallback; the `[primary]` rescue
  is suppressed) — a device the logged chain doesn't authorize is never a target, and a just-added
  device is held out until its chain extension binds. Verification runs async off the
  `device_list` receipt (the KT lookup can't run in the sync path) and re-runs on the self-monitor
  cadence (covers KT publish lag). `Contact.authChainBlob` / `chainAuthorizedRoster` are **per-device
  learned** (out of the §13 contacts digest), schema 2.46.
- **Formal:** `formal/kt_device_authz.pv` proves the contact-side acceptance gate —
  `ContactAcceptsAdd(H,d) ⇒ EnrolledAuthoredAdd(H,d)` **true** with the account secret **leaked**
  (account-key theft cannot extend the roster without an enrolled device key), and a load-bearing
  **negative control** (a §14-cross-sig-only verifier accepts a rogue device under the stolen key,
  **false**). `make formal` = **13/13** (12 ProVerif + the CryptoVerif CDH proof).

## 7. Impl / interop + the build-vs-buy gate

- **ECVRF (RFC 9381):** proof 80 B, output 64 B. **Rust: available** (`akd`'s bundled ECVRF, or
  `vrf-r255`/`ark-vrf`). **Swift: NONE** (no CryptoKit VRF, no vetted Swift ECVRF — Elligator2 is
  the blocker). → the verifier MUST be Rust over `pixie-mobile-ffi`. **Do not hand-roll in Swift.**
- **Reuse of §13 `StateHash`/`StateReconcile`:** *conventions only* (CBOR encoding, domain-tagged
  SHA-256, lexicographic ordering, one-root-per-namespace) — **not** the tree (`StateHash` is a
  root-only fixed-set Merkle with no auth paths / prefix trie / consistency proof / VRF).
- **Hybrid STH signing:** clean on both sides, already shipped (§4E; KAT `mldsa65_hybrid_v1.json`).
- **THE GATE (§7 probe):** does `akd_client` (lean verifier) build for `aarch64-apple-ios` +
  `-macabi` and integrate over the FFI without dep conflicts (curve25519-dalek/sha2/ed25519
  unification with our workspace)? **If yes → vendor `akd` server + `akd_client` verifier.**
  **If no → fallback:** vendor a thin ECVRF-verify crate that *does* build for the FFI targets +
  an in-house **RFC-6962 log-tree** (inclusion + consistency) + sparse-Merkle prefix (inclusion +
  non-membership) verifier in Rust-over-FFI (standard SHA-256 Merkle; larger but bounded).
- **Cross-language KAT:** pin server↔verifier proof format + ciphersuite (VRF suite, hash choice,
  commitment domain tags) via fixed-seed vectors (`docs/vectors/kt_v1.json`), like
  `cdh_v1.json` / `mldsa65_hybrid_v1.json`.
- **HNDL:** VRF *unforgeability* + STH signatures are authenticity (not HNDL) → classical ECVRF +
  hybrid root is correct. The one weakly-HNDL element is VRF *pseudorandomness* (set-hiding):
  archive-tree-now + future-CRQC-recovers-`k_KT` → offline-enumerate labels; near-nil impact
  (labels already low-entropy + live-queryable via the PSI oracle). Flagged, not blocking.
- **Follow-ons closed (2026-07-11):**
  - **Version in the discovery response — DONE.** `/v1/discovery/lookup` (identity-svc) now returns
    `kt_version` per match (the `kt_phone_versions` counter), so the client builds the namespace-D
    label `phone_id ‖ u32(version)` **directly** — the `v=1↑` probe against the STH root is gone
    from the resolve path (kept only as the fallback for an older server / seeded contact, and for
    self-monitoring's own-history walk). Captured on `Contact.ktVersion` at discovery, threaded to
    `KeyTransparencyService.verifyResolve(version:)`.
  - **Gossip STH-hash embed — DONE.** The trusted STH hash now rides an optional
    `kt_gossip { epoch, sth_hash }` field on the shared CBOR message payload
    (`pixie_proto::payload::KtGossip` / iOS `Message.ktGossip`), **inside** the libsignal-sealed
    body (never the outer envelope or its signature preimage — the AEAD authenticates it; relay sees
    only ciphertext). Sender attaches it on ~1-in-10 1:1 sends (gated on `keyTransparencyEnabled`);
    receiver feeds it to `KeyTransparencyService.ingestGossip(epoch:sthHash:)` (the split-view
    compare + alarm). Best-effort — gossip never gates delivery. An absent field decodes fine on
    both sides, so existing envelope/payload vectors byte-match unchanged.

## 8. v1 scope vs deferred

**v1:** namespace `D`; `akd`(or fallback) server in identity-svc + verifier over FFI; hourly
hybrid-signed STH; single operator; client inclusion-gate at resolve (fail closed) + consistency
on each STH + self-monitor of own `D` entry; gossip via message-embedded STH hash; formal model of
the resolve-gate + STH-signature binding; cross-language KAT.
_(v1 follow-ons now closed — see §7 "Follow-ons closed": the resolve-gate version is served on the
discovery lookup response (no `v=1↑` probe on the hot path), and the gossip STH-hash embed is wired
end to end on the sealed `kt_gossip` message field.)_

**Done since v1:** namespace `I` (identity/clone detection, account-handle-indexed) + its
**cross-device publish ledger** (§6 "Cross-device publish ledger" — device-signed §13 sigchain,
driver-gated single-publisher, self-monitor grace window; `formal/kt_ledger.pv`).

**Deferred (spec'd):** third-party auditors; witness cosigning / quorum STH; compaction/pruning;
public bulletin + cross-user gossip; per-epoch VRF-key rotation (rejected for v1 — breaks stable
self-monitoring, buys no privacy we don't already concede).
