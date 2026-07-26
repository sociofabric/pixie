# formal/ — ProVerif + CryptoVerif gate for the PQ wire contract (slice S7)

Machine-checked models of the pieces of the Pixie v2 wire contract
that we designed ourselves and that no upstream proof covers — symbolic
(Dolev-Yao) ProVerif `.pv` models, plus **one computational (game-based)
CryptoVerif proof** (`cdh.cv`) for the CDH handshake's secrecy and
mutual authentication:

| File | What it proves |
|---|---|
| `discovery_box_xwing.pv` | The anonymous sealed box v2 ("DiscoveryBox") over X-Wing: baseline secrecy; secrecy **with X25519 fully broken** (HNDL / quantum break); secrecy **with ML-KEM fully broken** (young-primitive hedge); domain-tag separation (hello vs push-token); xwing_ct ciphertext binding (no mix-and-match splicing across sessions). |
| `discovery_box_anonymity.pv` | Sender anonymity of the DiscoveryBox as observational (diff-)equivalence: the attacker picks two candidate plaintexts (sender A's cert vs sender B's cert); the sealed transcripts are indistinguishable. Separate file because ProVerif proves equivalence on a biprocess in its own run — it does not mix with the secrecy/correspondence queries of the main model. |
| `envelope_header_privacy.pv` | **Envelope HEADER PRIVACY** (v3 header encryption, PQ §4F) as observational (diff-)equivalence — the privacy counterpart to `sealed_sender_envelope.pv`'s authenticity. v3 moves the precise 27-value `type_tag` INTO the forward-secret sealed inner payload and exposes to the relay only a coarse 6-value `wake_class` (voip/alert/sync/ack/call_tail/silent — the MLS-"PrivateMessage" / TLS-ECH analog). The attacker (relay) supplies two candidate inner payloads whose precise kinds share one `wake_class` (e.g. a post vs a huddle turn vs a group event — all `silent`); the honest sender seals `choice[mA, mB]` and emits the SAME `wake_class` on both sides. ProVerif proving the biprocess equivalent = the relay-observable transcript (coarse `wake_class` + sealed body) leaks nothing about which precise kind is inside — the kind lives only under the AEAD (same structural argument as `discovery_box_anonymity.pv`, applied to the message KIND). Honestly scoped: kinds with DIFFERENT `wake_class`es are deliberately NOT hidden (the relay needs the coarse class to pick a VoIP/banner/silent wake) — header encryption shrinks the leak from 27 kinds to 6 classes, it does not remove it. Separate file (equivalence runs on its own biprocess). |
| `sealed_sender_envelope.pv` | The **v4** sealed-sender **envelope binding** — the part libsignal doesn't prove: inner **channel MAC** (HMAC under the pairwise CDH `k_session` / sibling key, PQ W1.1) over `(envelope_id, to, wake_class, created_at, ttl, cert_id)` plus the SenderCert (sender pubkey → user_id_hash). v4 replaced the v2/v3 inner Ed25519 signature with a MAC: envelope sender auth is real-time, and a durable transferable signature damages everlasting deniability (ePrint 2025/1090) — the MAC is PQ-unforgeable AND deniable. The recipient RESOLVES the MAC key from the cert's `user_id_hash`, making cert-stapling structurally impossible. Same theorems as before (unchanged verdicts): injective agreement on the header (no forgery/replay attribution to honest users, with **open registration** — the attacker holds valid certs AND establishes its own channel keys), tamper-evidence for `to` and `cert_id` swaps, and cert provenance (attribution only via identity-service-issued certs). |
| `cdh.pv` | **CDH v1** (the deniable PQ handshake, PQ §4E; spec `protocol/deniable-handshake.md`) — the interactive KEM+MAC deniable AKE. **Mutual injective agreement**: the caller completes (verifies `tau_B`) only if the honest callee holding `dk_B` ran on the same transcript `H`; the callee commits (verifies `tau_A`) only if the honest caller holding `dk_A` did — with replay-freshness from the ephemeral `ek_A` + `correlation_id`. **Version/downgrade agreement** on the `pixie:cdh:v1` domain tag (structural — the tag is hardcoded into `H`, never negotiated). **Forward secrecy** of `k_session`: secret even when **both** long-term secrets leak *after* the run (phase 1), resting on the erased ephemeral `ss_E` (negative control in `cdh_secrecy` §D confirms the dependency). |
| `cdh_kci.pv` | CDH v1 **key-compromise-impersonation** resistance: even with the callee's long-term `dk_B` **leaked**, nobody can be impersonated *to* Bob (callee-side injective agreement still holds — forging the ack needs `ss_R`, i.e. `dk_A`). Sibling file because composing the leak scenario with the AUTH+FS scenarios in one process explodes ProVerif's saturation. |
| `cdh_deniability.pv` | CDH v1 **deniability as observational (diff-)equivalence** — the headline. `Real(A,B) ≈ Sim(B)`: a biprocess whose LEFT projection is a genuine caller run (using `dk_A`, `ek`) and whose RIGHT projection is a malicious callee holding **only `dk_B` + public keys** fabricating the *entire* transcript as the encapsulator of every secret. ProVerif proving the biprocess equivalent = the simulation is **perfect** (every emitted term — ciphertexts, `H`, both HMAC tags — is reproducible without `dk_A`), so an accepting transcript proves nothing to any third party, including a quantum judge. The verifier is even handed `dk_B` (strongest designated-verifier setting). Separate file because equivalence runs on its own (as with `discovery_box_anonymity.pv`). |
| `cdh_secrecy.pv` | CDH v1 **hybrid PQ secrecy** of `k_session` over the **true two-component X-Wing KEM** (X25519 + ML-KEM combiner, verbatim `discovery_box_xwing.pv` theory): baseline secrecy; secrecy with **X25519 broken**; secrecy with **ML-KEM broken** — proving "secure if *either* half of `DK_B` holds," even when the attacker also controls `ss_R`/`ss_E`. Scenario **D (both halves broken)** is the deliberate expected-**false** control: it leaks, witnessing that `ss_H` is the barrier and that the honest seal really runs. |
| `cdh.cv` **(CryptoVerif — computational)** | **CDH v1 computational (game-based) proof** — the machine-checked counterpart to the symbolic `cdh*.pv` rows above. In CryptoVerif's channel model (probabilistic-poly-time attacker with Dolev-Yao control of the network) under the standard assumptions **IND-CCA2 KEM** (X-Wing), **HKDF-as-random-oracle**, and **SUF-CMA deterministic MAC** (HMAC): **session-key secrecy** of `k_session` (indistinguishable from random for honest endpoints), and **injective mutual authentication** in both directions on the full transcript hash `H` — `inj-event(CallerAccept(dkb,h)) ==> inj-event(CalleeRun(dkb,h))` and `inj-event(CalleeAccept(dka,h)) ==> inj-event(CallerRun(dka,h))` (no replays). Two `event(…Accept…) ==> false` **non-vacuity probes** (expected *"Could not prove"*, i.e. the accept events are reachable) pin that the honest run completes — the computational analogue of the symbolic expected-**false** sanity queries, so the authentication theorems are not hollow. **Forward secrecy / the ephemeral `ss_E` is deliberately scoped out** of the *modeled key schedule* (`ek_A_pub` and `ct_E` stay bound into `H`, so the agreement is on the full transcript): `ss_E` authenticates nothing (its sole role is FS), it is an extra *independent* KDF input that can only **strengthen** secrecy/auth so proving them over the two authenticating secrets `ss_H`/`ss_R` is conservative, and IND-CCA2-transforming a per-handshake ephemeral KEM key blows up the CryptoVerif game — FS itself is proved (more strongly, at the primitive level) symbolically in `cdh.pv`/`cdh_secrecy.pv`. Deniability stays in `cdh_deniability.pv` (perfect diff-equivalence, stronger than any game-based statement). Its `RESULT` format differs from ProVerif's, so it is gated by a **separate** mechanism (see "How the gate works"). |
| `kt.pv` | **Key Transparency v1 — namespace D** (spec `protocol/key-transparency.md` §5/§6) — the **resolve-gate + STH signature binding** that closes CDH's *directory-substitution* residual. The client binds a contact's discovery key ONLY after (a) BOTH halves of the hybrid **Signed-Tree-Head** verify under the **pinned** KT-root key and (b) an inclusion proof binds `(phone_id, discovery_key)` to that signed root. **Resolve-gate soundness**: `Bind(p,k)` implies `(p,k)` was in a root the honest KT-root key signed — a Dolev-Yao attacker serving any directory response cannot make an honest client bind a never-included key (directory substitution). **STH forgery**: an accepted STH implies the honest hybrid signer ran (verify-both, no mix-and-match). **Hybrid robustness**: with **either** half's root secret leaked the surviving half still gates (mirrors §4E / cdh dual-signature). **Fail-closed**: no `Bind` without a passed sig-check ∧ inclusion-check. **Downgrade**: agreement on the `pixie:kt:v1` domain. The expected-**false** negative control (`WeakBind`, a single-half-checking client with that half leaked, binding an attacker key) proves the verify-both requirement is load-bearing. The aZKS/Merkle trie internals are **not** modeled (akd's NCC-audited job, per the note below); KT lookup is an abstract authenticated directory. |
| `kt_identity.pv` | **Key Transparency — namespace I** (identity-key transparency; spec `protocol/key-transparency.md` §2 "Namespace I", §4E) — the **publish-authorization / self-attestation** gate, the ONE genuinely new write surface namespace I adds. The account publishes its own identity entry `(account_kt_handle → accountSigningPubkey, accountMldsaPubkey, roster_digest)` via `POST /v1/kt/publish-identity`, authorized by a **hybrid Ed25519+ML-DSA-65 signature under the account's OWN account signing key** (verify-both, fail-closed) over `"pixie:kt-publish-identity:v1" ‖ handle ‖ signing_pubkey ‖ mldsa_pubkey ‖ roster_digest ‖ version`. Directory ingest = (a) self-attestation (BOTH halves verify under the submitted account pubkeys, same recovered preimage) ∧ (b) bound-key continuity (submitted keys == the key bound to the handle — "only the owner of H advances H", pinned as §13/§14 sibling-replicated). **Publish authorization**: `Accepted(H,keys)` implies the honest owner hybrid-signed exactly those contents — a Dolev-Yao attacker without H's account signing secret cannot get a forged `(H → attacker-keys)` entry accepted (unauthorized identity-root / clone insertion). **Hybrid robustness**: with **either** account-key half leaked the surviving half still gates (R_ml / R_ed, EXPECT true). The expected-**false** negative control (`WeakAccept`, a single-half-checking directory with that half leaked, accepting an owner-handle entry the owner never authored) proves verify-both is load-bearing. **Not modeled** (stated honestly in the header): the **clone-detection self-monitor completeness** property — "every version under an honest owner's handle appears in that owner's `HistoryProof`" — is a data-structure/liveness property of akd's audited **append-only history**, NOT a Dolev-Yao protocol property (same "Merkle soundness is akd's job" split as `kt.pv`); this model proves the *authorization* half that makes self-monitoring meaningful (an unauthored entry can't be accepted under the owner's handle at all). Sibling file (the `cdh_kci.pv` discipline). |
| `kt_ledger.pv` | **Key Transparency — cross-device publish ledger** (namespace I multi-device; spec `protocol/key-transparency.md` §6 "Cross-device publish ledger") — the **self-authorship recognition** gate that makes clone detection sound across a user's *multiple* devices (the account signing key is shared; a version's `roster_digest` diverges until §13 converges, so a naive monitor false-alarmed on a sibling's legitimate publish). Each ledger link is signed by the authoring device's **Ed25519 envelope key** (already in the roster as `PeerDevice.devicePubkey`) over `"pixie:kt-publish-ledger:v1" ‖ handle ‖ version ‖ prevEntryHash ‖ keys ‖ roster_digest ‖ authorDevicePubkey`, synced over §13. **Self-authorship soundness**: `SelfAuthoredAccept(H,leaf)` implies `DeviceAuthored(H,leaf)` — the self-monitor recognizes a log version as self-authored ONLY via a ledger entry whose device signature verifies under an **enrolled** device key; a malicious directory (holds the KT-root STH key, so it *can* insert a fake version into a validly-signed root) holds **no** enrolled device signing key, so it cannot forge a recognized entry → the inserted version correctly falls through to the clone alarm. The expected-**false** negative control (`WeakSelfAccept`, a monitor that recognizes on log-presence alone) accepts a directory-inserted version — proving the device signature is load-bearing (turns "a version I don't recognize" into sound clone detection). **PQ note** (in the header): the device sig is *classical* Ed25519 hardening; PQ soundness rests on the hybrid account-key publish (`kt_identity.pv`) for minting the version and the X-Wing sealed §13 channel (`discovery_box_xwing.pv`) for injecting a ledger entry — a quantum attacker breaks neither. **Not modeled**: the grace/convergence window (a liveness/timing policy) and the sealed transport itself (cited models). Sibling file (the `cdh_kci.pv` / `kt_identity.pv` discipline). |

Every query in the `.pv` files carries a comment mapping it to the threat
it gates (HNDL, downgrade, relay tampering, metadata privacy).

## How to run

```
make formal            # from the repo root
make -C formal all     # equivalent
```

Requires `proverif` **and** `cryptoverif` on PATH (the latter only for
`cdh.cv`). Neither is in Homebrew; install both via opam:

```
brew install opam
opam init -y            # on macOS you may need: opam init -y --disable-sandboxing
opam install -y proverif cryptoverif
eval $(opam env)
```

The three DiscoveryBox/envelope models, `cdh_kci`/`cdh_deniability`/
`cdh_secrecy`, `kt`, and `kt_identity` each run in well under ~3s (`kt`
and `kt_identity` in ~0.02–0.03s each — the abstract-authenticated-
directory framing keeps them single-message correspondences,
deliberately: modeling the aZKS trie / akd append-only history as a
Merkle computation would not terminate, and their soundness is akd's
audited job, not the protocol gate's). `cdh.pv` (interactive injective
agreement over three messages, plus the phase-split forward-secrecy
scenario) is heavier at ~35–40s — interactive AKE correspondence is
inherently harder for ProVerif's saturation than the single-message
sealed-box models. The CryptoVerif computational proof `cdh.cv` adds
~15s (game transforms: `ind_cca2` → `rom` → `suf_cma`). The whole gate
is ~1 min, dominated by `cdh.pv` and `cdh.cv`.

## How the gate works

The Makefile runs ProVerif on each `.pv` model, extracts the `RESULT`
verdict lines, and diffs them against the pinned files in `expected/`.
The gate fails on **any** deviation — in either direction:

- a secrecy/authentication query flipping to *false* or *cannot be
  proved* = a security regression in the modeled contract;
- a sanity/reachability query flipping to *true* (those lines are
  **expected false**, meaning "the honest run is reachable") = the model
  went vacuous, so the other proofs mean nothing.

**The CryptoVerif model `cdh.cv` is gated by a separate `cdh_cv` target**
because its output format differs from ProVerif's: CryptoVerif appends a
per-query `up to probability …` bound (game-numbered, so it drifts run to
run) to each proved query, and it always exits 0 even when a query is
unproved. The `cdh_cv` target therefore pins only the **stable** part of
each verdict — `RESULT Proved <query>` / `RESULT Could not prove <query>`
with the probability/public-variable tail stripped — and diffs the
(sorted, order-independent) set against `expected/cdh_cv.expected`. It
enforces the same two-directional discipline as the ProVerif gate:

- the three security queries (`secrecy of k_session`, and both
  `inj-event(…Accept…) ==> inj-event(…Run…)` correspondences) must stay
  **Proved** — a flip to *Could not prove* is a security regression;
- the two `event(…Accept…) ==> false` **non-vacuity probes** must stay
  **Could not prove** (the accept events are reachable, i.e. the honest
  run completes) — a flip to *Proved* means the model went vacuous, the
  computational analogue of the ProVerif expected-**false** sanity lines.

`expected/cdh_cv.expected` was generated with CryptoVerif 2.12. If an
upgrade changes only the phrasing of a `RESULT` line (not the verdict),
re-read `out/cdh_cv.out` by hand before refreshing it.

`expected/*.expected` therefore pins the intended verdict of every
query. ProVerif's phrasing of `RESULT` lines can drift across versions
(expected files generated with ProVerif 2.05, opam build); if an
upgrade changes only phrasing, re-check `out/*.out` by hand before
regenerating the expected files.

## The EasyCrypt corpus (`ec/`) and the QPT-lifting argument

Separately from the symbolic/CryptoVerif gate above, `ec/*.ec` holds **36
EasyCrypt developments** — the computational (game-based) proof of the CDH
handshake's secrecy, forward secrecy, mutual authentication, the full
multi-session **eCK** bound, and the **information-theoretic deniability**
equivalence. They are gated by `make -C formal ec` (NOT part of `make formal` —
EasyCrypt + a Why3/SMT backend must be configured), which typechecks every file
and fails on any open goal. Zero admits; the only assumptions are the base
primitives (X-Wing IND-CCA, HKDF-PRF/dual-PRF, HMAC-SUF-CMA, SHA-256 CR) and
adversary-losslessness hypotheses.

**`ec/QPT-lifting.md`** is the **post-quantum soundness argument** for this
corpus (PQFull W4.0 / P6a-formalize): every reduction is verified to be
black-box + straight-line + standard-model — the class Barbosa et al. (*EasyPQC*,
CCS 2021) prove lifts unchanged to quantum (QPT) adversaries — so the classical
machine-check **is** a valid PQ guarantee under the standard lifting theorem
(deniability is unconditionally quantum-sound, being probability-0). That
document carries a per-file classification table and the grep commands that keep
it honest (no admit / no random oracle / no property-hiding axiom). Mechanizing
the quantum step directly (a pqRHL re-derivation) is the deferred W4.1 engine
bring-up; until then the honest claim is "classical machine-checked reductions
over PQ primitives, each in the EasyPQC-liftable class."

## How this gates deployment

Run `make formal` **before shipping any wire-format change** that
touches:

- the DiscoveryBox layout (`xwing_ct ‖ nonce ‖ ct`), its HKDF domain
  tags (`pixie:discovery-hello:v2`, `pixie:push-token:v2`), or
  what the combiner/KDF binds;
- envelope header fields, what the inner signature covers, or the
  SenderCert contents;
- the CDH v1 handshake (`protocol/deniable-handshake.md`): the transcript
  hash `H` preimage/order, the `pixie:cdh:v1` / `confirm-A|B:v1` /
  `session:v1` domain tags, the three-secret key schedule, or which fields
  each of `tau_A`/`tau_B` covers.
- the KT v1 resolve-gate (`protocol/key-transparency.md` §5/§6): what the
  client checks before binding a discovery key (STH hybrid-sig verify-BOTH
  under the pinned root key; inclusion proof vs the signed root), the STH
  signed preimage `(pixie:kt:v1, epoch, root)`, or the `pixie:kt:v1`
  domain tag. (The aZKS/VRF/trie internals are akd's — a change there is a
  KAT/vendor-audit concern, not this gate.)
- the KT namespace-I publish authorization (`protocol/key-transparency.md`
  §2 "Namespace I"): what `POST /v1/kt/publish-identity` ingest checks
  (hybrid Ed25519+ML-DSA-65 verify-BOTH under the account key bound to the
  handle; self-attestation over the entry contents), or the
  `pixie:kt-publish-identity:v1` preimage
  `‖ handle ‖ signing_pubkey ‖ mldsa_pubkey ‖ roster_digest ‖ version`.
  (The append-only history walk that powers clone-detection self-monitoring
  is akd's — a change there is a KAT/vendor-audit concern, not this gate.)

Process: mirror the contract change in the model first, re-run the
gate, review any verdict change, then (and only then) update
`expected/` in the same commit as the wire change. A wire-format PR
that changes a `.pv` file or `expected/` without a matching contract
rationale is a red flag by construction.

## What is modeled

- **X-Wing as two parallel KEMs** whose secrets are combined — the
  point of the hybrid. A DH-shaped half (X25519: `ct_X = g^e`,
  `ss_X = (g^r)^e`) and a KEM-shaped half (ML-KEM: `ct_M`, `ss_M`),
  with the combiner a one-way function of
  `(ss_M, ss_X, ct_X, pk_X)` — the real combiner's inputs
  (`SHA3-256(ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ label)`, label folded into
  the function symbol; `ct_M` deliberately absent, as in the spec,
  because ML-KEM's FO transform binds it).
- **Breaks as key leaks**: "X25519 broken" hands the attacker the
  recipient's X25519 private key at time zero — strictly stronger than
  both a `breakdh(g^x, g^y)` oracle and a phase-1 (harvest-now,
  decrypt-later) leak, so proving secrecy under it covers those too.
  Symmetrically for ML-KEM. Each break scenario uses its own recipient
  keys and its own secret so the leaks can't cross-contaminate.
- **No negotiation is modeled because none exists**: v2 has no
  classical mode and no version/mode field — downgrade is prevented
  structurally, not cryptographically. The models contain no
  negotiation process to attack; queries B/C are the meaningful
  residue: neither half alone is load-bearing.
- **Open registration** in the envelope model: the attacker gets valid
  SenderCerts for its own keys; the theorems say attacker mail can
  never be *attributed to an honest user*.
- **Replay**: the envelope model includes the recipient's
  `envelope_id` dedup (ProVerif table), which is what makes the
  header agreement *injective*. The DiscoveryBox binding query is
  deliberately non-injective — replay of an unmodified box is handled
  by the layers above the box (envelope dedup), not by the box itself.

## What is NOT modeled (and why that's fine)

- **Computational soundness of the X-Wing combiner** — that
  SHA3-256 over `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ label` is a secure
  combiner is X-Wing's own computational proof (and ML-KEM's FO
  argument for `ct_M` binding). Symbolic models can't re-derive it; in
  particular, symbolic `xdh(sk, ct)` is injective in `ct` by
  construction, so the ciphertext-binding query cannot detect the
  real-world reason `ct_X ‖ pk_X` must be in the combiner (X25519
  low-order points). We model the inputs faithfully; we don't (can't)
  prove their necessity here.
- **The libsignal ratchet** — body confidentiality/integrity, PCS,
  deniability are proven upstream; the body is an opaque blob here.
- **Side channels, traffic analysis, padding/length leaks** — outside
  any symbolic model. The anonymity result is about message *content*,
  not timing/size/IP metadata.
- **Honest-device key compromise** — that's the device-revocation
  story ("My devices", server-authoritative revocation), a different
  threat model.
- **ttl/created_at semantics** — the fields are proven *bound*, not
  that expiry clocks behave.
- **Assumed, not proven: signature domain separation.** The envelope
  model tags cert signatures and header signatures with distinct
  context strings. The implementation must actually domain-separate
  the device key's signatures (it does — keep it that way).

## Scope notes on the anonymity query

Modeled as a strong left/right game: the *attacker* supplies both
candidate plaintexts and the honest sender seals `choice[mA, mB]`;
ProVerif proves the biprocess observationally equivalent, with an
honest-recipient decryption oracle present. This subsumes any concrete
"sender A vs sender B" pair since certs are public values the attacker
knows. Not claimed: recipient anonymity (hiding *whom* you seal to is
the transport's job), and app-layer behavior after opening (if the app
answers A and B observably differently, that's outside the box's
contract).

## CDH v1 modeling (the deniable handshake)

The four `cdh*.pv` models discharge the "Formal obligations" of
`protocol/deniable-handshake.md`. Two deliberate modeling choices are
worth calling out, both stated in the file headers:

- **Two KEM abstractions, by property.** For the *interactive*
  obligations — mutual injective agreement, diff-equivalence deniability,
  KCI, forward secrecy — `cdh.pv`, `cdh_kci.pv`, `cdh_deniability.pv`
  model the X-Wing KEM by its **encapsulator-knowledge interface,
  DH-shaped**: `ct = gg(e)`, `ss = dhk(e, P) = dhk(sk, ct)`. This is
  precisely DHKEM (X-Wing's own X25519 half, RFC 9180), and it captures
  the one property those proofs depend on — the encapsulator learns the
  shared secret without the recipient's key, and each ciphertext binds one
  secret per run. It is used because ProVerif's clause saturation **does
  not terminate** for these interactive KEM+MAC goals under the
  *two-component destructor* KEM (`decap(sk, ctf(pk(sk),r)) = ssf(...)`)
  that `discovery_box_xwing.pv` uses — verified empirically, replicated
  and single-session; ProVerif's optimized associative-DH path, by
  contrast, closes them in seconds. The one property DH *cannot* express —
  the hybrid "secure if **either** half holds" — is a secrecy property, so
  `cdh_secrecy.pv` proves it over the **true two-component X-Wing KEM**
  (verbatim `discovery_box_xwing.pv` theory). Net: every obligation is
  machine-checked; none rests on a KEM abstraction that hides the property
  being claimed.

- **Symbolic, and (for secrecy + auth) also computational.** In the `.pv`
  files the symbolic attacker is not quantum; X-Wing's PQ/HNDL hardness is
  its own computational property, HMAC is a perfect MAC, and HKDF-Expand
  independent PRFs (distinct symbols). The matching **computational**
  (game-based, reduction-to-assumptions) proof of the two headline
  properties — **session-key secrecy** and **injective mutual
  authentication** — is now discharged by **`cdh.cv` in CryptoVerif**
  (IND-CCA2 KEM → HKDF-as-ROM → SUF-CMA MAC; see that file's header and its
  table row). That closes the "computational follow-on tracked in PQ §4E"
  for secrecy/auth — the same CryptoVerif division of labor the Signal PQXDH
  and Apple PQ3 analyses used. Still symbolic-only, by deliberate design:
  **deniability** (perfect diff-equivalence — stronger than a game-based
  statement, and not CryptoVerif's game-based wheelhouse) and **forward
  secrecy** (the CryptoVerif game blows up when the per-handshake ephemeral
  KEM key is IND-CCA2-transformed; `ss_E` is scoped out of `cdh.cv` and FS is
  proved instead, more strongly, in `cdh.pv`/`cdh_secrecy.pv`).

**Non-vacuity is enforced, not assumed.** `cdh.pv` pins the honest
completions (`CallerAccept`, `CalleeAccept`, `FSDone`) as reachable
(expected-*false* `not event(..)` lines); the computational `cdh.cv` does
the same with two `event(…Accept…) ==> false` probes CryptoVerif reports
"Could not prove" (accept events reachable → honest run completes → the
injective-agreement theorems are not hollow); `cdh_kci.pv` pins
`CalleeAcceptK` reachable; `cdh_secrecy.pv` scenario **D** (both hybrid halves broken) is an
expected-*false* `attacker(sD)` that MUST leak — it simultaneously proves
the honest seal runs and that `ss_H`, not `ss_R`/`ss_E`, carries
`k_session`'s secrecy. The forward-secrecy claim (`cdh.pv`, query `fs`) has
the same teeth: dropping `ss_E` from the schedule flips `attacker(fsSecret)`
to *false* (the attacker recovers it once both long-term keys leak),
confirming FS rests on the erased ephemeral. The deniability equivalence is
non-vacuous by construction — its RIGHT (simulator) projection provably
never touches `dk_A`/`ek`. Verified: adding a transferable, *verifiable*
signature `sig(dk_A, H)` to the transcript (the old, non-deniable
authentication) breaks the equivalence — ProVerif then reports
"Observational equivalence cannot be proved," because the attacker checks
the signature against the public `DK_A` and the simulator cannot forge it.
The CDH construction ships no such term, which is why the equivalence
holds.

**What CDH does NOT model here** (beyond the symbolic/computational split
above): the static `SenderCert` inside the hello (a reusable
key→account credential, not bound to the conversation — it does not touch
*conversation* deniability, per the spec); traffic analysis; and the
libsignal session that a committed contact later uses.
