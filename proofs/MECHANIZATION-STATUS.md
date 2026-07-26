# Mechanization status — symbolic ↔ computational coverage

*The result of the "mechanize everything, nothing symbolic-only" sweep. Goal: every protocol
property has BOTH a symbolic (ProVerif, Dolev–Yao) proof AND a machine-checked COMPUTATIONAL
(game-based, reduction-to-assumptions) proof — the latter being the stronger, quantum-liftable
guarantee. **Status: complete — every symbolic property now has a computational counterpart.***

Every model in `formal/` is machine-checked (ProVerif, CryptoVerif, and EasyCrypt are all mechanized
provers). This file tracks the *computational* coverage of each property.

## Coverage — every property has a computational proof

| Property | Symbolic (`.pv`) | Computational (mechanized game-based) |
|---|---|---|
| CDH handshake — secrecy, FS, mutual auth, eCK | `cdh.pv` `cdh_kci.pv` `cdh_secrecy.pv` | `cdh.cv` (CryptoVerif) + 36 EasyCrypt (`ec/cdh_*`) + QPT hop (`ec-pq/slot_fs_qpt.ec`) |
| CDH deniability | `cdh_deniability.pv` | `ec/cdh_deniability.ec` (perfect, IT) |
| Envelope v4 sender MAC binding | `sealed_sender_envelope.pv` | `ec/cdh_envelope_mac.ec` (SUF-CMA reduction) |
| DiscoveryBox sealed-box confidentiality | `discovery_box_xwing.pv` | `ec/discovery_box_cca.ec` (KEM-ROR + AEAD-CPA) |
| **DiscoveryBox sender anonymity** | `discovery_box_anonymity.pv` | **`ec/discovery_box_anonymity.ec`** (AEAD IND-CPA over cert-carrying plaintexts) |
| **Envelope header privacy** | `envelope_header_privacy.pv` | **`ec/envelope_header_privacy.ec`** (AEAD IND-CPA, same-wake_class collision) |
| KT resolve-gate soundness | `kt.pv` | `ec/kt_resolve_soundness.ec` (sig EUF-CMA + inclusion binding) |
| **KT publish / ledger / device-authz** | `kt_identity.pv` `kt_ledger.pv` `kt_device_authz.pv` | **`ec/kt_signature_authz.ec`** (one generalized sig EUF-CMA authorization theorem — the three instantiate it) |
| **Hybrid verify-both ⇒ ML-DSA half survives** | — | **`ec/hybrid_sig_euf.ec`** (concrete `verify1 /\ verify2` combiner EUF-CMA ≤ scheme-2 EUF-CMA; verify1/Ed25519 may be Shor-broken) |
| LB-VRF (lattice VRF) security | — | `ec/lbvrf_security.ec` (uniqueness→MSIS, key-privacy→MLWE) — **research artifact only** |

**No property is symbolic-only.** Gate: `make -C formal ec` covers **44 EasyCrypt files**; the
quantum (pqRHL) hop is `make -C formal ec-pq`.

**Deployed-vs-proven caveats (from the whole-system PQ audit):**
- `ec/lbvrf_security.ec` proves `pixie-pqvrf`, which is **built-but-unwired** — no service
  depends on it, and the k=1 LB-VRF hybrid does not wire into the KT label path. It is a research
  artifact, NOT part of the *deployed* proof set; the live KT directory is the Poseidon2
  committed-PRF (`pixie-zk`), not LB-VRF.
- The `pixie-zk` STARK/aZKS **soundness** is machine-checked at the *test* level (adversarial
  reject tests: tampered leaf/nullifier/epoch/root/label, append-only wrong-roots — see
  `pixie-zk/src/{statement,merkle,smt,directory}.rs`) and inherits the Plonky3/FRI soundness
  analysis. A from-scratch EasyCrypt proof of FRI soundness is a separate research track (grouped
  with the contact-discovery OPRF work), not claimed here.

## The computational proofs (this sweep closed all of them)

Reductions (standard-model, black-box, straight-line ⇒ QPT-liftable per `ec/QPT-lifting.md`):
- **`cdh_envelope_mac.ec`** — v4 channel-MAC envelope binding → MAC SUF-CMA (explicit reduction +
  tamper-evidence from the injective header encoding).
- **`discovery_box_cca.ec`** — X-Wing sealed box confidentiality → KEM real-or-random + AEAD IND-CPA.
- **`discovery_box_anonymity.ec`** — sender anonymity → AEAD IND-CPA (the cert rides inside the box).
- **`envelope_header_privacy.ec`** — header privacy (same-wake_class kinds indistinguishable) → AEAD
  IND-CPA (the precise kind rides the sealed body).
- **`kt_resolve_soundness.ec`** — KT resolve gate → STH signature EUF-CMA + inclusion binding.
- **`kt_signature_authz.ec`** — the KT write-authorization family (identity publish / ledger link /
  device cross-sig) → one generalized signature EUF-CMA theorem; the three `.pv` properties are
  instantiations differing only in (authorizing key, preimage).

Lattice construction (reduces to the quantum-hard MSIS/MLWE; Fiat–Shamir soundness in the (Q)ROM,
flagged in-file):
- **`lbvrf_security.ec`** — the from-scratch LB-VRF: uniqueness (no false labels) → Module-SIS,
  key privacy → Module-LWE.

## Caveats that survive by construction

Two, and only two, on the whole computational corpus:
1. **Model ↔ implementation correspondence** is review-based (the proofs are of the protocol models,
   not the Rust/Swift code) — standard for this kind of proof.
2. **Fiat–Shamir soundness is ROM** for `lbvrf_security.ec` specifically (a property of the LB-VRF
   construction, not a shortcut) — every OTHER computational proof here is standard-model (no random
   oracle), which is what makes them QPT-liftable by the EasyPQC argument.

Nothing is left symbolic-only, and nothing rests on a property-hiding axiom (see `ec/QPT-lifting.md`
§2 for the audited axiom inventory).
