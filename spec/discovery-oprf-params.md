# Discovery OPRF — lattice parameter security (gate 3)

Assessment of the lattice parameters underlying the option-A oblivious discovery
OPRF.

**STATUS: RESOLVED (2026-07-19) — signed off by a real lattice-estimator run, not
the heuristic below.** A SageMath `lattice-estimator` run (`protocol/params/estimate.py`,
the authoritative gate) with the code's EXACT sample distributions found the original
`n=256` params were far below target (BFV OLE ~12-bit, F_s/PIR sub-128), then fixed
them to clear the STRICT **quantum** core-SVP ≥128 bar (`0.265·β`):

| instance | shipped params | classical core-SVP | quantum core-SVP | MATZOV |
|---|---|---|---|---|
| `F_s` Ring-LWR | `N=512, q=2^16, p=2^8` | ≫128 | ≫128 | ~446 |
| BFV OLE (ring DECOUPLED from PRF) | `M=4096, Q=2^42, t=2^16` | ~316.8 | ~287.5 | ~338 |
| FrodoPIR | `n=1728, q=2^32, η=2` | ~149.5 | ~135.7 | ~175 |

The BFV OLE ring is DECOUPLED from the F_s PRF ring (`he.rs` embeds the degree-512
operands into a degree-`M` ring and folds the shares back mod `X^512+1`), so the OLE
runs at `M=4096` for security while `F_s` stays `N=512`. Re-run `estimate.py` (it
gates quantum ≥128 and exits non-zero on a regression) before any param change; the
Rust crates additionally pin these dimensions in unit tests. The analytical section
below is SUPERSEDED and kept only for historical context.

## Components and their instances

| Component | File | Instance | Params |
|---|---|---|---|
| `F_s` PRF (presence_id) | `pixie-oprf/src/lib.rs` | Ring-LWR | `N=512, q=2^16, p=2^8` |
| BFV OLE (round 1) | `pixie-oprf/src/he.rs` | Ring-LWE | `M=4096 (decoupled), Q=2^42, t=2^16, η_e=3, η_s=1 (ternary)` |
| PIR (bulk lookup) | `pixie-pir/src/lib.rs` | LWE | `n=1728, q=2^32, η=2, p=2^8, Δ=2^24` |
| Base OT | `pixie-pqot` | Module-LWE | **ML-KEM-768 (FIPS 203, NIST L3 ≈ 192-bit)** — fine |
| OT-extension | `pixie-otext` | symmetric | correlation-robust SHAKE-256 — PQ by Grover only |

The base OT (ML-KEM-768) and the symmetric extension are standardized / symmetric
and NOT the concern. The two bespoke lattice instances are.

## Why `n = 256` is the weak link (HISTORICAL — superseded by the estimator run above)

Core-SVP hardness scales, very roughly, with the ratio `n / log2(q)` (dimension vs
modulus bits) at fixed noise rate. Comparing to a known anchor:

- **ML-KEM-512** (≈118-bit classical / ~106 quantum): effective `n = 512` (k=2·256),
  `q = 3329` ⇒ `n/log2 q ≈ 512 / 11.7 ≈ 44`.
- **`F_s`**: `n = 256`, `q = 2^16` ⇒ `256 / 16 = 16`.
- **BFV OLE**: `n = 256`, `Q = 2^50` ⇒ `256 / 50 ≈ 5.1`.

Both bespoke instances sit FAR below the ML-KEM-512 anchor's ratio. The BFV OLE is
the worst: a single ring of `n = 256` at `Q = 2^50` with small noise (`η_e = 3`,
`α = σ/Q ≈ 2^-48`) is a high modulus-to-noise ratio at low dimension — the regime
where primal/dual lattice attacks are cheapest. A rough core-SVP read puts it well
under 128-bit (plausibly 60–90-bit), and `F_s` (LWR error `q/2p = 128`, `α ≈ 2^-9.8`)
similarly under 128-bit. These are the crate authors' own "working start" caveat,
now quantified directionally.

`F_s` has an additional aggravator: it is a PRF, so an attacker obtains a **chosen,
unbounded** number of Ring-LWR samples `(a_x, ⌊a_x·s⌉_p)` (one per queried number),
strengthening the attack versus a few-sample KEM.

## Recommendation (HISTORICAL — DONE; see STATUS above)

1. **Raise the dimension to `n = 512` (min) or `n = 1024`** for both `F_s` and the
   BFV OLE. This is the primary lever; it lifts `n/log q` into the ML-KEM-512+ band.
   Cost: `F_s` presence_id derivation and the OLE ciphertext (`Ct::BYTES`) grow
   ~2–4×; the OLE `ringq_mul` is `O(n^2)` so ~4–16× slower (schoolbook — switch to
   NTT if it bites). `presence_id` stays 32 bytes (it is `SHAKE(F_s[..k])`), so the
   directory format is unaffected — only the on-device/backend eval cost changes.
2. **Consider lowering `Q`** for the OLE (e.g. `Q = 2^40`) once the exact decryption
   bound `‖e·s‖ < Δ/2` is re-checked at the new `n`; a smaller `Q` at higher `n`
   improves the ratio.
3. **Run the SageMath `lattice-estimator`** (Albrecht et al.) on the final
   `(n, q, σ)` for both instances, targeting ≥128-bit core-SVP (classical) and
   confirming the quantum (core-SVP β/√2) margin. Pin the estimator output in this
   doc. THIS is the remaining hard gate; the crate constants stay "working start"
   until it passes.

## Gate 4 — Rust↔Swift determinism (SATISFIED by construction)

There is exactly ONE `F_s` implementation: the `pixie-oprf` Rust crate. iOS does
not reimplement it — it calls the identical compiled Rust through the FFI
(`pixie-mobile-ffi::discovery`, in `PixieMobileFFI.xcframework`). So the
"cross-language reimplementation drifts" failure mode does not exist: `hash_to_ring`,
the negacyclic `ring_mul`, `round_p`, and the SHAKE-256 compress are the same bytes on
backend and device.

- **Pinned anchor:** `pixie-oprf`'s `presence_id_golden_vector` test
  (`presence_id("+15551234567")` under the all-zero seed = `914b79a3…`). Any change to
  the derivation breaks it in CI.
- **End-to-end confirmation:** the on-device onboard reproduced the full chain from
  Swift — Alice's obliviously-derived `presence_id` matched phone-verify's direct
  `F_s` cert (the publish's cert-vs-request check passed) and landed a 32-byte row in
  `discovery_inboxes`. If a native Swift `F_s` is ever added (it should not be), it
  MUST match the golden vector above.

The one genuine cross-language surface is E.164 **normalization** (Swift
`PhoneHashing.normalize`), which must produce identical bytes for the discovery
lookup and the phone-verify request; both go through that single normalizer, and the
on-device publish confirmed consistency.

## Status

- ML-KEM-768 OT + symmetric OT-extension: **OK** (standardized / symmetric).
- `F_s` Ring-LWR (`N=512`), BFV OLE (`M=4096`), FrodoPIR (`n=1728`): **estimator-signed
  off** — all clear the strict quantum core-SVP ≥128 bar; `estimate.py` gates it and
  the dimensions are pinned in crate unit tests. (Remaining pre-prod hardening is
  malicious-security — KOS OT-extension check + verifiable-OPRF — tracked separately,
  not a parameter issue.)
- No functional change to `presence_id` format (32-byte `SHAKE(F_s[..32])`), so the
  re-parameterization is an internal eval-cost change, not a directory flag-day.
