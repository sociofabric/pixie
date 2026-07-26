# CDH v1 — Pixie Deniable Discovery Handshake (PQ §4E)

Interactive KEM+MAC deniable authenticated key exchange over **X-Wing**, layered onto the
existing discovery hello→reply flow plus a new ack. Gives **perfect (information-theoretic),
mutual, designated-verifier deniability, immune to a quantum judge**, using only shipped
primitives (X-Wing, HKDF-SHA256, HMAC-SHA256, SHA-256). No split-KEM, no ring signatures.

Design rationale + literature: research memo in the PQ track; ePrint 2025/1090 (the
harvest-now-judge-later break this closes), 2024/120 (K-Waay), 2021/769 (split-KEM origin),
DGK CCS'06 / SKEME (the KEM+MAC deniable-AKE family).

## Why deniable

Today the initiator authenticates via a **transferable, quantum-durable** SenderCert
(hybrid Ed25519+ML-DSA-65) inside the sealed hello. Against a quantum judge that is
non-repudiable evidence of the *key→account* binding. CDH replaces the **proof-of-possession /
conversation authentication** with a symmetric HMAC keyed on X-Wing shared secrets that the
verifier can itself compute — so the verifier is convinced, but can **perfectly simulate the
whole transcript alone**, proving nothing to a third party. Deniability = simulatability, and
the simulation is signature-free and information-theoretic ⇒ no term a CRQC can later check.

## Identity anchors (no new long-term key)

Each device already has a **long-term, directory-published discovery X-Wing keypair**
(`DeviceIdentity.discoveryXWing*`, 1216-byte pubkey). CDH reuses it as the identity anchor —
proving control of it *is* the authentication, and the directory→phone binding is the trust
root. The only new key is a **per-handshake ephemeral X-Wing keypair** (`ek_A`, caller-side)
for forward secrecy, erased on completion.

## Notation

- `DK_A`,`DK_B` (1216B): caller/callee long-term discovery X-Wing pubkeys. `dk_A`,`dk_B` secrets.
- `ek_A` / `ek_A_pub` (1216B): caller's fresh ephemeral X-Wing keypair.
- `XWing.Encap(pk) → (ss, ct)`: CryptoKit `pk.encapsulate() → (sharedSecret, encapsulated)`;
  Rust `ek.encapsulate() → (ct, ss)`. `ct`=1120B, `ss`=32B. `XWing.Decap(sk, ct) → ss`.
- The **encapsulator learns `ss` without the recipient's secret** — this is what makes the
  verifier able to simulate.

## Three shared secrets (two already produced by the existing seals)

| secret | who computes it | authenticates | FS |
|---|---|---|---|
| `ss_H` = X-Wing ss of the **hello** seal (encap to `DK_B`) | caller (encapsulator) + callee (`dk_B` decap) | **callee controls `DK_B`** | no |
| `ss_R` = X-Wing ss of the **reply** seal (encap to `DK_A`) | callee (encapsulator) + caller (`dk_A` decap) | **caller controls `DK_A`** | no |
| `ss_E` = `XWing.Encap(ek_A_pub)` carried in the reply | callee (encapsulator) + caller (`ek_A` decap) | — | **yes** |

**Requirement on `DiscoveryBox`:** `seal` and `open` MUST expose the 32-byte X-Wing shared
secret to the caller (so the CDH layer can fold `ss_H`/`ss_R` in). Add it to the return of
both — the AEAD wire bytes are unchanged; only the in-process API grows.

## Canonical transcript hash (fixed-length ⇒ trivially cross-language, KAT-pinned)

All fields fixed-length, concatenated in this exact order, no separators/length prefixes:

```
H = SHA-256(
      "pixie:cdh:v1\x00"        // 17 bytes, domain tag + NUL
    ‖ DK_A          (1216)
    ‖ DK_B          (1216)
    ‖ ek_A_pub      (1216)
    ‖ ct_H          (1120)          // hello X-Wing ciphertext
    ‖ ct_R          (1120)          // reply X-Wing ciphertext
    ‖ ct_E          (1120)          // ephemeral X-Wing ciphertext
    ‖ correlation_id  (16)
)
```

Both sides know every field by reply time (callee builds `ct_R`,`ct_E` then `H`; caller has
`ct_H` from its own hello + `ct_R`,`ct_E` from the reply). NOT the current Swift-only JSON —
this canonical binary is the contract-of-record and KAT source (like `sender_cert_preimage`).

## Key schedule (HKDF-SHA256)

```
PRK       = HKDF-Extract(salt = 32×0x00, IKM = ss_H ‖ ss_R ‖ ss_E)      // 96-byte IKM
k_conf_B  = HKDF-Expand(PRK, "pixie:cdh:confirm-B:v1" ‖ H, 32)      // callee→caller auth
k_conf_A  = HKDF-Expand(PRK, "pixie:cdh:confirm-A:v1" ‖ H, 32)      // caller→callee auth
k_session = HKDF-Expand(PRK, "pixie:cdh:session:v1"   ‖ H, 32)      // channel binding (reserved)

tau_B = HMAC-SHA256(k_conf_B, H)      // 32B, carried in the reply
tau_A = HMAC-SHA256(k_conf_A, H)      // 32B, carried in the ack
```

## Wire changes

**`DiscoveryHello`** (still X-Wing-sealed to `DK_B`): **add** `ephemeral_xwing_pubkey`
(`ek_A_pub`, 1216B). Keep everything else (sender_envelope_pubkey, reply_subject,
`reply_discovery_xwing_pubkey` = `DK_A`, correlation_id, card, SenderCert).

**`DiscoveryReply`** (still sealed to `DK_A`): **add** `ephemeral_ct` (`ct_E`, 1120B) and
`tau_b` (32B).

**`DiscoveryAck`** — NEW third message, X-Wing-sealed to `DK_B`, routed to the fresh reply
subject the callee names in the reply (mirrors the 3b anti-phone-linkage pattern):
`correlation_id` (16B) + `tau_a` (32B).

## State machine — who verifies what, when (fail-closed at every MAC)

1. **caller `resolve()`**: gen `ek_A`; seal hello to `DK_B` (obtain `ss_H`, `ct_H`); include
   `ek_A_pub`. Send. *(no authenticator yet — identity is only claimed.)*
2. **callee `answerHello()`**: open hello (obtain `ss_H`); `(ss_E, ct_E) = Encap(ek_A_pub)`;
   seal reply to `DK_A` (obtain `ss_R`, `ct_R`); compute `H`, `PRK`, `tau_B`; send reply with
   `ct_E`,`tau_B`. **Store binding PROVISIONAL** (do NOT commit peer card / user_id_hash yet).
3. **caller `bindReply()`**: open reply (obtain `ss_R`); `ss_E = Decap(ek_A, ct_E)`; recompute
   `H`,`PRK`; **verify `tau_B`** ⇒ **caller authenticated callee** (only `dk_B` yields `ss_H`).
   Commit the contact binding (as today, now gated on `tau_B`). Send ack with `tau_A`.
   Erase `ek_A` secret.
4. **callee `handleAck()`** (NEW): open ack; **verify `tau_A`** ⇒ **callee authenticated
   caller** (only `dk_A` yields `ss_R`). **Commit** the provisional binding from step 2.

Timing: caller authenticates callee at the reply (same moment as today's `bindReply` — no
change). Callee authenticates caller one message later, at the ack (provisional-until-ack).

## SenderCert (v1: unchanged)

Kept as-is inside the hello. It attests *"this key belongs to account X"*, never *"X talked to
Y"* — a static, reusable credential, not bound to this handshake — so it does **not** undermine
*conversation* deniability (a malicious verifier simulating the transcript inserts X's
already-public cert). Follow-on hardening (out of scope for v1): bind `user_id_hash` into `H`
and downgrade the in-hello cert copy to Ed25519-only (classically forgeable ⇒ evidence-free to a
quantum judge), per §4E.

## Formal obligations (extend `formal/`)

`formal/cdh.pv` must discharge: (1) mutual injective agreement (no completion without control of
the peer's long-term secret; freshness from `ek_A`+`correlation_id`); (2) **deniability as
diff-equivalence `Real(A,B) ≈ Sim(B)`** — a malicious callee holding only `dk_B`+public keys
fabricates an identically-distributed transcript (perfect ⇒ quantum-judge-immune); (3) PQ
secrecy + FS of `k_session` (via X-Wing either-half-holds); (4) version/downgrade agreement on
the `v1` domain tags; (5) KCI lemma (compromise of `DK_B` doesn't let a third party be
impersonated *to* Bob). Gate via `make formal`.

## Interop

Every primitive is on both sides (X-Wing S1-KAT-proven, HKDF/HMAC/SHA-256 in CryptoKit + Rust
`hkdf`/`hmac`/`sha2`). Cross-language KAT: `docs/vectors/cdh_v1.json` — fixed seeds for `dk_A`,
`dk_B`, `ek_A`; fixed encapsulation randomness where the crate allows, else hard-code
`ct_H/ct_R/ct_E` + assert both sides derive identical `H`, `PRK`, `tau_A`, `tau_B` from them.
