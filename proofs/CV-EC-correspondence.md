# CryptoVerif ↔ EasyCrypt correspondence for the CDH handshake

Two computational proofs of the same wire protocol (`protocol/deniable-handshake.md`)
live in this tree: the fast CryptoVerif gate `cdh.cv` and the deep EasyCrypt
development `ec/`. This note states, precisely, how they relate — the "CV–EC
linkage."

## Why a document, not a CV2EC export

CV2EC (Blanchet et al., CSF 2024) mechanically exports a CryptoVerif proof into
EasyCrypt. It is **not the right tool here**, for two reasons:

1. **Not installed** in this environment (only `cryptoverif` 2.12; `cv2ec` absent).
2. **The two models are deliberately different abstractions of the same protocol**,
   so a mechanical export of `cdh.cv` would produce the *weaker* CryptoVerif model,
   not the EasyCrypt development. Specifically `cdh.cv` is **conservative**:
   - it drops `ss_E` from the modeled key schedule — the ROM is keyed
     `Hd(ss_H, ss_R, H, label)`, `ss_E` bound only in the transcript `H`
     (`cdh.cv` header: "HKDF(ss_H, ss_R [, ss_E], …)"), and
   - it models HKDF as a **random oracle** (`ROM_hash_4`), not a PRF.

   The EasyCrypt development instead models the **full 3-secret schedule**
   (`k_sess = KDF(ss_H, ss_R, ss_E ; …)`, `cdh_proto.ec`) with HKDF as a **PRF**
   (further decomposed to Extract-dual-PRF + Expand-PRF, `hkdf_decomp.ec`), which is
   what makes forward secrecy *stateable* and keeps the proof post-quantum sound.

So the linkage is a **subsumption**: everything `cdh.cv` proves computationally, the
EasyCrypt development also proves — under a fuller model and weaker (standard-model)
assumptions — plus forward secrecy and deniability that `cdh.cv` cannot express.

## Property-by-property correspondence

| `cdh.cv` proved property | EasyCrypt witness | Relationship |
|---|---|---|
| `RESULT Proved secrecy of k_session` (2-secret, ROM, no corruption) | `cdh_eck_game.ec` / `cdh_eck_game_hr.ec` `eck_secure_{E,H,R}`; `cdh_fs_full.ec` `forward_secrecy` | **Strengthened.** EC proves `k_session ≈ random` even when TWO of the three secrets are corrupted; secrecy (no corruption) is the a-fortiori case. `cdh.cv`'s conservative "ss_E dropped" view corresponds exactly to EC's `eck_secure_H` / `eck_secure_R`, where `ss_E` is revealed. ROM → PRF. |
| `inj-event(CalleeAccept(dka,h)) ⇒ inj-event(CallerRun(dka,h))` | `cdh_auth_inj.ec` `accept_is_honest_or_forgery` + `distinct_cid_distinct_transcript` | **Same property.** A verifying tag is uniquely the honest tag (MAC determinism), and distinct correlation-ids give distinct transcripts (injectivity); a spurious accept is a SUF-CMA forgery. |
| `inj-event(CallerAccept(dkb,h)) ⇒ inj-event(CalleeRun(dkb,h))` | `cdh_auth_inj.ec` (symmetric: `tauB` side) + `cdh_auth_bind.ec` (re-encapsulation closed by MAL-BIND-K-CT, independently of transcript CR) | **Same + hardened.** EC adds a KEM-binding defense for the re-encapsulation path that `cdh.cv` gets from the ROM. |
| — (not expressible in `cdh.cv`) | `cdh_fs_slots.ec` / `cdh_eck_*` forward secrecy + eCK; `cdh_deniability.ec` **perfect** deniability | **Beyond CV.** FS needs `ss_E` in the key + corruption oracles (dropped in `cdh.cv`); deniability is an `equiv`, not a trace property. |

## Assumption-base correspondence

| | `cdh.cv` | EasyCrypt |
|---|---|---|
| KEM | X-Wing IND-CCA2 | X-Wing IND-CCA (`kem.ec`; = stdlib IND-CCA, `kem_stdlib_bridge.ec`) + MAL-BIND-K-CT |
| KDF | HKDF as **ROM** | HKDF as **PRF**, decomposed to Extract-dual-PRF + Expand-PRF |
| MAC | HMAC SUF-CMA | HMAC SUF-CMA + determinism (for perfect deniability) |
| Transcript | SHA-256 (implicit in ROM) | SHA-256 collision-resistance (`transcript_inj`) |

The EasyCrypt assumption base is **weaker** (standard-model PRF, not ROM) yet proves
**more** — the honest direction of the harvest-now-decrypt-later argument.

## Bottom line

`cdh.cv` remains the fast regression gate (`make formal`, seconds). The EasyCrypt
development (`make ec`) is the deep proof: it subsumes `cdh.cv`'s two computational
properties and adds forward secrecy (eCK), deniability (perfect), and the HKDF
decomposition — a strict superset, mechanically checked, under weaker assumptions.
The mechanized link is `ec/cdh_cv_link.ec` (`cv_secrecy_in_ec`).
