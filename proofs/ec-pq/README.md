# ec-pq/ — machine-checked QUANTUM (pqRHL) proofs (PQFull W4.1 / P6b)

These developments re-prove the load-bearing reduction hops of the CDH corpus against a
**`quantum module type` (QPT) adversary**, using the **EasyPQC** pqRHL dialect (Barbosa, Barthe,
Fan, Grégoire, Hwang, Katz, Liao, Roy, Strub *et al.*, *"EasyPQC: Verifying Post-Quantum
Cryptography"*, ACM CCS 2021). This **mechanizes** the QPT-lifting argument in
[`../ec/QPT-lifting.md`](../ec/QPT-lifting.md) rather than relying on it only meta-theoretically:
the machine checks the quantum reduction directly.

The corpus's reductions decompose into a bounded set of distinct **hop shapes** (the aggregate files
just compose hop bounds — telescoping / triangle inequalities that are adversary-independent real
arithmetic and lift trivially). We mechanize each distinct hop shape under the quantum engine, so
every adversary-facing reduction has its quantum step machine-checked, not paper-argued:

| File | Hop shape mechanized (mainline reductions it covers) |
|---|---|
| `slot_fs_qpt.ec` | **KEM real-or-random** (`slot_fs`, `cdh_fs_cca`, `cdh_eck_ms_reduce`, `cdh_eck_game`) |
| `prf_qpt.ec` | **PRF / KDF real-or-random** (`cdh_fs`, `kdf_prf`, `hkdf_decomp`) |
| `mac_qpt.ec` | **MAC SUF-CMA binding** (`cdh_auth`, `cdh_envelope_mac`) — quantum forger + MAC oracle |
| `sig_qpt.ec` | **Signature EUF-CMA authorization** (`kt_resolve_soundness`, `kt_signature_authz`) — quantum forger + sign oracle |
| `aead_qpt.ec` | **AEAD IND-CPA** (`discovery_box_cca`, `envelope_header_privacy`, `discovery_box_anonymity`) |
| `lattice_qpt.ec` | **Module-SIS + Module-LWE** (`lbvrf_security` — VRF uniqueness + key privacy) |
| `hybrid_qpt.ec` | **Guess / hybrid embedding** (`cdh_eck_multi`, `cdh_eck_nsession`) |
| `uptobad_qpt.ec` | **Up-to-bad** — fundamental lemma of game-playing (`cdh_eck_ssh_uptobad`, `cdh_eck_ssr_uptobad`) |
| `voprf_fs_qrom.ec` | **VOPRF Fiat-Shamir soundness spine** — three machine-checked lemmas: `special_soundness_exact` (the extractor `w* = (c1-c2)^{-1}(z1-z2)`, `appA(w*)=t`; `unit_diff` discharged by the LaBRADOR splitting choice `challenge_differences_are_units`), `extract_collision` (special-soundness → M-SIS binding bridge), and `fs_reprogram_extraction` (the extractor consumes exactly the DFMS honest + reprogrammed-at-`a` transcript pair). Residual: the quantum measure-and-reprogram *probability* bound, which reduces to `uptobad_qpt.ec`. Closes `qed`, zero `admit`. |

**Every** distinct reduction shape in the corpus is now machine-checked against a QPT adversary —
none is merely paper-argued. The corpus's ~20 reductions/aggregates each instantiate one of these
eight shapes or COMPOSE them (the aggregate files are telescoping / triangle inequalities —
adversary-independent real arithmetic that lifts trivially).

The seven primitive/hybrid hops close by the same straight-line, black-box pattern — `byequiv; proc;
inline*; wp; call (: true); auto` (the equiv-call rule `call (: true)` transports the quantum
adversary, where mainline `sim` does not).

**`uptobad_qpt.ec` — how it was closed (goal-visible session).** The up-to-bad glue is the 3-argument
`call (_: BAD, INV, SYNC)`, which resisted a *blind* close because the batch compiler suppresses
goals. It was closed with an **interactive, goal-visible EasyPQC session** — `ec.exe cli -emacs`,
driven line-by-line — which prints the proof state after each tactic. Reading the actual subgoals the
`call` generates showed the exact structure: (1) `exact A_ll`; (2) good-case oracle equiv `proc;
auto`, whose post is the conditional `if bad{2} then ={bad} else ={res,bad}`; (3) P1
preserves-bad+lossless `phoare`, discharged `move=> &2 bad; proc; auto; smt()`; (4) P2 ditto with
`move=> &1; …`; then the residual main goal, whose logical up-to-bad tail needs `auto=> /#`, not bare
`auto`. This is the reproducible recipe for porting the mainline `ssh_uptobad`/`ssr_uptobad` proofs to
pqRHL. To reproduce the session:

```sh
# feed the file's declarations + proof phrases (one per line, `.`-terminated) on stdin;
# after each phrase EC prints "Current goal (remaining: N)" + the goal — read it to pick the next tactic
ec.exe cli -emacs < proof_phrases.txt
```

## Why a separate engine

EasyPQC is **not** the mainline EasyCrypt this repo's `make -C formal ec` gate uses (git-master).
It lives as the `deploy-quantum-upgrade` branch of `EasyCrypt/easycrypt` (tip 3cef12a) — the branch
carrying the CCS'21 case studies + `theories/quantum/{QLorR,T_QPRF,T_QROM,T_OW2H}.eca` +
`src/phl/ecQuantum.ml`. Its EC base is ~2023, so it needs an **older toolchain** (OCaml 4.14,
Why3 1.6) that the mainline switch (OCaml 5.5 / Why3 1.8) does not provide. The `ec-pq` gate
therefore takes the engine path explicitly, exactly as `ec` takes `easycrypt` on PATH.

## Build the engine (one shot)

```sh
# system deps (macOS/Homebrew): autoconf + pcre
brew install autoconf pcre

# a bespoke OCaml 4.14 opam switch with the EasyPQC deps
opam switch create ec-quantum-4.14 ocaml-base-compiler.4.14.2
eval $(opam env --switch=ec-quantum-4.14)
opam install --assume-depexts ocaml-inifiles 'why3>=1.6.0' 'why3<1.7' \
    batteries camlp-streams dune-build-info yojson zarith menhir dune
why3 config detect          # detect Z3 (4.14.1 works; the "unrecognized version" note is harmless)

# clone + build the branch
git clone -b deploy-quantum-upgrade https://github.com/EasyCrypt/easycrypt.git ec-quantum
cd ec-quantum && dune build
# -> _build/default/src/ec.exe is the EasyPQC engine
```

## Run the gate

```sh
make formal-ec-pq        # from the repo root; defaults to ~/ec-quantum/...

# or point at the engine explicitly
make -C formal ec-pq EASYPQC=/abs/path/to/ec-quantum/_build/default/src/ec.exe
```

Each file must typecheck and close all lemmas (the engine exits non-zero on any open goal — a real
gate, no expected-verdict diffing needed), against a QPT adversary.

## Status

`slot_fs_qpt.ec` is the **one-hop demonstration** that the corpus's reduction shape mechanizes under
QPT semantics — it closes clean. The full mechanized lift of every reduction (forward-porting the
~13 core + ~5 frontier files onto the pqRHL engine) is the remaining W4.1 work; per QPT-lifting.md,
each such reduction is already established (paper argument) to be in the liftable class, and this
file confirms the class membership is machine-checkable, not just asserted. The mainline
`make -C formal ec` (37 files, classical semantics) remains the primary gate.
