# Pixie formal-analysis gate (slice S7): ProVerif models of the
# X-Wing DiscoveryBox and the v2 sealed-sender envelope binding.
#
# `make -C formal all` (or `make formal` from the repo root) runs every
# model and FAILS unless each query's verdict matches the checked-in
# expectation exactly.
#
# Why diff-against-expected instead of "grep for false": the models
# contain deliberate expected-FALSE lines — sanity/reachability queries
# ("RESULT not event(SanityA) is false" means the honest protocol run
# is reachable, i.e. the secrecy proofs are not vacuous).  The
# expected/*.expected files pin the intended verdict for EVERY query,
# so both a security regression (true -> false) and a vacuity
# regression (false -> true) fail the gate.
#
# ProVerif output formatting can drift across versions; the expected
# files were generated with the version noted in README.md.  If you
# upgrade ProVerif and only the phrasing (not the verdicts) changed,
# re-read the new out/*.out by hand before refreshing expected/.

PROVERIF ?= proverif
CRYPTOVERIF ?= cryptoverif
EASYCRYPT ?= easycrypt
# The EasyPQC engine (EasyCrypt deploy-quantum-upgrade branch) for the
# machine-checked QUANTUM (pqRHL) proofs. Not on PATH by default — it is a
# bespoke old-toolchain build (OCaml 4.14 / Why3 1.6). See ec-pq/README.md for
# the one-shot build recipe; then `make ec-pq EASYPQC=/path/to/ec.exe`.
EASYPQC ?= easypqc

MODELS := discovery_box_xwing sealed_sender_envelope discovery_box_anonymity \
          envelope_header_privacy \
          cdh cdh_kci cdh_deniability cdh_secrecy kt kt_identity kt_ledger \
          kt_device_authz

# EasyCrypt developments (ec/*.ec).  Deliberately NOT part of `all`: EasyCrypt
# is a heavier, separately-installed toolchain (see ec/README.md), so the 13/13
# ProVerif+CryptoVerif gate must not depend on it.  Run explicitly: `make ec`.
EC_MODELS := kdf_prf kem mac cdh_proto cdh_deniability cdh_fs cdh_fs_cca cdh_fs_full slot_fs cdh_fs_slots cdh_fs_mq hkdf_extract hkdf_expand hkdf_decomp cdh_fs_hkdf xwing_hybrid kem_stdlib_bridge cdh_eck cdh_eck_full cdh_eck_multi cdh_eck_nsession cdh_eck_game cdh_eck_game_hr cdh_eck_game_full cdh_eck_ms_reduce cdh_eck_ms_total cdh_eck_adaptive cdh_eck_ssh_planted cdh_eck_ssh_uptobad cdh_eck_ssr_planted cdh_eck_ssr_uptobad cdh_eck_ss_total cdh_auth cdh_auth_inj cdh_auth_bind cdh_cv_link cdh_envelope_mac discovery_box_cca kt_resolve_soundness lattice_assumptions lbvrf_security envelope_header_privacy discovery_box_anonymity kt_signature_authz hybrid_sig_euf

# EasyPQC (pqRHL) developments — the MACHINE-CHECKED QUANTUM proofs (PQFull
# W4.1 / P6b). These re-prove the load-bearing reduction hops against a
# `quantum module type` (QPT) adversary, mechanizing the QPT-lifting argument
# (ec/QPT-lifting.md) rather than relying on it meta-theoretically. Needs the
# EasyPQC engine (see ec-pq/README.md); run `make ec-pq EASYPQC=<path>`.
EC_PQ_MODELS := slot_fs_qpt prf_qpt mac_qpt sig_qpt aead_qpt lattice_qpt hybrid_qpt uptobad_qpt \
                voprf_fs_qrom voprf_round2_exact

.PHONY: all clean cdh_cv ec ec-pq $(MODELS)

all: $(MODELS) cdh_cv
	@echo "formal: all ProVerif models + the CryptoVerif computational proof verified with the expected verdicts."

$(MODELS): %: %.pv expected/%.expected
	@mkdir -p out
	@echo "== proverif $*.pv"
	@if ! $(PROVERIF) $*.pv > out/$*.out 2>&1; then \
	  cat out/$*.out; \
	  echo "FAIL: proverif errored on $*.pv"; \
	  exit 1; \
	fi
	@grep -E '^RESULT ' out/$*.out > out/$*.results || true
	@if ! diff -u expected/$*.expected out/$*.results; then \
	  echo "FAIL: $*.pv verdicts differ from expected/$*.expected (full output: formal/out/$*.out)"; \
	  exit 1; \
	fi
	@echo "   OK: verdicts match expected/$*.expected"

# CryptoVerif computational proof of CDH v1 (cdh.cv).  Its RESULT format
# differs from ProVerif's: CryptoVerif appends a per-query "up to probability
# ..." bound (game-numbered, so it drifts) to each proved query, and it always
# exits 0 even when a query is unproved.  We therefore pin only the STABLE part
# of each verdict line -- "RESULT Proved <query>" / "RESULT Could not prove
# <query>" with the probability/public-variable tail stripped -- and diff the
# (order-independent, sorted) set against expected/cdh_cv.expected.  As with the
# ProVerif models this catches regressions in BOTH directions: a proved security
# query flipping to "Could not prove", AND a deliberate reachability probe
# (event(...Accept...) ==> false, expected UNprovable) flipping to "Proved" =
# the model went vacuous.  Needs `cryptoverif' on PATH (opam; see README).
cdh_cv: cdh.cv expected/cdh_cv.expected
	@mkdir -p out
	@echo "== cryptoverif cdh.cv  (computational proof: secrecy + injective mutual auth)"
	@if ! $(CRYPTOVERIF) cdh.cv > out/cdh_cv.out 2>&1; then \
	  tail -30 out/cdh_cv.out; \
	  echo "FAIL: cryptoverif errored on cdh.cv"; \
	  exit 1; \
	fi
	@grep -E '^RESULT (Proved|Could not prove)' out/cdh_cv.out \
	  | sed -E 's/ up to probability.*//; s/ with public variables.*//' \
	  | sort > out/cdh_cv.results || true
	@sort expected/cdh_cv.expected > out/cdh_cv.expected.sorted
	@if ! diff -u out/cdh_cv.expected.sorted out/cdh_cv.results; then \
	  echo "FAIL: cdh.cv verdicts differ from expected/cdh_cv.expected (full output: formal/out/cdh_cv.out)"; \
	  exit 1; \
	fi
	@echo "   OK: CryptoVerif verdicts match expected/cdh_cv.expected"

# EasyCrypt computational track (game-based proof of the CDH handshake).  Each
# ec/*.ec must typecheck AND close all its lemmas -- easycrypt exits non-zero on
# any open goal, so a plain exit-code check is a real gate (no expected-verdict
# diffing needed).  Separate from `all` on purpose (heavier toolchain).  Needs
# `easycrypt` on PATH with a why3/SMT backend configured (`easycrypt why3config`;
# see ec/README.md).  STATUS: assumption/foundation layer only -- the full
# secrecy -> FS -> deniability proof is the multi-slice work in ec/README.md.
ec:
	@for m in $(EC_MODELS); do \
	  echo "== easycrypt ec/$$m.ec"; \
	  if ! $(EASYCRYPT) ec/$$m.ec > /dev/null 2>&1; then \
	    $(EASYCRYPT) ec/$$m.ec; \
	    echo "FAIL: easycrypt could not check ec/$$m.ec"; \
	    exit 1; \
	  fi; \
	  echo "   OK: ec/$$m.ec typechecks and all lemmas close"; \
	done

# pqRHL gate: each ec-pq/*.ec must typecheck + close all lemmas under the
# EasyPQC engine (exits non-zero on any open goal — a real gate). Separate from
# `ec` (different engine). Confirms the quantum reductions machine-check.
ec-pq:
	@for m in $(EC_PQ_MODELS); do \
	  echo "== easypqc ec-pq/$$m.ec"; \
	  if ! $(EASYPQC) ec-pq/$$m.ec > /dev/null 2>&1; then \
	    $(EASYPQC) ec-pq/$$m.ec; \
	    echo "FAIL: EasyPQC could not check ec-pq/$$m.ec"; \
	    exit 1; \
	  fi; \
	  echo "   OK: ec-pq/$$m.ec typechecks + all lemmas close (QPT adversary)"; \
	done

clean:
	rm -rf out
