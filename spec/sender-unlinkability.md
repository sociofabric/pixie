# Sender unlinkability to the relay (S7)

## What the relay sees today

The outer envelope carries a 16-byte `cert_id` and a single-use rate-limit token.
The sender's real identity (pubkey, `user_id_hash`) lives INSIDE the sealed
payload — the relay never sees it. So the relay already cannot tie a message to an
account. It can, however, see a **stable `cert_id`** for the life of a cert and use
it to CLUSTER a sender's messages (a pseudonym, not an identity).

`cert_id` is load-bearing for the relay: it is the CRL key (revocation) and the
anomaly-meter key (B5). It cannot simply be dropped.

## What S7 changes (per-pair certs)

Under Option C, the client mints a **distinct cert per conversation** (cached by
the local channel key, which is never transmitted — `CredentialStore.pairCredentials`).
The relay then sees an **independent `cert_id` per conversation**, so it can no
longer link a sender's different conversations to one another. Within a single
conversation it already sees the shared pair subject, so per-conversation
clustering by `cert_id` reveals nothing new.

Cost: one extra cert per active conversation (each renewed at 50 % TTL). Cert
minting is an Ed25519 + ML-DSA sign at credential-svc; bounded to active pairs.

## Residual (honest)

- **Within one conversation**, the relay still sees `{pair_subject, cert_id}`
  together — but the pair subject already groups those messages, so this is not new
  information.
- The **number of distinct `cert_id`s** a device presents ≈ its number of active
  conversations, which is itself a coarse signal (how social the pseudonym is).
- credential-svc sees the mint volume (but not identity — its ledger stores
  `user_id_hash`, never the raw account).

## The full redesign (not built)

True Signal-style sealed sender removes `cert_id` from the outer envelope entirely
and moves ALL relay-side abuse control onto the single-use rate-limit token
(already anonymous + unlinkable), with revocation enforced at credential-svc (a
revoked account can't mint fresh tokens) rather than by a per-message CRL lookup.
That is an envelope-format + admission-path change and is the recommended next step
for full sender unlinkability; per-pair certs are the low-risk interim that removes
cross-conversation linkage without touching the admission path.
