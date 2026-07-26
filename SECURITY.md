# Security policy

## Reporting

Use **[GitHub private vulnerability reporting](https://github.com/sociofabric/pixie/security/advisories/new)**
— the *Report a vulnerability* button under this repository's Security tab.

It is enabled on this repository and it is the channel we prefer, for reasons
that are yours as much as ours: the report is private to you and the
maintainers until we publish, attachments and follow-up live with the report
instead of scattering across a mail thread, and it needs no key exchange to
avoid sending a live finding in cleartext.

If you would rather not use GitHub at all, open a public issue saying only that
you have something to report — no detail — and a private channel will be
arranged.

Please include what you need to make the finding reproducible: the file or
protocol step, the assumption you think is violated, and — for a proof — the
model and the query.

## What is in scope

- Anything in `spec/`: a protocol flaw, an under-specified step that admits an
  insecure implementation, or a mismatch between a document and
  `spec/envelope.cddl`, which is authoritative for the wire format.
- Anything in `proofs/`: an unsound model, a query that does not establish what
  its comment claims, a vacuous proof, or an assumption that does not hold for
  the real protocol.
- Anything in `vectors/`: a vector that disagrees with the spec.

**Breaks in the proofs are the most valuable thing you can send.** A model that
proves the wrong theorem is worse than no model, and it is exactly the failure
an outside reader is best placed to catch.

## What is not in scope here

The app, the relay, and the implementation crates are not published, so they
are not reportable through this repository. If you have found something in the
running service, mail the same address — it is in scope for us, just not for
this repo's issue tracker.

## What to expect

- Acknowledgement within a few days.
- An assessment, and where we agree, a fix in the upstream repository that
  appears here on the next sync.
- Credit in the commit and in any advisory, unless you prefer otherwise.

This is a small project without a bounty programme. What is offered is a
serious reading of your report and public credit for it.

## Disclosure

Please give us 90 days before publishing, or less by agreement if a fix lands
sooner. If a report is not acknowledged within 14 days, treat that as a failure
on our side and disclose as you see fit.
