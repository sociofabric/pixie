# Test vectors

Known-answer tests for the primitives and protocol steps that carry Pixie's
security claims. Every file is JSON with hex-encoded byte strings.

| file | covers |
|---|---|
| `cdh_v1.json` | the deniable post-quantum handshake (CDH v1) — transcript hash, both HMAC tags, derived session key |
| `discovery_box_xwing_v2.json` | the X-Wing sealed DiscoveryBox used to open a contact handshake |
| `kt_v1.json` | key-transparency inclusion and consistency proof verification |
| `kt_identity_v1.json` | key transparency, namespace I (identity keys and publish authorization) |
| `mldsa65_hybrid_v1.json` | hybrid Ed25519 + ML-DSA-65 signature verify-both |

Envelope round-trip vectors live separately, under
[`../spec/test-vectors/`](../spec/test-vectors/), because they exercise the
wire format rather than a primitive.

## How to use these

The implementation that generated them is not published. These vectors are here
so you can **implement the spec independently and check that you get the same
bytes** — which is the point, and the reason a disagreement is interesting: it
means either your implementation, the spec, or ours is wrong, and all three
outcomes are worth a report.

Read [`../spec/`](../spec/) for the construction each vector exercises. The
domain-separation tags in the vectors are normative; if a tag in a vector
disagrees with a document, the vector and `../spec/envelope.cddl` win.

## Integrity

```bash
sha256sum -c CHECKSUMS.txt
```

`CHECKSUMS.txt` is regenerated on every sync and verified in CI. It establishes
that you have the bytes that were published — not that those bytes are correct.
Only reimplementation shows that.

## Licence

These vectors are **CC0-1.0** — public domain, no attribution required. JSON has
no comment syntax, so this section is the marking. Copy them into your test
suite and ship.
