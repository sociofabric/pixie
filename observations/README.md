# What the relay actually saw

A recording of one conversation as the relay experienced it. Produced by
the recorder in relay-svc, which serialises the envelope struct the
admission pipeline holds and nothing else, then rendered here beside what
the two people were actually doing.

The left column is the truth. The right column is everything the server
got. Read them against each other.

## The conversation, and the record of it

| # | what happened | what the relay recorded |
|---|---|---|
| 1 | Alice → Bob: post “tomatoes are in” | `to`=inbox&nbsp;of&nbsp;Bob<br>`wake_class`=**Silent**<br>3687&nbsp;sealed&nbsp;bytes |
| 2 | Alice → Bob: 1:1 message “still on for Saturday?” | `to`=inbox&nbsp;of&nbsp;Bob<br>`wake_class`=**Alert**<br>3694&nbsp;sealed&nbsp;bytes |
| 3 | Bob → Alice: delivery ack (no content) | `to`=inbox&nbsp;of&nbsp;Alice<br>`wake_class`=**Ack**<br>3664&nbsp;sealed&nbsp;bytes |
| 4 | Bob → Alice: 1:1 message “yes — 2pm?” | `to`=inbox&nbsp;of&nbsp;Alice<br>`wake_class`=**Alert**<br>3684&nbsp;sealed&nbsp;bytes |
| 5 | Alice → Bob: delivery ack (no content) | `to`=inbox&nbsp;of&nbsp;Bob<br>`wake_class`=**Ack**<br>3664&nbsp;sealed&nbsp;bytes |
| 6 | Alice → Bob: call offer (SDP offer) | `to`=inbox&nbsp;of&nbsp;Bob<br>`wake_class`=**Voip**<br>3686&nbsp;sealed&nbsp;bytes |
| 7 | Bob → Alice: post twelve photos from the hike | `to`=inbox&nbsp;of&nbsp;Alice<br>`wake_class`=**Silent**<br>3728&nbsp;sealed&nbsp;bytes |

## Every field the relay held

Not a summary — the complete struct. There is no other copy of the
envelope on the server side, and no field below was elided.

```json
{
  "seq": 1,
  "received_at": 1785065580,
  "version": 4,
  "envelope_id": "b0a038a13e4d90963b9140e1d562c575",
  "to": "6c59f5bdb39f85ac5ad0ce6cefb2eacc56e5c8c6448f29d6ab57842d95e43edb",
  "wake_class": "Alert",
  "created_at": 1785065580,
  "ttl_secs": 60,
  "cert_id": "c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0",
  "rate_limit_token": {
    "scheme": 2,
    "key_id": "0101010101010101",
    "nonce": "70588dc13594ca8cb66b7b6a4814e8f7774b1c22259b3111e8dc48ce1f4a7e92",
    "token": "e0a1d680dfbba9da7377bec5592ed108e0c9a6994880a9f0f920ecf146124f7b"
  },
  "sealed_payload": {
    "len": 3694,
    "sha256": "029462931fb1b9e149f37aaa4c4561fa79caa11378435657d65eb979cabab7cf"
  }
}
```

## What is missing from that

- **No sender.** There is no `from` field, and none was removed for this
  page — the wire format has not carried one since v2. Rows 1 and 3 above
  are different people; nothing in the record distinguishes them.
- **No content, and no kind.** `sealed_payload` is opaque; only its length
  and a digest are recorded. The precise message kind travels inside it.
- **No conversation.** Nothing links row 2 to row 4, though they are two
  halves of the same exchange.

## What the relay does learn, stated plainly

- **A routing address** (`to`) and therefore a delivery pattern over time.
- **A coarse wake class.** This capture contains 2× `Ack`, 2× `Alert`, 2× `Silent`, 1× `Voip`. That is the whole
  vocabulary: six values, chosen so the relay can pick a VoIP wake, a
  banner, or silence. It is enough to see *a call started*. It is not
  enough to tell a post from a reaction from a group event — those
  collapse into one class, which is what `envelope_header_privacy.pv`
  proves as an observational equivalence.
- **A `cert_id`** — a pseudonym, constant across this capture because one
  sender minted these. This is the strongest correlation handle the relay
  has, and it is a deliberate, documented residual, not a claim of zero.
- **Sizes and arrival times.** Traffic analysis is outside what any of
  this closes — but it is worth seeing how little size gives up here.
  Across this capture the sealed payloads run 3664–3728 bytes: a spread of
  **64 bytes, 1.7%**. A content-free delivery ack is 3664 bytes; a post
  carrying twelve photos is 3728. The sender certificate dominates the
  envelope, so length is a poor discriminator — not by design, but
  usefully so.

On timing specifically: this capture was produced by a test and spans
0 second(s), so the arrival times here are compressed and say nothing
about real traffic. That is a limit of the recording, not a property of
the system — in production the relay does see arrival times, and that
channel stays open.

## What this is not

This is a recording we produced, so it proves what our relay code does
with a message — not that the binary serving you is that code. Only
attested execution can establish the second thing, and it is not in place
yet. Read this as: *here is the shape of what reaches the server, and here
is how to check it against the spec.*

The recorder is off unless `PIXIE_OBSERVE_PATH` is set, and a relay
running with it on is keeping exactly the metadata log this project
exists to avoid. It is a publication tool.

## What you can check here

The capture cannot be regenerated from this repository: the recorder and
the test harness that drives it live in the private one. That is a real
limit and it is why this artifact complements the proofs rather than
standing in for them.

What it can be checked *against* is published, and that is the useful
audit:

- **Field set.** Every key in `capture.jsonl` should correspond to a field
  the `Envelope` in [`../spec/envelope.cddl`](../spec/envelope.cddl)
  defines as relay-visible. A key here that the schema does not have, or
  a relay-visible field in the schema that never appears here, is a
  discrepancy worth reporting.
- **The absent fields.** There is no `from`, and no message kind. Confirm
  from the schema that the wire has carried neither since v2 and v3
  respectively — the record is not a filtered view of something richer.
- **Wake classes.** Every `wake_class` value should be one of the six the
  schema enumerates. Six is the whole vocabulary; a seventh would mean the
  relay distinguishes more than the specification admits.
- **The sealed payload.** Only a length and a SHA-256 appear. The
  ciphertext itself is deliberately not recorded, so that a capture never
  becomes a decryption target if a sealing key were later compromised.

A disagreement between this file and the specification is a bug in one of
them, and worth a report either way — see
[SECURITY.md](../SECURITY.md).

## How it was produced

A recorder in the relay serialises the envelope struct the admission
pipeline holds, and nothing else, for every envelope it accepts. It is
compiled in but inert unless an environment variable points it at a file:
a relay running with it enabled is keeping precisely the metadata log this
project exists to avoid, so it is a publication tool and not a
deployment option. An integration test then drives the exchange above
through the real WebSocket intake path against live infrastructure.

