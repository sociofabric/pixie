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
  "received_at": 1785009488,
  "version": 4,
  "envelope_id": "0272f04e8793fe24aa97861ea92f6091",
  "to": "5d85167a1a48bcf645103cc82c295eb4fa0cd8f7c54581c52fd50f20666c5616",
  "wake_class": "Alert",
  "created_at": 1785009488,
  "ttl_secs": 60,
  "cert_id": "c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0",
  "token": {
    "scheme": 2,
    "key_id": "0101010101010101",
    "nonce": "47c1d3e40c747e27baa4274fbd083133b6667a0c94a5e37e963221ef268c0cc3",
    "token": "3844e61f08d98e1cd8de0e7f02fe66856620b6192e71712f8672af5b9e671ac4"
  },
  "sealed_payload": {
    "len": 3694,
    "sha256": "e3238be30f9161349800fab86a8ad4a02e390f0e920f16b60c581600fba617b9"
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

## Reproducing it

```bash
make dev-infra
PIXIE_OBSERVE_PATH=/tmp/cap.jsonl \
  cargo test -p relay-svc --test ws_intake -- --include-ignored capture
python3 open/bin/render_observation.py /tmp/cap.jsonl
```

## Licence

This capture is **CC0-1.0** — public domain, no attribution required.
JSONL carries no comment syntax, so this section is the marking.

The script is `capture_relay_eye_view_of_a_conversation`; the recorder is
`relay-svc/src/observe.rs`. Both are in the private repository — which is
itself a limit of this artifact, and the reason it complements the proofs
rather than replacing them.
