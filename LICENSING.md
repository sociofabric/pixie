# Licensing

**[Apache-2.0](LICENSE) for everything, with one carve-out: the data is
[CC0-1.0](LICENSE-CC0-1.0.txt).**

| path | licence | SPDX |
|---|---|---|
| everything not listed below | Apache License 2.0 | `Apache-2.0` |
| `vectors/` | Creative Commons Zero 1.0 | `CC0-1.0` |
| `observations/` | Creative Commons Zero 1.0 | `CC0-1.0` |

## Why it is split this way

**Apache-2.0 for the spec and the proofs.** `spec/` is not only prose — it
contains a schema (`envelope.cddl`) and a program (`spec/params/estimate.py`),
and Creative Commons recommends against CC licences for software. Apache-2.0
covers documents and code without that awkwardness, and its patent grant is
deliberate: a specification published to be reimplemented should not leave
implementers wondering about patents. That is the entire point of publishing it.

**CC0 for the vectors and the capture.** These are only useful if you can paste
them into your own test suite without a licensing conversation. An attribution
requirement on a test vector is friction with no upside, so there isn't one.
Copy them, ship them, no credit needed.

## Per-file marking

Files that support comments carry an SPDX identifier on their first line, so a
file copied out of this repository still says what it is:

```
(* SPDX-License-Identifier: Apache-2.0 *)   proofs (.ec, .pv, .cv)
# SPDX-License-Identifier: Apache-2.0       tooling (.py)
```

JSON and Markdown carry no header — the formats have no comment syntax that
survives round-tripping, or none at all. For those, this file and the README in
each directory are the statement.

## What is not licensed here

The Pixie iOS app, the relay, the Rust implementation crates, and the agent
runtime are not published, and no licence to them is granted by this repository.
