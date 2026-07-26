# `ice_candidate` envelope vector (v2)

A trickled ICE candidate for the call; same `call_id` 16 × 0xca.

Files: `ice_candidate.payload.cbor`, `ice_candidate.inner.cbor`, `ice_candidate.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0x77, `type_tag` `"ice_candidate"`, `created_at` 1_731_700_306, `ttl_secs` 120.

`IceCandidate`:
- `call_id`: 16 × 0xca
- `candidate`: a `srflx` candidate line
- `sdp_mid`: `"0"`
- `sdp_mline_index`: 0

Conformance: `payload.tag() == TypeTag::IceCandidate`; `sdp_mid == "0"` and `sdp_mline_index == 0`.
