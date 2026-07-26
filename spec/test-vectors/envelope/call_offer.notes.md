# `call_offer` envelope vector (v2)

First of four call_* vectors modeling one call: offer → answer → ICE → end. All share `call_id` 16 × 0xca.

Files: `call_offer.payload.cbor`, `call_offer.inner.cbor`, `call_offer.envelope.cbor`.

Outer envelope: `envelope_id` 16 × 0x55, `type_tag` `"call_offer"`, `created_at` 1_731_700_300, `ttl_secs` 120.

`CallOffer`:
- `call_id`: 16 × 0xca
- `sdp`: a minimal audio SDP offer (`a=setup:actpass`)
- `offered_at`: 1_731_700_300

Conformance: decode + verify as `post`; `payload.tag() == TypeTag::CallOffer`; `call_id == 16 × 0xca`.
