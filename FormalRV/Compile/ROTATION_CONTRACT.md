# Exact symbolic rotation contract

The QPPM and QEC primitives retain an exact abstract rotation. For a resolved ordered
Pauli product `P`, Boolean sign `negative`, and natural exponent `e`, define

```
θ = if negative then -(π / 2^e) else π / 2^e
U = cos(θ) I - i sin(θ) P
ρ ↦ U ρ U†
```

The operation has one output branch and preserves the complete incoming classical store.
Its product order and repeated factors are retained. Equal addressed logical ports must
have the same Pauli kind; different logical indices of one code block are different ports.
The common checker recomputes this condition after evaluation. `commuting=required` is
accepted when the evaluated condition holds, and a forged `commuting=proved` is insufficient.

## Proof interfaces

- `RotationMatching.accepted_iff` characterizes local checker acceptance: the entire grounded
  axis, sign, exponent, magic count and both bands agree with the independently evaluated
  source; rounds equal the positive declared code distance; bands are ordered; the nonempty
  axis satisfies the factorwise commutation contract. `metadata` also preserves record bindings.
- `RotationPrimitive.intertwines`, `unitary`, `trace`, and `preserves` transport the exact
  unitary through an encoder and prove trace and codespace preservation for every real angle.
- `CanonicalRotation.correct` gives the source instrument for every source context and fuel.
- `DynamicFileQuantum.certify` uses these laws in the same structural, layout, preparation,
  cursor, observation and probability pipeline as measurements and injection. Whole-file scope
  checks bound and separate the explicitly reserved rotation bands from other protocol bands.
- `CertifiedRotationInstrument.correct` connects actual certified QEC execution to that exact
  source instrument. `SelectedRotationInstrument.correct` projects it to any selected data
  subsystem, including inputs entangled with unselected spectators.
- `RotationCertificate.generated` covers actual positive/negative XYZ and cancelling YY
  compiler exports for **every natural exponent**, without enumerating exponent samples.
  `RotationInstrumentControls.qec_instrument` applies the result to arbitrary three-qubit inputs.
- `RotationPortControls` checks actual unresolved-alias and high-rate LP2 exports.
  `RotationMutationControls.no_quantum_receipt` excludes nine corrupted actual exports at the
  audit environment, for every proposed width, capacity, placement and inventory. The generic
  matcher theorem, separately, applies to all environments.

## Service and implementation boundary

This is an exact service specification, not a finite magic-state synthesis theorem. The
specified workspace is internal to that service; its implementation must initialize, use and
return/discard workspace so that the data channel above holds. The source magic count and
workspace bands are checked resource metadata, not a proof that an arbitrary angle can be
synthesized using that many finite magic states. A later approximate implementation must state
and prove its error bound. Geometry, noise thresholds and factory fidelity are outside M4.

The proof connects independently expanded source/target ASTs. Universal loop/call resource
rebasing and producer coverage remain open, as do raw-parser/ordinary-command certification and
the OCaml implementation refinement. Legacy flat file certification remains narrower;
use the common dynamic producer for exact `ppmrot`.

## Bugs found by regeneration

R1 previously retained rotation bands while omitting them from allocation cursors/header
bounds. Both physical and record rebasing walks also omitted rotation bands. These are now
accounted for; later generated allocations start after the service reservations. QEC totals
also retain the rotation's addressed code blocks and service workspace. The corpus regeneration
helper now uses the existing guarded atomic replacement instead of truncating an open artifact.

The corrected accounting exposes three pre-existing missing loop bounds in
`Shor/Shor.qppm` and `Shor/ShorLegacy.qppm` (and the since-removed `Shor_LP2.qppm`): their
`qftInv` rotation workspace depends on `synthAnc[i-s+2]` (or `i-t+2`). No proved dominating
pitch is supplied for those table reads. They are explicitly refused instead of allocating
zero workspace. Their previous QEC files were not regenerated or certified by this review.
A sound symbolic resource bound/summary with a proof of its rebasing/freshness is required;
restoring these examples must not reinstate the omitted accounting or guess a table maximum.
