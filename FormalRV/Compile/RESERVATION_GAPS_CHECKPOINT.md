# Reserved intervals with no active instruction — 2026-09-19

This is an R2/R3 proof-interface repair, not a newly discovered native allocation defect.
The native `Rules1.lower_step` parameter-conditional case reserves the first arm and then the
second arm. It emits two zero-or-one-trip loops. Thus one emitted loop is empty for any
particular parameter value, while the following instruction still starts after both reservations.

The existing `ParameterGap.qppm` example is a concrete instance. It reserves logical slot 0
for T, slot 1 for Y+, and slot 2 for a later T. At `n = 0` slot 1 is unused; at positive `n`
slot 0 is unused. The source and existing saved target are unchanged. A fresh native export
has the same QEC SHA-256:
`FD8CD1A63511BBB276F5CFECFDB2B3C80AF926E069525D0099712513F9D36EC7`.

Previously `ReservationTraversal.Derivation.skip` required equal start and finish cursors.
Atoms could absorb slack, but a skipped arm could not carry its entire reserved interval.
Consequently exact cursor composition was not expressive enough for this native rule.

The new `reserve` constructor widens an existing derivation with explicit coordinate-wise
lower and upper bounds. `Windows.widen` proves that every allocation remains bounded and
pairwise disjoint. The existing `Derivation.windows`, `ReservationProducer.complete` and
public checker signatures are preserved; the producer's executable algorithm is unchanged.
`optional` composes the native zero-or-one-trip encoding, including its zero-trip case.
No allocation, measurement, decoder or service cost is invented for an inactive arm.

`Examples/ResourceComposition/ParameterGap.lean` independently reads the actual source/QEC
files and uses this rule to derive public resource-checker acceptance for every natural `n`
and every call-fuel value. Its negative control removes logical slot 2 and requires rejection
for both outcomes. This is allocation correctness; the earlier quantum example remains separate.

Validation logs are under `compiler/_scratch`:

- `reservation-gaps-traversal.log`: all 13 clean gates accepted.
- `reservation-gaps-native.log`: native export succeeds; saved QEC matches exactly.
- `reservation-gaps-compatibility.log`: normal Lake build passes all 3,983 jobs, including
  the unchanged public resource checker, native leaf/call windows, and loop windows.
- `reservation-gaps-proof-final.log`: the all-natural-parameter allocation derivation passes.
- `reservation-gaps-example.log`: initial direct check ran during dependency rebuilding and
  reported a missing object file; it is not proof evidence. The intermediate proof check also
  exposed a missing import and a reflected-definition simplifier issue; both were fixed before
  the accepted allocation proof. Final whole-file validation is recorded below.
- `reservation-gaps-example-final.log`: normal Lake build passes (3,973 jobs), including all
  **eight clean gates**: source/target reading, actual decoding, allocation derivation, header,
  uniform public-checker acceptance, their same-file conjunction, and both insufficient-capacity
  controls. An intermediate capacity proof needed constant-expression reduction before `decide`;
  the final proof includes that reduction and contains no placeholders or extra axioms.

The accepted example is imported by the root module and explicitly rechecked in
`ReviewQecExamples.ps1`. The complete root/release script was not run; its known broader
release obligations are unchanged.

This removes a concrete obstruction to general native-plan composition. The full structural
induction, relocation/decoding connection, remaining service connections and release matrix
are still open. The overall engineering estimate remains 96%; this checkpoint is not M5 closure.
