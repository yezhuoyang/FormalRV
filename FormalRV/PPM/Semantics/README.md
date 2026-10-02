# FormalRV/PPM/Semantics — what PPM programs *mean*

The semantic layer of the PPM (Pauli-product-measurement) stack: it gives the operational
(Gottesman stabilizer-tableau) and state-vector meaning of Pauli-product measurements, the
measurement-and-correct magic gadgets, and the bridges that connect a compiled PPM program
back down to `Gate.applyNat` Boolean-function correctness. This is the `Semantics` slice of the
PPM layering `Syntax < Semantics < Rules < Compiler < …` — it defines *meaning*, not counts,
compilation, or QEC. Aggregator: [../Semantics.lean](../Semantics.lean).

## Canonical entry points

- **Program executor (the operational semantics).** `run` / `stepStmt` / `ExecState` in
  [ProgramSemantics.lean](ProgramSemantics.lean) — steps a `PPMProg` by *reuse* of the proven
  Gottesman update, parametrized by an outcome stream `ω : Nat → Bool`. The semantics↔resource
  reconciliation theorems `run_outs_length` / `run_magicT` prove the independent counters
  predict every trace (namespace `FormalRV.PPM.Prog`).
- **Gottesman PPM update.** `apply_PPM_pos` / `apply_PPM_neg` in
  [PPMOperational.lean](PPMOperational.lean) (namespace `FormalRV.Framework.PPMOp`); the
  *general* (parametric) projective-measurement laws `apply_PPM_pos_mem` / `apply_PPM_neg_mem`
  and rank-preservation `apply_PPM_pos_length` live in
  [PPMSemanticsGeneral.lean](PPMSemanticsGeneral.lean).
- **State-vector denotation ⟦·⟧.** `pauliProj` / `corrOp` / `gadgetDenote` in
  [PPMDenote.lean](PPMDenote.lean) — the four PVM laws (`pauliProj_idem/_herm/_resolution/_orthogonal`)
  and the compositional measurement-and-correct denotation (namespace
  `FormalRV.PPM.Semantics.PPMDenote`; header claims axioms ⊆ `{propext, Classical.choice, Quot.sound}`).
- **Magic-gadget channel.** `tChannel_eq_unitaryChannel` in [GadgetChannel.lean](GadgetChannel.lean)
  — the T gadget's data channel equals the unitary channel `U ρ U†` (GAPs 1–4); CCZ is delivered
  only on the `000` branch (header-scoped).

## Map

- [ProgramSemantics.lean](ProgramSemantics.lean) — the program executor `run` (by reuse) + resource reconciliation.
- [SelectedMeasurement.lean](SelectedMeasurement.lean) — the record-selected Pauli product (`Z q[b]^m[k]`) as the ground `measure` of the selected factors; proved equal to `measureSel` (one selector) and `measureSel2` (two, the twisted CCZ readouts); `mergebatch` slice disjointness and R2's ladder ordering. Leaf module, not in the aggregator.
- [PPMOperational.lean](PPMOperational.lean) — Gottesman stabilizer update, decidable, no Mathlib.
- [PPMSemanticsGeneral.lean](PPMSemanticsGeneral.lean) — parametric measurement laws (not just `by decide`).
- [PPMDenote.lean](PPMDenote.lean) — ℂ-matrix denotation + PVM projector algebra + T-gadget denotation.
- [GadgetChannel.lean](GadgetChannel.lean) — Kraus-channel proof that the T gadget realizes its unitary.
- [LogicalState.lean](LogicalState.lean) — `Pauli.toMatrix` / `PauliString.toMatrix` matrix model + the [[4,2,2]] surgery-CNOT scaffold (namespace `FormalRV.BQCode`).
- [StabilizerBasisBridge.lean](StabilizerBasisBridge.lean) — Gottesman–Knill foundation: `encodeBasisState` + Z-measurement determinism (`encode_Z_nondisturbing`).
- [CircuitToPPMObservationBridge.lean](CircuitToPPMObservationBridge.lean) — honest Boolean-basis model `basisPPMSemanticsModel` + `basisRefinesApplyNat`.
- [CircuitToPPMSemanticBridge.lean](CircuitToPPMSemanticBridge.lean) — refinement interface `PPMRefinesApplyNat` transferring `Gate.applyNat` postconditions to PPM.

## Naming

Load-bearing tokens (Measured/Rev/Coherent/Weld/Clean, PPM) are defined once in the repo-root
[GLOSSARY.md](../../../docs/reference/GLOSSARY.md); don't re-explain them. Namespaces here are historically mixed
(`FormalRV.PPM.Prog`, `FormalRV.PPM.Semantics.*`, and legacy `FormalRV.Framework.*` /
`FormalRV.BQCode`) — grep the file header for the exact one before `open`ing.

## Status

Per-file headers carry their own honest-scope boundaries; the parent [../README.md](../README.md)
("Honesty boundaries") owns overall status — notably that `LogicalState.Code4Code4_surgery_implements_logical_CNOT`
currently holds by `rfl` at the *placeholder* (identity) layer and is structurally committed but
operationally empty. Do not cite it as a verified logical CNOT.

## Related

- [../Syntax/](../Syntax) — the PPM IR + Pauli-frame algebra these semantics interpret.
- [../Magic/](../Magic) — the T/CCZ/GidneyAND gadgets that `PPMDenote`/`GadgetChannel` reuse.
- [../../QEC/LatticeSurgery/](../../QEC/LatticeSurgery) — the surgery layer `StabilizerBasisBridge` imports.
