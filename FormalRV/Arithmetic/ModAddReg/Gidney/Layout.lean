/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Layout
  ────────────────────────────────────────────
  ONE certificate: the emitted `EGate`'s wire indices stay inside the declared width.

  STATIC.  It never mentions `EGate.applyNat`, `targetDecode` or `Spec.eval` — which is what lets a
  lowering or space consumer import layout without importing semantics.

  ## Why this is its own module

  REFACTOR_PLAN_SPEC_DRIVEN §B2 records that the pilot's analogous acceptance criterion was
  VIOLATED as first written: Cuccaro's cost path reached well-typedness by projecting it out of the
  *correctness* bundle, so "cost imports no semantics" was false.  The fix there was to extract
  typing into its own leaf that both cost and functional import.  Here that extraction is free —
  `gidneyModAddRegMeasured_boundedBy` is already a standalone theorem — so the criterion holds by
  construction rather than by repair.
-/
import FormalRV.Arithmetic.ModAddReg.Gidney.Def

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.BQAlgo (adder_n_qubits)
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured_boundedBy)

/-- **LAYOUT SAFETY** — every emitted instance is bounded by its declared width
`adder_n_qubits (bits+1) + 1`.

★ Stated at `Config.LayoutPre` — `1 ≤ bits` and NOTHING else.  That is not a convenience: it is
what lets a lowering or space consumer obtain a wire bound without producing a domain proof.  The
hypothesis is used exactly once, to write the width in the `n+2` form the re-homed theorem is
stated at. -/
theorem gidney_layoutSafe : LayoutSafe gidneyImpl := by
  intro c hpre
  obtain ⟨n, hn⟩ : ∃ n, c.spec.bits = n + 1 :=
    ⟨c.spec.bits - 1, by have : 1 ≤ c.spec.bits := hpre; omega⟩
  show FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy
    (adder_n_qubits (c.spec.bits + 1) + 1)
    (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured
      c.spec.bits c.spec.modulus)
  rw [hn]
  exact gidneyModAddRegMeasured_boundedBy n c.spec.modulus

/-- **SPACE** — the block fits in `3·bits + 6` wires.

Deliberately separate from `LayoutSafe`: a space estimate should not drag in a well-formedness
predicate, and `Contract.SpaceBound` is a layout fact with no typing attached. -/
theorem gidney_spaceBound (c : Config) :
    gidneyImpl.layout.width c = 3 * c.spec.bits + 6 := by
  show adder_n_qubits (c.spec.bits + 1) + 1 = 3 * c.spec.bits + 6
  simp [adder_n_qubits]
  omega

end FormalRV.Arithmetic.ModAddReg.Gidney
