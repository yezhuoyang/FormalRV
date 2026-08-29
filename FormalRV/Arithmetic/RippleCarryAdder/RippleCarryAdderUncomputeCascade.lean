/-
  FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderUncomputeCascade
  Re-export umbrella for the `UncomputeCascade/` sub-folder, split by sub-topic:
    FrameLemmas → Correctness → WellTypedBackbone
  (the backbone holds `gidney_adder_patched_primitive`). Kept at this path so
  external importers resolve unchanged.
-/
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.FrameLemmas
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.Correctness
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone
-- ★★★ 2026-08-28 — the SAME bounds, TIGHT.  `WellTypedBackbone` fixes every statement at
--   `adder_n_qubits bits = 3*bits+2`, which is TWO WIRES WIDER THAN THE GATE (the width-`w`
--   adder's span is exactly `3*w`, measured).  That slack is what blocks `gLoop2Step`, whose
--   `conditionalAddPNC(n, 3*n+1, …)` needs to slip a flag at `3*n+1` past a width-`n` adder.
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedTight
