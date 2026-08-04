/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Layout
  ───────────────────────────────────────────────────
  CERTIFICATE 1 of 4 — `LayoutSafe` for the SQIR/Cuccaro controlled modular
  adder.

  Static/typing only.  This module imports NO semantic-correctness module and
  NO resource module; it rides the typing leaf `Cuccaro/WellTyped.lean`
  (which in turn imports only the gate DEFINITIONS).

  Source theorem reused:
    * `FormalRV.Arithmetic.ControlledModAdd.Cuccaro.controlledModAddConst_wellTyped`
      (`Cuccaro/WellTyped.lean` — itself the `Gate.WellTyped` conjunct of
      `FormalRV.BQAlgo.sqir_style_controlledModAddConst_candidate_clean`,
      re-derived from that proof's own leaf inputs).
  Plus three `omega` facts about `sqir_modmult_rev_anc bits = 3·bits + 11`.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Def
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.WellTyped

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **CERTIFICATE — `LayoutSafe`.**  For every spec (no validity hypothesis
needed: typing is `N`/`c`/`x`-independent), the SQIR/Cuccaro gate is well-typed
at `sqir_modmult_rev_anc bits = 3·bits + 11`, and the flag, top carry and
workspace bound all fit inside that width.

Note the certificate is stated for ALL specs, valid or not — a genuinely
weaker hypothesis set than the legacy bundle, which required `1 ≤ bits`,
`0 < N`, `N ≤ 2^bits`, `2N ≤ 2^bits`, `c < N` and `x < N` to reach the same
conclusion. -/
theorem cuccaro_layoutSafe (s : Spec) : LayoutSafe s cuccaroImpl := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro controlIdx hallowed hne hlt
    exact controlledModAddConst_wellTyped s.bits s.modulus s.addend controlIdx
      hallowed hne hlt
  · exact sqir_flag_lt s.bits
  · exact sqir_topCarry_lt s.bits
  · exact sqir_workspace_le s.bits

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
