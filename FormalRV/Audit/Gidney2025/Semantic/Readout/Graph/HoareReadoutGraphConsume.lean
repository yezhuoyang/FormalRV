import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSource

/-!
# Selected channel facts from the parsed conditional readout row

This module extracts a selected channel fact by consuming the parsed conditional Hoare row: `output_exact`
identifies any state meeting the row's `ensures` with the prepared output state, and `at_row` shows that the
row's command leaves the record band classical on the prepared input, with the branch at reading `m` equal
to the prepared output state.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphConsume

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row inputKet outputKet recordBand)
open ReadoutGraphAssertions (Values var_value names)

theorem output_wires (F : Nat) (c : Ctx) :
    Ket.wires defs F c outputKet = Ket.wires defs F c inputKet := rfl

theorem output_exact (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (rho : DensityMat (v "dim"))
    (hr : StateAssertionHolds defs F c (v "dim") row.ensures rho) :
    rho = PreparedState defs F c (v "dim") { ket := outputKet } := by
  have h := hr.1
  rw [ReadoutGraphSourceCheck.output] at h
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires defs F c outputKet)) rho =
    forgetRest (v "dim") (restWires (v "dim") (Ket.wires defs F c outputKet))
      (PreparedState defs F c (v "dim") { ket := outputKet }) at h
  rw [output_wires, ReadoutGraphSource.input_rest F c v hc] at h
  exact h

theorem at_row (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (m : Fin (2 ^ v "W")) (hm : v "mr" = m.val)
    (hreq : SProp'.holds defs (F + 2) c row.requires) (C : BaseCom (v "dim"))
    (rows : SourceRowAt row defs (F + 2) c (v "dim") C) :
    RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
        (c_eval C (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) ∧
      RecordPartition.branch (v "dim") (v "cb") (v "W") m
        (c_eval C (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) =
          PreparedState defs (F + 2) c (v "dim") { ket := outputKet } := by
  rw [sourceRowAt_some _ _ _ _ _ _ _ ReadoutGraphSourceCheck.condition] at rows
  have hp : StateAssertionHolds defs (F + 2) c (v "dim") row.assumes
      (PreparedState defs (F + 2) c (v "dim") { ket := inputKet }) := by
    rw [ReadoutGraphSourceCheck.input]
    exact ⟨rfl, by simp [cregHolds]⟩
  have h := rows.2 _ hp
  obtain ⟨_, ht⟩ := ReadoutGraphSource.geometry (F + 2) c v hc hreq
  obtain ⟨hb, hlo, hhi⟩ := ReadoutGraphSource.endpoints (F + 2) c v hc ht hr
  change ConditionalPost defs (F + 2) c (v "dim")
    (.range .c ReadoutGraphSource.lo ReadoutGraphSource.hi, .var "mr") row.ensures _ at h
  rw [RecordPlacement.relative_conditionalPost _ _ _ _ _ _ _ _ _ hb hlo hhi m
    (by rw [valN_toN (var_value _ _ v hc _ (by simp [names])), hm])] at h
  exact ⟨h.2.1, output_exact (F + 2) c v hc _ h.2.2⟩

#verify_clean output_wires
#verify_clean output_exact
#verify_clean at_row

end ReadoutGraphConsume

end FormalRV.Audit.Gidney2025
