import FormalRV.Audit.Beverland2022.Semantic.ModExp.LoadedMultiplication

/-!
# Readout allocation in the authored Beverland source

The parsed top-level requirements put the five recycled quantum wires below `ctrl`
and the readout records after every arithmetic record band. These are address facts;
zero initialization and preservation by the intervening arithmetic remain channel
invariants, not consequences of an address inequality. `dim` includes both quantum
and record wires. The canonical main call uses `cb = ctrl + 1` at zero quantum
offset; a nonzero offset still requires the stated physical-origin separation.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail

private def readoutFields : SProp' :=
  ([.cmp .eq (.var "wExp") (.lit 5),
    .cmp .le (.add (.var "expWire") (.var "wExp")) (.var "ctrl"),
    .cmp .eq (.var "readBase") (.mul (.var "numMults") (.var "windowRecords")),
    .cmp .le (.add (.add (.var "readBase") (.var "nA")) (.var "ehL"))
      (.var "recSlots")] : List SProp').foldr .and .tt

/-- The allocation inequalities are extracted from the actual parsed source guard. -/
theorem beverland_readout_layout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires) :
    v "expWire" + 5 ≤ v "ctrl" ∧
      v "readBase" = v "numMults" * v "windowRecords" ∧
      v "readBase" + v "nA" + v "ehL" ≤ v "recSlots" := by
  have hf : SProp'.holds bvDefs F c readoutFields := by
    unfold bvTopArithmetic at hreq
    simp only [readoutFields, List.foldr, SProp'.holds] at hreq ⊢
    tauto
  simp only [readoutFields, List.foldr, SProp'.holds, CmpOp.rel,
    evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any, hv,
    ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  omega

/-- Every visited source cell fits its declared quantum and record allocation.
`cb` is the rebased physical record origin, above the quantum allocation. -/
theorem beverland_readout_cell_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires)
    (off cb dim m i : Nat)
    (hi : i < min 5 (v "nA" + v "ehL" - m * 5))
    (hsep : off + v "ctrl" + 1 ≤ cb)
    (hdim : cb + v "recSlots" ≤ dim) :
    off + v "expWire" + i < dim ∧
      cb + v "readBase" + m * 5 + i < dim ∧
      (∀ t, off + v "expWire" + i ≠ cb + v "readBase" + t) := by
  obtain ⟨hq, _, hr⟩ := beverland_readout_layout F c v hv hreq
  have hi5 := lt_of_lt_of_le hi (min_le_left _ _)
  have hil := lt_of_lt_of_le hi (min_le_right _ _)
  constructor
  · omega
  constructor
  · omega
  · intro t
    omega

/-- Arithmetic outcomes from every multiplication lie before all readout outcomes. -/
theorem beverland_arithmetic_record_before_readout (F : Nat) (c : Ctx)
    (v : String → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires)
    (cb m t j : Nat) (hm : m < v "numMults") (ht : t < v "windowRecords") :
    cb + m * v "windowRecords" + t < cb + v "readBase" + j := by
  obtain ⟨_, hb, _⟩ := beverland_readout_layout F c v hv hreq
  have h := Nat.mul_le_mul_right (v "windowRecords") (show m + 1 ≤ v "numMults" by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- The source never writes two visited cells to the same readout record. -/
theorem beverland_readout_record_injective (R m₁ i₁ m₂ i₂ : Nat)
    (hi₁ : i₁ < 5) (hi₂ : i₂ < 5)
    (he : R + m₁ * 5 + i₁ = R + m₂ * 5 + i₂) :
    m₁ = m₂ ∧ i₁ = i₂ := by
  omega

#verify_clean beverland_readout_layout
#verify_clean beverland_readout_cell_bounds
#verify_clean beverland_arithmetic_record_before_readout
#verify_clean beverland_readout_record_injective

end FormalRV.Audit.Beverland2022.Semantic
