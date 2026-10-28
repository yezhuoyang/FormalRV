import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells

/-!
# First-loop record stride, environments and layout

This module defines the first loop's record stride `recordStride`, its parent and call environments
`parentEnv` and `callEnv`, and the layout `LoopLayout` its parsed `requires` guarantees
(`loop_layout_of_requires`). The window does not call `lookupPP`: the power product, the table, the vent
and the release are separate statements, lowered in `HoareLoop1Lowering`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop1LookupContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets gL1Req)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def recordStride (v : String → Nat) : Nat := 2 ^ v "w1" - v "w1" + 2 * v "D" - 2

def parentEnv (v : String → Nat) : VarEnv :=
  [("W1", v "W1"), ("w1", v "w1"), ("m", v "m"), ("D", v "D"),
    ("expBase", v "expBase"), ("dlogBase", v "dlogBase"),
    ("addrBase", v "addrBase"), ("ppBase", v "ppBase"),
    ("tOff", v "tOff"), ("cb", v "cb")]

def callEnv (v : String → Nat) (j : Nat) : VarEnv := ("j", j) :: parentEnv v

/-- Shared layout facts extracted once from the first-loop source guard. -/
structure LoopLayout (v : String → Nat) : Prop where
  window_pos : 0 < v "w1"
  adder_width : 2 ≤ v "D"
  covers_exponent : v "m" ≤ v "W1" * v "w1"
  last_window : v "W1" * v "w1" < v "m" + v "w1"
  exponent_before_data : v "expBase" + v "m" ≤ v "dlogBase"
  data_before_address : v "dlogBase" + 3 * v "D" ≤ v "addrBase"
  address_before_product : v "addrBase" + v "w1" ≤ v "ppBase"
  product_before_records : v "ppBase" + 2 ^ v "w1" ≤ v "cb"
  records_fit : v "cb" + v "W1" * recordStride v ≤ v "dim"

theorem loop_layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) : LoopLayout v := by
  have hh : SProp'.holds gDefs F c
      (.and (.cmp .lt (.lit 0) (.var "w1")) (.cmp .le (.lit 2) (.var "D"))) := by
    unfold gL1Req at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  have hw : 0 < v "w1" := lt_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _)) hh.1
  have hD : 2 ≤ v "D" := le_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _)) hh.2
  have hp : v "w1" ≤ 2 ^ v "w1" := Nat.le_of_lt Nat.lt_two_pow_self
  have hs : 2 ≤ 2 ^ v "w1" - v "w1" + 2 * v "D" := by omega
  have vp := valN_pow gDefs F c (.lit 2) (.var "w1") 2 (v "w1")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _))
  unfold gL1Req at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    vp, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_sub hp, ← Nat.cast_mul,
    ← Nat.cast_add, ← Nat.cast_sub hs, toI_natCast] at hr
  obtain ⟨_, _, hcov, hlast, _, he, hpa, hap, _, hf, hpc, _⟩ := hr
  exact ⟨hw, hD, by exact_mod_cast hcov, by exact_mod_cast hlast,
    by exact_mod_cast he, by exact_mod_cast hpa,
    by exact_mod_cast hap, by exact_mod_cast hpc, by exact_mod_cast hf⟩

-- The parent's source guard supplies every callee layout clause at every executed trip.
#verify_clean loop_layout_of_requires

end FormalRV.Audit.Gidney2025.HoareLoop1LookupContract
