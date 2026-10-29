import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.HoareSharedRelocChains
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows

/-!
# Cain–Xu exponent-register domain from the top row

This module derives the exponent register's domain from the parsed Cain–Xu program precondition: `nA + ehL`
Hadamarded wires, read by `numMults = ceilDiv(nA + ehL, wExp)` straddling windows. `Conditions` is the
register's numeric domain, `source_fields` reads its fields from the source, and `conditions_of_top` derives
every exponent-register condition used downstream from the caller's parsed row.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareIQFTRequires

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.QParamSpec.Meaning
open HoareLayout HoareIQFTContract SemanticProof

private def coreFields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "wExp"), .cmp .lt (.lit 0) (.var "nA"),
    .cmp .le (.lit 1) (.var "ehL"), .cmp .le (.lit 2) (.var "ehM"),
    .cmp .eq (.var "nA") (.add (.var "ehL") (.var "ehM")),
    .cmp .eq (.var "numMults") (.app "ceilDiv" [.add (.var "nA") (.var "ehL"), .var "wExp"]),
    .cmp .le (.add (.var "expWire") (.mul (.var "numMults") (.var "wExp"))) (.var "recBase"),
    .cmp .le (.add (.var "recBase") (.mul (.var "numMults") (.var "wExp"))) (.var "ctrlWire"),
    .cmp .lt (.var "ctrlWire") (.var "dim")] : List SProp').foldr .and .tt

private theorem source_fields (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c topSpec.requires) : SProp'.holds de fuel c coreFields := by
  unfold topSpec at hreq
  simp only [coreFields, List.foldr, SProp'.holds] at hreq ⊢
  tauto

/-- the exponent register's numeric domain -/
structure Conditions (v : String → Nat) : Prop where
  wExp_pos : 0 < v "wExp"
  nA_pos : 0 < v "nA"
  ehL_pos : 0 < v "ehL"
  ehL_le : v "ehL" ≤ v "nA"
  mults : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  cover : v "nA" + v "ehL" ≤ v "numMults" * v "wExp"
  band_fits : v "expWire" + v "numMults" * v "wExp" ≤ v "dim"

/-- Every exponent-register condition used downstream comes from the caller's parsed row. -/
theorem conditions_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds cxDefs (F + 1) c topSpec.requires) : Conditions v := by
  have hs := source_fields cxDefs (F + 1) c hreq
  simp only [coreFields, List.foldr, SProp'.holds] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hs
  have x (s : String) := valN_var cxDefs F c s (v s) (hv s)
  have x1 (s : String) := valN_var cxDefs (F + 1) c s (v s) (hv s)
  have hw := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x1 "wExp") h1
  have hn := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x1 "nA") h2
  have hl := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x1 "ehL") h3
  have hm := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x1 "ehM") h4
  have hsum := eq_of_holds _ _ _ _ _ _ _ (x1 "nA")
    (evalF_add_nat _ _ _ _ _ _ _ (x1 "ehL") (x1 "ehM")) h5
  have hmults := eq_of_holds _ _ _ _ _ _ _ (x1 "numMults")
    (GEWordContract.ceilDiv_value cxDefs rfl F c _ _ (v "nA" + v "ehL") (v "wExp")
      (evalF_add_nat _ _ _ _ _ _ _ (x "nA") (x "ehL")) (x "wExp") hw) h6
  have hband := evalF_mul_nat cxDefs (F + 1) c _ _ _ _ (x1 "numMults") (x1 "wExp")
  have hER := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x1 "expWire") hband)
    (x1 "recBase") h7
  have hRC := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x1 "recBase") hband)
    (x1 "ctrlWire") h8
  have hC := lt_of_holds _ _ _ _ _ _ _ (x1 "ctrlWire") (x1 "dim") h9
  have hcover : v "nA" + v "ehL" ≤ v "numMults" * v "wExp" := by
    have h1 := Nat.div_add_mod (v "nA" + v "ehL" + v "wExp" - 1) (v "wExp")
    have h2 := Nat.mod_lt (v "nA" + v "ehL" + v "wExp" - 1) hw
    rw [← hmults, Nat.mul_comm] at h1
    omega
  exact ⟨hw, hn, by omega, by omega, hmults, hcover, by omega⟩

#verify_clean conditions_of_top

end FormalRV.Audit.CainXu2026.HoareIQFTRequires
