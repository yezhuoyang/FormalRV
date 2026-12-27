import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryPlacement
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupContract

/-!
# Shifted adder call of the first loop and its contract

This module shows that the actual shifted adder call in the first loop (`adderStatement`,
`parsed_adder`) consumes its source-bound arithmetic contract (`adder_contract_at_iteration`), the call
lowered at an arbitrary iteration with absolute records retained (`adder_lower`). It derives the layout
admission: the caller allocates a whole trip covering the adder's record sub-band
(`layout_at_iteration`), adder, readout and release consume exactly one trip's allocation in that time
order (`record_partition`), and the adder preserves the following readout's fresh records
(`readout_records_preserved`). The surrounding state handoffs are separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop1AdderContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets gL1Req)
open HoareLoop1LookupContract (callEnv parentEnv recordStride LoopLayout loop_layout_of_requires)
open HoareAddNoCarry HoareAddNoCarryPlacement ConstAdders

/-- the fourth statement of the window (after the copy, the power product and the table) -/
def adderStatement : Circ :=
  match GadgetEnv.find gGadgets "gLoop1" with
  | some d => match d.body with
    | .forRange _ _ _ (.seq _ (.seq _ (.seq _ (.seq adder _)))) => adder
    | _ => .skip
  | none => .skip

/-- trip `j`'s record base is the adder's: the adder's `D−1` slots come first in time -/
def adderArgs : List GExpr :=
  [.var "D", .add (.var "cb") (.mul (.var "j")
    (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1"))
      (.mul (.lit 2) (.var "D"))) (.lit 2)))]

theorem parsed_adder : adderStatement =
    .embed (.var "dlogBase") (.call "gidneyAddNoCarry" adderArgs .idM) := rfl

def recordBase (v : String → Nat) (j : Nat) : Nat := v "cb" + j * recordStride v

theorem argument_values (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    adderArgs.map (fun e ↦ e.eval (callEnv v j) aenv) = [v "D", recordBase v j] := by
  simp [adderArgs, callEnv, parentEnv, nexpr_eval, recordBase, recordStride]

/-- The caller allocates a whole trip, which covers the adder's own record sub-band. -/
theorem layout_at_iteration (v : String → Nat) (h : LoopLayout v)
    (j : Nat) (hj : j < v "W1") :
    v "dlogBase" + 3 * v "D" ≤ recordBase v j ∧
    recordBase v j + (v "D" - 1) ≤ v "dim" := by
  have hD := h.adder_width
  have hp := h.data_before_address
  have ha := h.address_before_product
  have hc := h.product_before_records
  have hf := h.records_fit
  have hpow : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hsize : v "D" - 1 ≤ recordStride v := by
    unfold recordStride
    omega
  have htrip : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
    Nat.mul_le_mul_right (recordStride v) hj
  rw [Nat.add_mul, Nat.one_mul] at htrip
  unfold recordBase
  constructor <;> omega

def adderCtx (c : Ctx) (v : String → Nat) (j a b : Nat) : Ctx :=
  { c with vars := [("n", (v "D" : ℂ)), ("cb", (recordBase v j : ℂ)),
      ("dim", (v "dim" : ℂ)), ("a", (a : ℂ)), ("b", (b : ℂ))] ++ c.vars }

/-- Adder, readout and release consume exactly one declared trip's record allocation, in
that time order. -/
theorem record_partition (v : String → Nat) (hD : 2 ≤ v "D") (j : Nat) :
    recordBase v j + (v "D" - 1) + v "D" + (2 ^ v "w1" - v "w1" - 1) =
      v "cb" + (j + 1) * recordStride v := by
  have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  rw [Nat.add_mul, Nat.one_mul]
  unfold recordBase recordStride
  omega

/-- the readout's slots end inside the trip's allocation -/
theorem readout_band_end (v : String → Nat) (hD : 2 ≤ v "D") (j : Nat) :
    recordBase v j + (v "D" - 1) + v "D" ≤ v "cb" + (j + 1) * recordStride v := by
  have := record_partition v hD j
  omega

/-- The adder preserves the following readout's fresh records. Both fresh sub-bands
are explicit in the input; no initialization of unnamed wires is inferred. -/
theorem readout_records_preserved (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1") :
    Triple (satCells (v "dim")
      (zeroBandCells (recordBase v j + (v "D" - 1)) (v "D") ++
        zeroBandCells (recordBase v j) (v "D" - 1)))
      (addNoCarryComAt (v "dim") (v "dlogBase") (v "D") (recordBase v j))
      (satCells (v "dim") (zeroBandCells (recordBase v j + (v "D" - 1)) (v "D"))) := by
  have h := loop_layout_of_requires F c v hv hr
  have hD := h.adder_width
  obtain ⟨hsep, hfit⟩ := layout_at_iteration v h j hj
  have hend : recordBase v j + (v "D" - 1) + v "D" ≤ v "dim" := by
    have hpart := readout_band_end v hD j
    have htrip : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
      Nat.mul_le_mul_right (recordStride v) hj
    have := h.records_fit
    omega
  have hn : v "D" - 2 + 2 = v "D" := by omega
  have hn1 : v "D" - 2 + 1 = v "D" - 1 := by omega
  have hf := frame_contract_at (v "dim") (v "dlogBase") (v "D" - 2) (recordBase v j)
    (zeroBandCells (recordBase v j + (v "D" - 1)) (v "D")) (by omega) (by omega)
    (by intro p hp; obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; omega)
    (by intro p hp; obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact Or.inr (by dsimp; omega))
    (by intro p hp k hk; obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega)
  simpa only [hn, hn1] using! hf

/-- Lower the parsed shifted adder at an arbitrary iteration, retaining absolute records. -/
theorem adder_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 21) (callEnv v j) adderStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 =
      some (addNoCarryComAt (v "dim") (v "dlogBase") (v "D") (recordBase v j)) := by
  rw [parsed_adder, elab_embed]
  have hoff : (GExpr.var "dlogBase").eval (callEnv v j) aenv = v "dlogBase" := by
    simp [callEnv, parentEnv, nexpr_eval]
  rw [hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
  exact call_lower _ _ _ _ G _ _ _ (argument_values v j aenv)

/-- The actual placed call consumes its declared arithmetic and cleanup row. -/
theorem adder_contract_at_iteration (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1")
    (aenv : ArrEnv) :
    row.unit = "gidneyAddNoCarry" ∧
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 21) (callEnv v j) adderStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      ∀ a < 2 ^ v "D", ∀ b < 2 ^ v "D",
        SProp'.holds gDefs F ((adderCtx c v j a b).withVar "base" ((v "dlogBase" : Nat) : ℂ))
          row.requires ∧
        Triple (satCells (v "dim") ((writerCells gDefs F (adderCtx c v j a b) input).map
            (placeCell (v "dlogBase") (v "D")))) C
          (satCells (v "dim") ((writerCells gDefs F (adderCtx c v j a b) output).map
            (placeCell (v "dlogBase") (v "D")))) := by
  refine ⟨rfl, addNoCarryComAt (v "dim") (v "dlogBase") (v "D") (recordBase v j), ?_, ?_⟩
  · exact adder_lower G v j aenv
  · intro a ha b hb
    have h := loop_layout_of_requires F c v hv hr
    obtain ⟨hsep, hfit⟩ := layout_at_iteration v h j hj
    exact source_contract F (v "dim") (v "dlogBase") (v "D") (recordBase v j) a b
      (adderCtx c v j a b)
      (by simp [adderCtx, Ctx.lookupVar]) (by simp [adderCtx, Ctx.lookupVar])
      (by simp [adderCtx, Ctx.lookupVar]) (by simp [adderCtx, Ctx.lookupVar])
      (by simp [adderCtx, Ctx.lookupVar]) h.adder_width hsep hfit ha hb

#verify_clean parsed_adder
#verify_clean layout_at_iteration
#verify_clean record_partition
#verify_clean readout_band_end
#verify_clean readout_records_preserved
#verify_clean adder_contract_at_iteration

end FormalRV.Audit.Gidney2025.HoareLoop1AdderContract
