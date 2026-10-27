import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterSyntax
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain

/-!
# Swap and X-readout calls after each inner multiplication

This module covers the two actual calls after each inner multiplication: exchange residue and helper, then
consume the helper's X-readout row at its allocated record band. `swapStatement` and `readoutStatement` are
the parsed calls (`source_shape`), `record_partition` and `record_geometry` place the record band,
`swap_lower`, `readout_lower` and `lower` give the lowering to `command`, and `swap_cells` and `readout_cells`
the cell admissions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundCalls

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3Layout (Layout stepBase stepSize roundSize localEnd slot)
open HoareLoop3InnerInvariant (outerEnv)
open HoareLoop3StepUse (parentEnv firstEndExpr roundSizeExpr stepSizeExpr)
open ResourceProof (gGadgets)

def statement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq (.forRange _ _ _ (.seq _ s)) _))) => s
    | _ => .skip
  | none => .skip

def swapArgs : List GExpr := [.add (.var "ell") (.lit 1),
  .add (.var "resBase") (.lit 1), .lit 3, .add (.var "helpBase") (.lit 1), .lit 3]
def readoutArgs : List GExpr := [.add (.var "ell") (.lit 1),
  .add (.var "helpBase") (.lit 1), .lit 3,
  .add (.add firstEndExpr (.mul (.sub (.var "j") (.lit 2)) roundSizeExpr))
    (.mul (.var "W3b") stepSizeExpr)]
def swapStatement : Circ := match statement with | .seq s _ => s | _ => .skip
def readoutStatement : Circ := match statement with | .seq _ s => s | _ => .skip

theorem source_shape : statement = .seq swapStatement readoutStatement ∧
    swapStatement = .call "accYSwapG" swapArgs .idM ∧
    readoutStatement = .call "mxDescending" readoutArgs .idM := ⟨rfl, rfl, rfl⟩

def swapValues (v : String → Nat) : String → Nat
  | "bits" => v "ell" + 1
  | "aBase" => v "resBase" + 1
  | "aStride" => 3
  | "yBase" => v "helpBase" + 1
  | "yStride" => 3
  | s => v s

def recordBase (v : String → Nat) (j : Nat) := stepBase v j (v "W3b")

theorem record_partition (v : String → Nat) (j : Nat) (hj : 2 ≤ j) :
    recordBase v j + v "ell" + 1 = stepBase v (j + 1) 0 ∧
      slot v j (v "W3b") = slot v (j + 1) 0 := by
  have he : j + 1 - 2 = (j - 2) + 1 := by omega
  simp only [recordBase, stepBase, slot, he, Nat.add_mul, Nat.one_mul, Nat.zero_mul,
    Nat.add_zero, roundSize]
  constructor <;> omega

theorem record_geometry (v : String → Nat) (_h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    v "cb" ≤ recordBase v j ∧ recordBase v j + (v "ell" + 1) ≤ localEnd v := by
  have hm := Nat.mul_le_mul_right (roundSize v)
    (show j - 2 + 1 ≤ v "W3a" - 2 by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  unfold recordBase stepBase localEnd roundSize at *
  omega

theorem swap_geometry (v : String → Nat) (h : Layout v) :
    HoareCascadeContract.Geometry (HoareSwapContracts.forward (swapValues v)) := by
  have hr := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.product_fit
  refine ⟨by change 0 < 3; decide, by change 0 < 3; decide, ?_, ?_, ?_⟩
  · intro i hi; change i < v "ell" + 1 at hi
    change v "resBase" + 1 + 3 * i < v "dim"; omega
  · intro i hi; change i < v "ell" + 1 at hi
    change v "helpBase" + 1 + 3 * i < v "dim"; omega
  · intro i k hi hk; change i < v "ell" + 1 at hi
    change v "resBase" + 1 + 3 * i ≠ v "helpBase" + 1 + 3 * k; omega

theorem swap_arguments (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    swapArgs.map (fun e ↦ e.eval (outerEnv v j) aenv) =
      [swapValues v "bits", swapValues v "aBase", swapValues v "aStride",
        swapValues v "yBase", swapValues v "yStride"] := by
  simp [swapArgs, swapValues, outerEnv, parentEnv, nexpr_eval]

theorem readout_arguments (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    readoutArgs.map (fun e ↦ e.eval (outerEnv v j) aenv) =
      [v "ell" + 1, v "helpBase" + 1, 3, recordBase v j] := by
  have he : v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 =
      v "cb" + HoareLoop3Layout.firstSize v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold HoareLoop3Layout.firstSize; omega
  simp [readoutArgs, recordBase, stepBase, firstEndExpr, roundSizeExpr, stepSizeExpr,
    outerEnv, parentEnv, nexpr_eval, he, roundSize, stepSize, HoareLoop3State.recordCount]

theorem swap_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 6) (outerEnv v j) swapStatement).toBaseCom
      aenv (v "dim") (outerEnv v j) 0 = some (HoareSwapContracts.command (swapValues v)) := by
  rw [source_shape.2.1]
  have hlit := congrArg (List.map GExpr.lit) (swap_arguments v j aenv)
  simp only [List.map_map, List.map_cons, List.map_nil, Function.comp_def] at hlit
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "accYSwapG" = some d := ⟨_, rfl⟩
  have he : elabAt gGadgets aenv (G + 6) (outerEnv v j) (.call "accYSwapG" swapArgs .idM) =
      elabAt gGadgets aenv (G + 6) (outerEnv v j) (HoareSwapContracts.call (swapValues v)) := by
    rw [HoareSwapContracts.call, elab_call_idM gGadgets aenv (G + 5) (outerEnv v j) hd _ rfl,
      elab_call_idM gGadgets aenv (G + 5) (outerEnv v j) hd _ rfl, hlit]
    rfl
  rw [he]
  exact HoareSwapContracts.gidney_lower G (swapValues v) aenv (outerEnv v j)

theorem readout_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 6) (outerEnv v j) readoutStatement).toBaseCom
      aenv (v "dim") (outerEnv v j) 0 =
        some (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
          (recordBase v j) (v "ell" + 1)) := by
  rw [source_shape.2.2]
  exact HoareLoop1ReadoutContract.call_lower _ _ _ _ _ G _ _ _ (readout_arguments v j aenv)

noncomputable def command (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  .useq (HoareSwapContracts.command (swapValues v))
    (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
      (recordBase v j) (v "ell" + 1))

theorem lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 7) (outerEnv v j) statement).toBaseCom
      aenv (v "dim") (outerEnv v j) 0 = some (command v j) := by
  rw [source_shape.1, elab_seq]
  exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq _ _ _ _ _ _ _ _
    (swap_lower G v j aenv) (readout_lower G v j aenv)

theorem swap_cells (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (r b : Nat) (hr : r < 2 ^ (v "ell" + 1)) (hb : b < 2 ^ (v "ell" + 1)) :
    CellStep (v "dim") (HoareSwapContracts.command (swapValues v))
      (HoareCascadeCells.cells (HoareSwapContracts.forward (swapValues v)) r b)
      (HoareCascadeCells.cells (HoareSwapContracts.forward (swapValues v)) b r) :=
  HoareSwapCells.gidney_cells F c (swapValues v) (swap_geometry v h) r b hr hb

theorem readout_cells (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j r : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    CellStep (v "dim") (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
      (recordBase v j) (v "ell" + 1))
      (zeroBandCells (recordBase v j) (v "ell" + 1) ++
        HoareAdderReadoutChain.readCells (v "helpBase" + 1) (v "ell" + 1) r)
      (HoareAdderReadoutChain.readCells (v "helpBase" + 1) (v "ell" + 1) 0) := by
  have hg := record_geometry v h j hj0 hj
  have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  exact (HoareAdderReadoutChain.readout_source F _ _ _ _ r c (by omega)
    (hg.2.trans (h.local_fit.trans h.records_fit))).2

#verify_clean lower
#verify_clean swap_cells
#verify_clean readout_cells

end FormalRV.Audit.Gidney2025.HoareLoop3RoundCalls
