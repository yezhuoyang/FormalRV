import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RoundHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzCells

/-!
# Final Z readout of gLoop3

The final source Z readout consumes the outer invariant and preserves the computed residue and exponent. Its
fresh records are supplied by `gLoop3` itself. `statement`, `args` and `command` are the parsed call and its
lowering (`lower`), `readValues` and `readContext` the readout row's values and context, and `triple` shows
that the actual final readout consumes the parsed spectator-framed `mzDescending` row at its call and that its
output supplies all the quantum bands named by `gLoop3`'s ensures.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3FinalReadout

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3Layout (Layout stepBase localEnd)
open HoareLoop3InnerState (inner future)
open HoareLoop3InitState (exponent residue address products)
open HoareLoop3InitFrame (mem_zeros)
open HoareLoop3RoundState (boundary helperValue common)
open HoareLoop3StepUse (parentEnv firstEndExpr roundSizeExpr)
open HoareLoop1CopyCells (extend_cells)
open ResourceProof (gDefs gGadgets)
open MzOutcomes (mzChain)

def statement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq _ s))) => s
    | _ => .skip
  | none => .skip

def args : List GExpr := [.add (.var "ell") (.lit 1),
  .add (.var "helpBase") (.lit 1), .lit 3,
  .add firstEndExpr (.mul (.sub (.var "W3a") (.lit 2)) roundSizeExpr)]

theorem source_shape : statement = .call "mzDescending" args .idM := rfl

def recordBase (v : String → Nat) := stepBase v (v "W3a") 0

theorem geometry (v : String → Nat) (h : Layout v) :
    v "helpBase" + 1 + 3 * (v "ell" + 1) ≤ recordBase v ∧
      recordBase v + (v "ell" + 1) = localEnd v ∧ v "cb" ≤ recordBase v := by
  have hh := h.helper_address; have ha := h.address_product; have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  unfold recordBase stepBase localEnd
  simp only [Nat.zero_mul, Nat.add_zero]
  omega

theorem argument_values (v : String → Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (parentEnv v) aenv) =
      [v "ell" + 1, v "helpBase" + 1, 3, recordBase v] := by
  have he : v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 =
      v "cb" + HoareLoop3Layout.firstSize v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold HoareLoop3Layout.firstSize; omega
  simp [args, firstEndExpr, roundSizeExpr, HoareLoop3StepUse.stepSizeExpr,
    parentEnv, nexpr_eval, recordBase, stepBase, he, HoareLoop3Layout.roundSize,
    HoareLoop3Layout.stepSize, HoareLoop3State.recordCount]

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  mzChain (v "dim") (v "helpBase" + 1) 3 (recordBase v) (v "ell" + 1)

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 6) (parentEnv v) statement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v) := by
  rw [source_shape]
  have hlit := congrArg (List.map GExpr.lit) (argument_values v aenv)
  simp only [List.map_map, List.map_cons, List.map_nil, Function.comp_def] at hlit
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "mzDescending" = some d := ⟨_, rfl⟩
  have he : elabAt gGadgets aenv (G + 6) (parentEnv v) (.call "mzDescending" args .idM) =
      elabAt gGadgets aenv (G + 6) (parentEnv v) (.call "mzDescending"
        [.lit (v "ell" + 1), .lit (v "helpBase" + 1), .lit 3, .lit (recordBase v)] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 5) (parentEnv v) hd _ rfl,
      elab_call_idM gGadgets aenv (G + 5) (parentEnv v) hd _ rfl, hlit]
    rfl
  rw [he]
  exact HoareOutcomes.mzDescending_lower _ _ _ _ _ G (parentEnv v) aenv

def output (v : String → Nat) (x r : Nat) :=
  (((exponent v x ++ residue v r) ++ helperValue v 0) ++ address v 0) ++ products v

theorem output_mem (v : String → Nat) (x r : Nat) (p : Nat × Bool) :
    p ∈ output v x r → p ∈ common v x ∨ p ∈ residue v r ∨ p ∈ helperValue v 0 := by
  simp only [output, List.mem_append]
  rintro ((((hx | hr) | hh) | ha) | hp)
  · exact Or.inl (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hx)))
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hh)
  · exact Or.inl (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ha)))
  · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hp))

/-- the final readout's row values: the helper's value rail, recorded after the rounds' records -/
def readValues (v : String → Nat) : String → Nat :=
  HoareAdderReadoutChain.readoutValues (v "dim") (v "helpBase" + 1) (v "ell" + 1) (recordBase v)

/-- the final readout's row context -/
def readContext (c : Ctx) (v : String → Nat) : Ctx :=
  HoareAdderReadoutChain.readoutContext c (v "dim") (v "helpBase" + 1) (v "ell" + 1)
    (recordBase v) 0

theorem read_values (c : Ctx) (v : String → Nat) :
    HoareMzFramedRow.Values (readContext c v) (readValues v) := by
  intro s hs
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp [readContext, readValues, HoareAdderReadoutChain.readoutContext,
      HoareAdderReadoutChain.readoutValues, Ctx.lookupVar]

theorem read_geometry (v : String → Nat) (h : Layout v) :
    HoareReadoutContracts.Geometry (readValues v) := by
  have hg := geometry v h
  have hfit := h.local_fit.trans h.records_fit
  refine ⟨by change 0 < 3; decide, ?_, ?_, ?_⟩
  · intro k hk
    change k < v "ell" + 1 at hk
    change v "helpBase" + 1 + 3 * k < v "dim"
    omega
  · change recordBase v + (v "ell" + 1) ≤ v "dim"
    omega
  · intro i k hi hk
    change i < v "ell" + 1 at hi
    change v "helpBase" + 1 + 3 * i ≠ recordBase v + k
    omega

/-- The actual final readout consumes the parsed spectator-framed `mzDescending` row at its call
(`HoareMzFramedRow.row_frame`), and its output supplies all the quantum bands named by gLoop3's
ensures; the retained bands ride in the row's spectator family. -/
theorem triple (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (x r : Nat) :
    Triple (satCells (v "dim") (inner v (v "W3a") 0 x r 0)) (command v)
      (satCells (v "dim") (output v x r)) := by
  rw [HoareLoop3RoundState.inner_assertion v h]
  have hg := geometry v h
  have hrh := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  apply HoareMzFramedRow.row_frame gDefs F (readContext c v) (readValues v) (read_values c v)
    (read_geometry v h) _
    (HoareMzFramedRow.block gDefs F (readContext c v) (readValues v) (read_values c v)) 0 _ _
    (HoareLoop3RoundState.boundary_fit v h (v "W3a") 0 x r 0)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      change i < v "ell" + 1 at hi
      apply List.mem_append_right
      apply List.mem_append_left
      rw [mem_zeros]
      exact ⟨by change recordBase v ≤ recordBase v + i; omega,
        by change recordBase v + i < localEnd v; omega, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · intro p hp
    rcases output_mem v x r p hp with hp | hp | hp
    · refine Or.inr ⟨List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hp)), ?_⟩
      have ho := HoareLoop3RoundState.common_outside v h x p hp
      intro i hi
      change i < v "ell" + 1 at hi
      exact ⟨(ho.2 i hi).2, by change p.1 ≠ recordBase v + i; omega⟩
    · refine Or.inr ⟨List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hp)), ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_range.mp hi
      intro k hk
      change k < v "ell" + 1 at hk
      dsimp
      constructor
      · change v "resBase" + 1 + 3 * i ≠ v "helpBase" + 1 + 3 * k; omega
      · change v "resBase" + 1 + 3 * i ≠ recordBase v + k; omega
    · exact Or.inl (List.mem_append_left _ hp)

#verify_clean lower
#verify_clean read_values
#verify_clean read_geometry
#verify_clean triple

end FormalRV.Audit.Gidney2025.HoareLoop3FinalReadout
