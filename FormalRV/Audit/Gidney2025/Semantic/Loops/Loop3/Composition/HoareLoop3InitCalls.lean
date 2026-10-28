import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells

/-!
# First three parsed gLoop3 statements and their contracts

The first three parsed statements of `gLoop3` use the maintained coherent cascade and lookup contracts. All
physical admission comes from the outer row. `copyStatement`, `lookupStatement` and `uncopyStatement` are the
three statements (`source_shape`); `copy_geometry`, `lookup_layout`, `copy_lower` and `lookup_lower` give
their geometry and lowering, and `copy_cells` shows that both copy occurrences use the same proved source row
at the actual call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitCalls

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareLoop3Layout (Layout firstSize localEnd)
open HoareLoop3StepUse (parentEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def copyStatement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with | .seq s _ => s | _ => .skip
  | none => .skip
def lookupStatement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with | .seq _ (.seq s _) => s | _ => .skip
  | none => .skip
def uncopyStatement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with | .seq _ (.seq _ (.seq s _)) => s | _ => .skip
  | none => .skip
def copyArgs : List GExpr := [.mul (.lit 2) (.var "w3"), .lit 3,
  .add (.var "dlogBase") (.lit 1), .lit 1, .var "addrBase"]
def lookupArgs : List GExpr := [.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1),
  .var "addrBase", .var "ppBase", .add (.var "resBase") (.lit 1), .lit 3,
  .var "tOff", .var "cb"]

theorem source_shape : copyStatement = .call "cxCascade" copyArgs .idM ∧
    uncopyStatement = copyStatement ∧ lookupStatement = .call "lookupPP" lookupArgs .idM :=
  ⟨rfl, rfl, rfl⟩

def copyValues (v : String → Nat) : String → Nat
  | "n" => 2 * v "w3"
  | "cBase" => v "dlogBase" + 1
  | "cStride" => 3
  | "tBase" => v "addrBase"
  | "tStride" => 1
  | s => v s
def lookupValues (v : String → Nat) : String → Nat
  | "a" => 2 * v "w3"
  | "W" => v "ell" + 1
  | "posBase" => v "resBase" + 1
  | "posStride" => 3
  | s => v s

theorem copy_geometry (v : String → Nat) (h : Layout v) :
    HoareCascadeContract.Geometry (copyValues v) := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hf : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.product_fit
  have hn := (Nat.mul_le_mul_right (v "w3") h.outer_count).trans h.dlog_windows
  refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  · intro i hi
    change i < 2 * v "w3" at hi
    change v "dlogBase" + 1 + 3 * i < v "dim"
    omega
  · intro i hi
    change i < 2 * v "w3" at hi
    change v "addrBase" + 1 * i < v "dim"
    omega
  · intro i j hi hj
    change i < 2 * v "w3" at hi
    change v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * j
    omega

theorem lookup_layout (v : String → Nat) (h : Layout v) :
    HoareLookupWriters.Layout (lookupValues v) := by
  have hw := h.window_pos
  have hr := h.residue_helper
  have hh := h.helper_address
  have hf := h.local_fit.trans h.records_fit
  refine ⟨by change 0 < 2 * v "w3"; omega,
    by change 0 < v "ell" + 1; omega, by change 0 < 3; decide,
    ?_, h.address_product, h.product_records, ?_⟩
  · change v "resBase" + 1 + 3 * (v "ell" + 1) ≤ v "addrBase"; omega
  · change v "cb" + firstSize v ≤ v "dim"
    unfold localEnd at hf; omega

theorem copy_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 3) (parentEnv v) copyStatement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (HoareCascadeContract.command (copyValues v)) := by
  rw [source_shape.1]
  apply HoareCascadeContract.call_lower G (copyValues v)
  simp [copyArgs, parentEnv, copyValues, nexpr_eval]

theorem lookup_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 13) (parentEnv v) lookupStatement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 =
        some (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf")) := by
  rw [source_shape.2.2]
  apply LookupPP.lookupPP_call_lower _ _ _ _ _ _ _ _ _ G
  simp [lookupArgs, parentEnv, lookupValues, nexpr_eval]

def lookupContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := HoareLookupWriters.names.map (fun s ↦ (s, (lookupValues v s : ℂ))) ++ c.vars }

theorem lookup_context_values (c : Ctx) (v : String → Nat) :
    HoareLookupWriters.Values (lookupContext c v) (lookupValues v) := by
  intro s hs
  simp only [HoareLookupWriters.names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lookupContext, HoareLookupWriters.names, Ctx.lookupVar]

/-- Both copy occurrences use the same proved source row at the actual call. -/
theorem copy_cells (F G : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (parentEnv v) copyStatement).toBaseCom
        aenv (v "dim") (parentEnv v) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (parentEnv v) uncopyStatement).toBaseCom
        aenv (v "dim") (parentEnv v) 0 = some C ∧
      ∀ x < 2 ^ (2 * v "w3"), ∀ a < 2 ^ (2 * v "w3"),
        CellStep (v "dim") C (HoareCascadeCells.cells (copyValues v) x a)
          (HoareCascadeCells.cells (copyValues v) x (xorNN (2 * v "w3") a x)) := by
  refine ⟨HoareCascadeContract.command (copyValues v), copy_lower G v aenv,
    by rw [source_shape.2.1]; exact copy_lower G v aenv, ?_⟩
  intro x hx a ha
  apply HoareCascadeCells.source_cells F c (copyValues v) (copy_geometry v h) x a hx ha
  intro α
  have hb := HoareCascadeContract.block F c (copyValues v)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  exact hb α ((HoareCascadeContract.geometry_iff _
    { c with amps := ("α", α) :: c.amps } (copyValues v)).mpr (copy_geometry v h))


#verify_clean source_shape
#verify_clean copy_geometry
#verify_clean lookup_layout
#verify_clean copy_cells

end FormalRV.Audit.Gidney2025.HoareLoop3InitCalls
