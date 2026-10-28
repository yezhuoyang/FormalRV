import FormalRV.Compile.System.Physical.PublicFrame
import FormalRV.Compile.System.Protocol.SystemTraversal
import FormalRV.Compile.Lowering.Calls.DeclarationCall

/-!
# Caller frames lifted through loops and gadget definitions

This module shows that an outer frame resolved in the caller (`resolve`, `fixed`, `morphism`) lifts
through all loops and gadget definitions without per-occurrence identity witnesses. Fixed coordinates
cannot capture a nested binder (`site_closed`, `band_closed`, `operation_closed`, `substitution`,
`instantiation`), and static address bounds move with the frame (`declaration_extent`,
`declared_index`). `materialized`, `images`, `memory` and `ssa` transport materialization, operation
images, memory execution and SSA uniqueness. This rule transforms a complete gadget table; it does not
justify independently rebasing shared data or merging internal namespaces. Resource admission and
quantum semantics remain separate contracts.
-/

namespace FormalRV.Compile.FrameTraversal
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open PublicFrame Materialize

def fixed (q : Reg → Nat) (c : CReg → Nat) : Frame :=
  ⟨fun r ↦ .lit (q r), fun r ↦ .lit (c r)⟩

def totals (q : Reg → Nat) (c : CReg → Nat) (t : Totals) : Totals :=
  { data := .add (.lit (q .data)) t.data
    ancilla := .add (.lit (q .anc)) t.ancilla
    c := .add (.lit (c .c)) t.c
    syndrome := .add (.lit (c .syndrome)) t.syndrome }

def fieldOffset (q : Reg → Nat) (c : CReg → Nat) : DeclarationCall.Field → Nat
  | .data => q .data
  | .ancilla => q .anc
  | .record => c .c
  | .syndrome => c .syndrome

theorem declaration_extent (q : Reg → Nat) (c : CReg → Nat) (t : Totals)
    (field : DeclarationCall.Field) (env : String → Nat) :
    (DeclarationCall.extent (totals q c t) field).eval env =
      fieldOffset q c field + (DeclarationCall.extent t field).eval env := by
  cases field <;> rfl

/-- Static address bounds move with the frame; they are not simultaneous qubit reservations. -/
theorem declared_index (q : Reg → Nat) (c : CReg → Nat) (t : Totals)
    (field : DeclarationCall.Field) (env : String → Nat) (index : Nat)
    (inside : index < (DeclarationCall.extent t field).eval env) :
    fieldOffset q c field + index < (DeclarationCall.extent (totals q c t) field).eval env := by
  rw [declaration_extent]
  omega

theorem site_closed (q : Reg → Nat) (c : CReg → Nat) (bindings : Bindings) (s : Site) :
    (siteExprs (site (fixed q c) s)).all (exprClosed bindings) =
      (siteExprs s).all (exprClosed bindings) := by
  cases endpoint : s.hi <;> simp [siteExprs, site, fixed, exprClosed, endpoint]

theorem band_closed (q : Reg → Nat) (c : CReg → Nat) (bindings : Bindings) (b : RecordBand) :
    (recordExprs (band (fixed q c) b)).all (exprClosed bindings) =
      (recordExprs b).all (exprClosed bindings) := by
  simp [recordExprs, band, fixed, exprClosed]

theorem operation_closed (q : Reg → Nat) (c : CReg → Nat) (bindings : Bindings) (o : SysOp) :
    opClosed bindings (operation (fixed q c) o) = opClosed bindings o := by
  simp [opClosed, opExprs, operation, List.flatMap_append, List.flatMap_map,
    List.all_flatMap, List.all_map, Function.comp_def, site_closed, band_closed]

theorem substitution (q : Reg → Nat) (c : CReg → Nat) (args : List (String × IdxExpr))
    (o : SysOp) :
    substOp args (operation (fixed q c) o) = operation (fixed q c) (substOp args o) := by
  simp [substOp, operation, site, band, fixed, substIdx, List.map_map,
    Option.map_map, Function.comp_def]

theorem instantiation (q : Reg → Nat) (c : CReg → Nat) (bindings : Bindings)
    (time : Nat) (o : SysOp) :
    instantiateOp bindings time (operation (fixed q c) o) =
      operation (fixed q c) (instantiateOp bindings time o) := by
  simp only [instantiateOp, substitution]
  rfl

def morphism (q : Reg → Nat) (c : CReg → Nat) : SystemTraversal.Morphism where
  op := operation (fixed q c)
  selector := band (fixed q c)
  totals := totals q c
  closed := operation_closed q c
  instantiate := instantiation q c

/-- Resolve an outer caller frame once; all nested syntax then uses constant coordinates. -/
def resolve (frame : Frame) (env : String → Nat) : SystemTraversal.Morphism :=
  morphism (fun r ↦ (frame.qubit r).eval env) (fun r ↦ (frame.classical r).eval env)

theorem materialized (q : Reg → Nat) (c : CReg → Nat) (fuel : Nat)
    (globals : Bindings) (gadgets : List SysGadget) (source : SysProg) :
    materialize fuel globals (gadgets.map (SystemTraversal.gadget (morphism q c)))
      (SystemTraversal.program (morphism q c) source) =
      (materialize fuel globals gadgets source).map (List.map (operation (fixed q c))) :=
  SystemTraversal.materialized (morphism q c) fuel globals gadgets source

/-- The structural theorem constructs every local operation image automatically. -/
theorem images (q : Reg → Nat) (c : CReg → Nat) (fuel : Nat) (globals : Bindings)
    (gadgets : List SysGadget) (source : SysProg) (ops : List SysOp)
    (accepted : materialize fuel globals gadgets source = some ops) (env : String → Nat) :
    ∃ targets, materialize fuel globals (gadgets.map (SystemTraversal.gadget (morphism q c)))
        (SystemTraversal.program (morphism q c) source) = some targets ∧
      List.Forall₂ (IdentityTransport.OpImage (names (fixed q c) env) env env) ops targets := by
  refine ⟨ops.map (operation (fixed q c)), ?_, trace_images (fixed q c) env ops⟩
  rw [materialized, accepted]
  rfl

/-- Exact memory execution transports without supplying a new ledger or per-node proof. -/
theorem memory (q : Reg → Nat) (c : CReg → Nat) (fuel : Nat) (globals : Bindings)
    (gadgets : List SysGadget) (source : SysProg) (env : String → Nat) (timing : SysParams)
    (state : Lifetimes.Ledger) :
    (materialize fuel globals (gadgets.map (SystemTraversal.gadget (morphism q c)))
      (SystemTraversal.program (morphism q c) source)).bind
        (fun ops ↦ Lifetimes.run timing env ops
          (IdentityTransport.memory (names (fixed q c) env) state)) =
    ((materialize fuel globals gadgets source).bind
      (fun ops ↦ Lifetimes.run timing env ops state)).map
        (IdentityTransport.memory (names (fixed q c) env)) := by
  rw [materialized]
  cases result : materialize fuel globals gadgets source with
  | none => rfl
  | some ops => exact memory_execution (fixed q c) env timing ops state

/-- Historical uniqueness follows from the original source certificate, even after release. -/
theorem ssa (q : Reg → Nat) (c : CReg → Nat) (fuel : Nat) (globals : Bindings)
    (gadgets : List SysGadget) (source : SysProg) (ops : List SysOp) (env : String → Nat)
    (expanded : materialize fuel globals gadgets source = some ops)
    (accepted : WholeTraceSSA.check env ops = true) :
    ∃ targets, materialize fuel globals (gadgets.map (SystemTraversal.gadget (morphism q c)))
        (SystemTraversal.program (morphism q c) source) = some targets ∧
      WholeTraceSSA.check env targets = true := by
  obtain ⟨targets, result, transported⟩ := images q c fuel globals gadgets source ops expanded env
  exact ⟨targets, result, WholeTraceSSA.transported_checked transported accepted⟩

#verify_clean site_closed
#verify_clean declaration_extent
#verify_clean declared_index
#verify_clean band_closed
#verify_clean operation_closed
#verify_clean substitution
#verify_clean instantiation
#verify_clean materialized
#verify_clean images
#verify_clean memory
#verify_clean ssa

end FormalRV.Compile.FrameTraversal
