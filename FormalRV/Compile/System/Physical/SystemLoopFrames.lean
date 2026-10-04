import FormalRV.Compile.System.Physical.PublicFrame
import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk
import FormalRV.QParamSpecSys.SSA.CursorSSA

/-! R2's fixed-pitch loop allocator composes one local SSA contract per iteration.
The existing symbolic bound walk proves every changing width fits its pitch; the existing
public-frame transport constructs relocation proofs. Namespace reservations include retired
ancillas and factory workspaces. They are not live-qubit bounds. Source/body correspondence,
borrowed interfaces and machine/protocol admission remain separate obligations. -/
namespace FormalRV.Compile.SystemLoopFrames

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open WholeTraceSSA CursorSSA
set_option autoImplicit false

def frame (base : Cursor) : PublicFrame.Frame :=
  ⟨fun reg ↦ .lit (base (quantum (reg, 0)).space),
    fun reg ↦ .lit (base (classical (reg, 0)).space)⟩

def move (base : Cursor) (ops : List SysOp) : List SysOp :=
  ops.map (PublicFrame.operation (frame base))

def identity (base : Cursor) (key : Identity) : Identity :=
  ⟨key.space, base key.space + key.index⟩

theorem moved_identities (env : String → Nat) (base : Cursor) (ops : List SysOp) :
    identities env (move base ops) = (identities env ops).map (identity base) := by
  have images := PublicFrame.trace_images (frame base) env ops
  obtain ⟨allocations, records⟩ := transported_histories images
  simp only [identities, move, allocations, records, List.map_append, List.map_map]
  congr 1

/-- All per-operation relocation evidence is inferred; the caller supplies only the local frame. -/
theorem relocate {env : String → Nat} {width : Cursor} {ops : List SysOp}
    (proved : CursorSSA.Certificate env 0 width ops) (base : Cursor) :
    CursorSSA.Certificate env base width (move base ops) := by
  constructor
  · exact transported_checked (PublicFrame.trace_images (frame base) env ops) proved.ssa
  · intro key member
    rw [moved_identities] at member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    have bounded := proved.bounded original present
    simp only [Inside, Pi.zero_apply, zero_add] at bounded
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left bounded.2 _⟩

theorem widen {env : String → Nat} {base small large : Cursor} {ops : List SysOp}
    (proved : CursorSSA.Certificate env base small ops)
    (fits : ∀ space, small space ≤ large space) :
    CursorSSA.Certificate env base large ops := by
  refine ⟨proved.ssa, ?_⟩
  intro key member
  have inside := proved.bounded key member
  exact ⟨inside.1, inside.2.trans_le (Nat.add_le_add_left (fits key.space) _)⟩

def iterations (count : Nat) (base pitch : Cursor) (body : Nat → List SysOp) : List SysOp :=
  (List.range count).flatMap (fun i ↦ move (fun space ↦ base space + i * pitch space) (body i))

/-- Arbitrary changing gadget bodies compose using their local widths and proofs, without
quadratic cross-iteration disjointness checks or an expanded whole-loop SSA proof. -/
theorem loop (env : String → Nat) (count : Nat) (base pitch : Cursor)
    (width : Nat → Cursor) (body : Nat → List SysOp)
    (locals : ∀ i < count, CursorSSA.Certificate env 0 (width i) (body i))
    (fits : ∀ i < count, ∀ space, width i space ≤ pitch space) :
    CursorSSA.Certificate env base (fun space ↦ count * pitch space)
      (iterations count base pitch body) := by
  have parts (i : Nat) (hi : i < count) :
      CursorSSA.Certificate env (fun space ↦ base space + i * pitch space) pitch
        (move (fun space ↦ base space + i * pitch space) (body i)) :=
    widen (relocate (locals i hi) _) (fits i hi)
  exact ⟨loop_checked env count _ base pitch (fun i hi ↦ (parts i hi).ssa)
    (fun i hi ↦ (parts i hi).bounded),
    loop_bounded env count _ base pitch (fun i hi ↦ (parts i hi).bounded)⟩

structure Pitches (binder : String) (lo hi : IdxExpr) (width : Fin 6 → IdxExpr) where
  upper : Fin 6 → IdxExpr
  checked : ∀ space, SymbolicBoundWalk.boundOver binder lo hi (width space) = some (upper space)

/-- The same certified bound computation is used by the source and system compiler rules. -/
def infer (binder : String) (lo hi : IdxExpr) (width : Fin 6 → IdxExpr) :
    Option (Pitches binder lo hi width) := do
  let bounds ← (List.finRange 6).mapM (fun space ↦ SymbolicBoundWalk.boundOver binder lo hi
    (width space))
  if length : bounds.length = 6 then
    let upper : Fin 6 → IdxExpr := fun space ↦ bounds.get ⟨space.val, by omega⟩
    if checked : ∀ space, SymbolicBoundWalk.boundOver binder lo hi (width space) =
        some (upper space) then
      return ⟨upper, checked⟩
    else none
  else none

theorem Pitches.fits {binder : String} {lo hi : IdxExpr} {width : Fin 6 → IdxExpr}
    (pitches : Pitches binder lo hi width) (env : String → Nat) (i : Nat)
    (inside : i < hi.eval env - lo.eval env) (space : Fin 6) :
    (width space).eval (IndexScope.bind env binder (lo.eval env + i)) ≤
      (pitches.upper space).eval env :=
  (SymbolicBoundWalk.sound _ _ _ _ _ (pitches.checked space)).2 env [] _ (by omega) (by omega)

theorem Pitches.caller_scope {binder : String} {lo hi : IdxExpr} {width : Fin 6 → IdxExpr}
    (pitches : Pitches binder lo hi width) (space : Fin 6) :
    IndexScope.absent binder (pitches.upper space) = true :=
  (SymbolicBoundWalk.sound _ _ _ _ _ (pitches.checked space)).1

/-- Only the universally quantified local gadget contract remains. Width domination and
cross-iteration identity separation are constructed from the compiler's symbolic pitches. -/
theorem Pitches.certify {binder : String} {lo hi : IdxExpr} {width : Fin 6 → IdxExpr}
    (pitches : Pitches binder lo hi width) (env : String → Nat) (base : Cursor)
    (body : Nat → List SysOp)
    (locals : ∀ i < hi.eval env - lo.eval env, CursorSSA.Certificate env 0
      (fun space ↦ (width space).eval (IndexScope.bind env binder (lo.eval env + i))) (body i)) :
    CursorSSA.Certificate env base
      (fun space ↦ (hi.eval env - lo.eval env) * (pitches.upper space).eval env)
      (iterations (hi.eval env - lo.eval env) base
        (fun space ↦ (pitches.upper space).eval env) body) :=
  loop env _ base _ _ body locals (pitches.fits env)

/-- A proved loop has the ordinary cursor interface, so a later gadget needs no loop-specific
SSA argument. Historical identities remain reserved after the physical qubits are released. -/
theorem continuation {env : String → Nat} {base width laterWidth : Cursor}
    {before after : List SysOp} (first : CursorSSA.Certificate env base width before)
    (second : CursorSSA.Certificate env (base + width) laterWidth after) :
    CursorSSA.Certificate env base (width + laterWidth) (before ++ after) :=
  CursorSSA.append first second

#verify_clean moved_identities
#verify_clean relocate
#verify_clean widen
#verify_clean loop
#verify_clean infer
#verify_clean Pitches.fits
#verify_clean Pitches.caller_scope
#verify_clean Pitches.certify
#verify_clean continuation

end FormalRV.Compile.SystemLoopFrames
