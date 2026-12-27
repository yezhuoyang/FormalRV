import FormalRV.QParamSpecPPM.ScopedPackets.ScopedPrimitiveRotation
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunAllocation

/-!
# Scoping and allocation of an emitted rotation run

This module gives the actual scoping and allocation of an emitted rotation run. It defines `items`,
`blocks`, `finalBase`, `finalMap` and `preparationCount`, and proves `inline_blocks`, `inline_emitted`,
`allocated_right` and `allocated`. The raw compiler reservation counter is threaded independently of the
scoper's preparation base; a positive T advances the first by three and the second by two. Neither the
run nor its merged rotation list is split at source-gate boundaries.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRunAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamPPM.TInjectionPin
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (Item stages rightCommand)

def items (cfg : Placement) : GExpr → Cursor → List RotSym → List Item
  | _, _, [] => []
  | base, st, r :: rs => ⟨r, base, st⟩ ::
      items cfg (ScopedPrimitiveRotation.nextBase base r) (PrimitiveRotation.after cfg st r) rs

def blocks : GExpr → List RotSym → List QParamPPMAST
  | _, [] => []
  | base, r :: rs => ScopedPrimitiveRotation.output base r ::
      blocks (ScopedPrimitiveRotation.nextBase base r) rs

def finalBase : GExpr → List RotSym → GExpr
  | base, [] => base
  | base, r :: rs => finalBase (ScopedPrimitiveRotation.nextBase base r) rs

def finalMap : AMap → List RotSym → AMap
  | am, [] => am
  | am, r :: rs => finalMap (ScopedPrimitiveRotation.nextMap am r) rs

def preparationCount (rs : List RotSym) : Nat :=
  (rs.map ScopedPrimitiveRotation.preparationCount).sum

theorem finalBase_eval (base : GExpr) (rs : List RotSym) (env : VarEnv) (ae : ArrEnv) :
    (finalBase base rs).eval env ae = base.eval env ae + preparationCount rs := by
  induction rs generalizing base with
  | nil => simp [finalBase, preparationCount]
  | cons r rs ih =>
    simp only [finalBase, ih, ScopedPrimitiveRotation.nextBase_eval, preparationCount,
      List.map_cons, List.sum_cons, Nat.add_assoc]

theorem rotations_items (cfg : Placement) (base : GExpr) (st : Cursor) (rs : List RotSym) :
    (items cfg base st rs).map Item.rotation = rs := by
  induction rs generalizing base st with
  | nil => rfl
  | cons r rs ih => simp only [items, List.map_cons, ih]

theorem blocks_items (cfg : Placement) (base : GExpr) (st : Cursor) (rs : List RotSym) :
    (items cfg base st rs).map (fun i ↦ ScopedPrimitiveRotation.output i.site i.rotation) =
      blocks base rs := by
  induction rs generalizing base st with
  | nil => rfl
  | cons r rs ih => simp only [items, blocks, List.map_cons, ih]

theorem inline_leaf (gs : PPMGadgetEnv) (fuel : Nat) (base rawSite : GExpr) (am : AMap)
    (r : RotSym) (hc : closedE r.exp = true) (he : PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q) (hf : 16 ≤ fuel) :
    inlineAt gs fuel base am (rotToPPM rawSite r) =
      some (ScopedPrimitiveRotation.output base r,
        ScopedPrimitiveRotation.nextBase base r, ScopedPrimitiveRotation.nextMap am r) := by
  have hh := ScopedPrimitiveRotation.inline gs (fuel - 16) base rawSite am r hc he hq
  rwa [Nat.sub_add_cancel hf] at hh

/-- This is an equality about the existing scoper, not a new target emitter. -/
theorem inline_blocks (gs : PPMGadgetEnv) (rawBase : GExpr) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q) :
    ∀ (base : GExpr) (used : Nat) (am : AMap) (fuel : Nat), rs.length + 16 ≤ fuel →
      inlineAt gs fuel base am
        (QParamPPMAST.seqAll (PrimitiveRunAllocation.blocks rawBase used rs)) =
      some (QParamPPMAST.seqAll (blocks base rs), finalBase base rs, finalMap am rs) := by
  induction rs with
  | nil =>
    intro base used am fuel hf
    cases fuel with
    | zero => simp at hf
    | succ fuel => rfl
  | cons r rs ih =>
    intro base used am fuel hf
    have hr := hp r (by simp)
    have hqr := hq r (by simp)
    cases rs with
    | nil =>
      exact inline_leaf gs fuel base (.add rawBase (.lit used)) am r hr.1 hr.2 hqr
        (by simpa using! le_trans (by decide : 16 ≤ 1 + 16) hf)
    | cons s ss =>
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        have hh := inline_leaf gs fuel base (.add rawBase (.lit used)) am r hr.1 hr.2 hqr
          (by simp only [List.length_cons] at hf; omega)
        have ht := ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))
          (ScopedPrimitiveRotation.nextBase base r) (used + rotAncSlots r)
          (ScopedPrimitiveRotation.nextMap am r) fuel
          (by simp only [List.length_cons] at hf ⊢; omega)
        exact ScopedCalls.derives_app gs fuel base _ _ am _ _ _ _ _ _ hh ht

theorem inline_emitted (gs : PPMGadgetEnv) (fuel : Nat) (base rawBase : GExpr) (am : AMap)
    (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q) (hf : rs.length + 16 ≤ fuel) :
    inlineAt gs fuel base am (rotsToPPMFrom rawBase rs).1 =
      some (QParamPPMAST.seqAll (blocks base rs), finalBase base rs, finalMap am rs) := by
  rw [PrimitiveRunAllocation.emitted]
  exact inline_blocks gs rawBase rs hp hq base 0 am fuel hf

theorem allocated_right (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    ∀ base st, AllocatedAs cfg st (PrimitiveRunAllocation.after cfg st rs) ae dim env
      (QParamPPMAST.seqAll (blocks base rs))
      (rightCommand (stages cfg env ae dim (items cfg base st rs))) := by
  induction rs with
  | nil => intro base st; exact AllocatedAs.nop cfg st ae dim env
  | cons r rs ih =>
    intro base st
    have hr := hp r (by simp)
    have ht := ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
      (ScopedPrimitiveRotation.nextBase base r) (PrimitiveRotation.after cfg st r)
    have hh := ScopedPrimitiveRotation.allocated cfg st env ae dim base base r hr.1 hr.2 rfl
    cases rs with
    | nil => exact hh
    | cons s ss => exact hh.app ht

theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    AllocatedAs cfg st (PrimitiveRunAllocation.after cfg st rs) ae dim env
      (QParamPPMAST.seqAll (blocks base rs))
      (commandFrom (stages cfg env ae dim (items cfg base st rs)) Com.cskip) := by
  apply (allocated_right cfg env ae dim rs hp base st).congr
  intro ρ
  exact PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ

#verify_clean finalBase_eval
#verify_clean rotations_items
#verify_clean blocks_items
#verify_clean inline_emitted
#verify_clean allocated

end FormalRV.QParamSpecPPM.ScopedRunAllocation
