import FormalRV.Compile.Passes.Locality
import FormalRV.Compile.Passes.Layout.LayoutCall

/-!
# The `fuse-fanout` obligation of a printed program (`FanOK`)

A fused fan-out block extracts the checks of every block of its family range, selected or not. Its
simulation needs, at the parameter point, that these blocks are blocks a locality law speaks of
and that they lie on wires of the layout (so the encoded state is in their codespace). Neither
`QOK` (model obligations) nor `LeavesOK` (source obligations, which see only the selected trips)
says so. `FanOK` is that obligation, structural like `QOK`: an extraction carrying a fan range
asks it of its blocks, every other statement asks nothing, a call asks it of the callee
(`FCallOK`). A program without a fan range satisfies it outright (`fanOK_of_noFan`).

`wire` is the layout's predicate on ground factors (`fun f ↦ ∃ w, groundWord N dc lw k f = some w`
in the layout proofs); keeping it a parameter keeps this module below the layout.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.AddressedPauliMatrix (address)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The obligation of one statement: an extraction over parents `ps` and a fan range covers
blocks of one locality law, on wires of the layout. -/
def FanStmtOK (M : Model d) (wire : GroundFactor → Prop) (env : Env) : Stmt → Prop
  | .extract _ (some ⟨_, _, _, _, some ps, some fan⟩) => ∃ L : M.Local,
      ∀ f ∈ env.extractParents ps (some fan), address f ∈ L.valid ∧ wire f
  | _ => True

/-- The obligation of every statement a run reaches; calls ask `fcallOK`. -/
def FanOK (M : Model d) (wire : GroundFactor → Prop)
    (fcallOK : Env → String → List IdxExpr → Prop) (env : Env) : Prog → Prop
  | .skip => True
  | .stmt i => FanStmtOK M wire env i
  | .seq a b => FanOK M wire fcallOK env a ∧ FanOK M wire fcallOK env b
  | .forRange v lo hi b => ∀ j, j < env.eval hi - env.eval lo →
      FanOK M wire fcallOK (env.bind v (env.eval lo + j)) b
  | .guard _ b => FanOK M wire fcallOK env b
  | .call g args => fcallOK env g args

/-- The callee's obligation at a call, `n` calls deep. -/
def FCallOK (M : Model d) (wire : GroundFactor → Prop) (qgs : List Gadget) :
    Nat → Env → String → List IdxExpr → Prop
  | 0 => fun _ _ _ ↦ True
  | n + 1 => fun env g args ↦ ∀ qg, qgs.find? (fun h ↦ h.gname == g) = some qg →
      ∀ callee, enter env qg args = some callee →
        FanOK M wire (FCallOK M wire qgs n) callee qg.gbody

/-- A statement carries no fan range. -/
def noFanStmt : Stmt → Bool
  | .extract _ (some ⟨_, _, _, _, _, some _⟩) => false
  | _ => true

/-- A program carries no fan range (calls are judged by their gadgets). -/
def noFan : Prog → Bool
  | .skip => true
  | .stmt i => noFanStmt i
  | .seq a b => noFan a && noFan b
  | .forRange _ _ _ b => noFan b
  | .guard _ b => noFan b
  | .call _ _ => true

theorem fanStmtOK_of_noFan (M : Model d) (wire : GroundFactor → Prop) (env : Env) :
    ∀ i : Stmt, noFanStmt i = true → FanStmtOK M wire env i := by
  intro i h
  cases i with
  | extract r x =>
      cases x with
      | none => trivial
      | some site =>
          obtain ⟨_, _, _, _, ps, efan⟩ := site
          cases efan with
          | none => cases ps <;> trivial
          | some _ => simp [noFanStmt] at h
  | _ => trivial

theorem fanOK_of_noFan' (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} (hcall : ∀ env g args, fcallOK env g args) :
    ∀ (q : Prog) (env : Env), noFan q = true → FanOK M wire fcallOK env q
  | .skip, _, _ => trivial
  | .stmt i, env, h => fanStmtOK_of_noFan M wire env i h
  | .seq a b, env, h => by
      simp only [noFan, Bool.and_eq_true] at h
      exact ⟨fanOK_of_noFan' M wire hcall a env h.1, fanOK_of_noFan' M wire hcall b env h.2⟩
  | .forRange _ _ _ b, env, h => fun j _ ↦ fanOK_of_noFan' M wire hcall b _ h
  | .guard _ b, env, h => fanOK_of_noFan' M wire hcall b env h
  | .call g args, env, _ => hcall env g args

/-- Calls into gadgets without fan ranges ask nothing. -/
theorem fcallOK_of_noFan (M : Model d) (wire : GroundFactor → Prop) (qgs : List Gadget)
    (hgs : ∀ qg ∈ qgs, noFan qg.gbody = true) :
    ∀ n env g args, FCallOK M wire qgs n env g args
  | 0, _, _, _ => trivial
  | n + 1, _, _, _ => fun qg hqg _ _ ↦
      fanOK_of_noFan' M wire (fcallOK_of_noFan M wire qgs hgs n) qg.gbody _
        (hgs qg (List.mem_of_find?_eq_some hqg))

/-- **`fanOK_of_noFan`**: a program and gadgets without fan ranges meet the obligation at every
point and every call depth. Every existing caller discharges `FanOK` with this lemma and
`decide` on `noFan`. -/
theorem fanOK_of_noFan (M : Model d) (wire : GroundFactor → Prop) (qgs : List Gadget) (n : Nat)
    (hgs : ∀ qg ∈ qgs, noFan qg.gbody = true) (q : Prog) (hq : noFan q = true) (env : Env) :
    FanOK M wire (FCallOK M wire qgs n) env q :=
  fanOK_of_noFan' M wire (fcallOK_of_noFan M wire qgs hgs n) q env hq

/-! ## The obligation of a converted program

The layout's derivation and the printed body are compared up to conversion (`Conv.conv`); the
obligation moves along it as `QOK` does (`Layout.qok_conv`). -/

theorem fanStmtOK_c (M : Model d) (wire : GroundFactor → Prop) (env : Env) (i : Stmt) :
    FanStmtOK M wire env (Conv.cStmt i) ↔ FanStmtOK M wire env i := by
  cases i with
  | extract r x =>
      cases x with
      | none => simp only [Conv.cStmt, Option.map_none, FanStmtOK]
      | some x =>
          obtain ⟨eblk, edst, eblocks, eanc, eparents, efan⟩ := x
          cases eparents <;> cases efan <;>
            simp only [Conv.cStmt, Option.map_some, Option.map_none, Conv.cExtract, FanStmtOK,
              Env.extractParents, Conv.target_c]
  | mergeOp t m => cases m <;> simp only [Conv.cStmt, Option.map_none, Option.map_some, FanStmtOK]
  | magic kind c x => cases x <;>
    simp only [Conv.cStmt, Option.map_none, Option.map_some, FanStmtOK]
  | split x => cases x <;> simp only [Conv.cStmt, Option.map_none, Option.map_some, FanStmtOK]
  | _ => simp only [Conv.cStmt, FanStmtOK]

theorem fanOK_c (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} (hq : Layout.QCallRespects fcallOK) :
    ∀ (q : Prog) (env : Env), FanOK M wire fcallOK env (Conv.cProg q) ↔ FanOK M wire fcallOK env q
  | .skip, _ => Iff.rfl
  | .stmt i, env => fanStmtOK_c M wire env i
  | .seq a b, env => by
      simp only [Conv.cProg, FanOK, fanOK_c M wire hq a env, fanOK_c M wire hq b env]
  | .forRange v lo hi b, env => by
      simp only [Conv.cProg, FanOK, Conv.eval_ce]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ fanOK_c M wire hq b _
  | .call n args, env => by
      simp only [Conv.cProg, FanOK]
      exact hq env n _ _ (by simp [List.map_map, Function.comp_def, Conv.eval_ce])
  | .guard sels b, env => by
      simp only [Conv.cProg, FanOK, fanOK_c M wire hq b env]

theorem fanOK_ofItems (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} (env : Env) :
    ∀ xs : List Prog, FanOK M wire fcallOK env (Conv.ofItems xs) ↔
      ∀ x ∈ xs, FanOK M wire fcallOK env x
  | [] => by simp [Conv.ofItems, FanOK]
  | [x] => by simp [Conv.ofItems]
  | x :: y :: ys => by
      rw [show Conv.ofItems (x :: y :: ys) = .seq x (Conv.ofItems (y :: ys)) from rfl]
      simp only [FanOK, fanOK_ofItems M wire env (y :: ys), List.forall_mem_cons]

theorem fanOK_items (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} :
    ∀ (q : Prog) (env : Env),
      FanOK M wire fcallOK env (Conv.ofItems (Conv.items q)) ↔ FanOK M wire fcallOK env q
  | .skip, env => by simp [Conv.items, Conv.ofItems, FanOK]
  | .stmt i, env => by simp [Conv.items, Conv.ofItems]
  | .call n args, env => by simp [Conv.items, Conv.ofItems]
  | .seq a b, env => by
      rw [Conv.items, fanOK_ofItems, List.forall_mem_append, ← fanOK_ofItems, ← fanOK_ofItems,
        fanOK_items M wire a env, fanOK_items M wire b env]
      rfl
  | .forRange v lo hi b, env => by
      simp only [Conv.items, Conv.ofItems, FanOK]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ fanOK_items M wire b _
  | .guard sels b, env => by
      simp only [Conv.items, Conv.ofItems, FanOK]
      exact fanOK_items M wire b env

/-- **The printed program's fan obligation is the rules' output's.** -/
theorem fanOK_conv (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} (hq : Layout.QCallRespects fcallOK)
    {q q' : Prog} (hc : Conv.conv q q' = true) {env : Env}
    (h : FanOK M wire fcallOK env q') : FanOK M wire fcallOK env q := by
  have hn : Conv.normal q = Conv.normal q' := by simpa [Conv.conv] using hc
  rw [← fanOK_c M wire hq q, ← fanOK_items]
  show FanOK M wire fcallOK env (Conv.normal q)
  rw [hn]
  show FanOK M wire fcallOK env (Conv.ofItems (Conv.items (Conv.cProg q')))
  rw [fanOK_items, fanOK_c M wire hq]
  exact h

/-- The same, the other way: conversion is symmetric on normal forms. -/
theorem fanOK_conv' (M : Model d) (wire : GroundFactor → Prop)
    {fcallOK : Env → String → List IdxExpr → Prop} (hq : Layout.QCallRespects fcallOK)
    {q q' : Prog} (hc : Conv.conv q q' = true) {env : Env}
    (h : FanOK M wire fcallOK env q) : FanOK M wire fcallOK env q' := by
  have hn : Conv.normal q = Conv.normal q' := by simpa [Conv.conv] using hc
  rw [← fanOK_c M wire hq q', ← fanOK_items]
  show FanOK M wire fcallOK env (Conv.normal q')
  rw [← hn]
  show FanOK M wire fcallOK env (Conv.ofItems (Conv.items (Conv.cProg q)))
  rw [fanOK_items, fanOK_c M wire hq]
  exact h

/-- A program makes no call. -/
def noCall : Prog → Bool
  | .call _ _ => false
  | .seq a b => noCall a && noCall b
  | .forRange _ _ _ b => noCall b
  | .guard _ b => noCall b
  | _ => true

/-- A program without fan ranges or calls meets the obligation, whatever the calls would ask. -/
theorem fanOK_leaf (M : Model d) (wire : GroundFactor → Prop)
    (fcallOK : Env → String → List IdxExpr → Prop) :
    ∀ (q : Prog) (env : Env), noFan q = true → noCall q = true → FanOK M wire fcallOK env q
  | .skip, _, _, _ => trivial
  | .stmt i, env, h, _ => fanStmtOK_of_noFan M wire env i h
  | .seq a b, env, h, hc => by
      simp only [noFan, noCall, Bool.and_eq_true] at h hc
      exact ⟨fanOK_leaf M wire fcallOK a env h.1 hc.1, fanOK_leaf M wire fcallOK b env h.2 hc.2⟩
  | .forRange _ _ _ b, _, h, hc => fun _ _ ↦ fanOK_leaf M wire fcallOK b _ h hc
  | .guard _ b, env, h, hc => fanOK_leaf M wire fcallOK b env h hc
  | .call _ _, _, _, hc => by simp [noCall] at hc

theorem fcallOK_respects (M : Model d) (wire : GroundFactor → Prop) (qgs : List Gadget) :
    ∀ n, Layout.QCallRespects (FCallOK M wire qgs n)
  | 0 => fun _ _ _ _ _ ↦ Iff.rfl
  | n + 1 => fun env g args args' h ↦ by
      simp only [FCallOK, Layout.enter_congr env _ args args' h]

end FormalRV.Compile.Passes.QecSemantics
