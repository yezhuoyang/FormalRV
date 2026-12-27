import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.Compile.Source.SourceIndex

/-!
# A checked upper bound on immediate self-call visits

This module bounds the immediate self-call visits of a body, `visits`, including loop multiplicity. A
`Bound` derivation (built by `generate`) is sound: `Bound.sound` gives `visits name ctx program ≤ bound`,
with constant loop counts handled by `Constant` (`Constant.sound`) and sequences by `sum_bound`. Both
parameter arms and runtime guard bodies reserve space conservatively. This counts one body traversal, not
recursive descendants; the resource recurrence accounts for descendants.
-/

namespace FormalRV.Compile.SelfCallMultiplicity

open FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang (GExpr)

structure Constant (source : GExpr) (value : Nat) where
  index : FormalRV.QEC.Parametric.IdxExpr
  lowered : SourceIndex.lower source = some index
  folded : ArtifactSurface.foldIndex index = .lit value

def constant (source : GExpr) : Option (Σ value, Constant source value) :=
  match lowered : SourceIndex.lower source with
  | none => none
  | some index =>
      match folded : ArtifactSurface.foldIndex index with
      | .lit value => some ⟨value, ⟨index, lowered, folded⟩⟩
      | _ => none

theorem Constant.sound (c : Constant source value) (ctx : Context) : ctx.index source = value := by
  rw [Context.index, SourceIndex.sound source c.index ctx.env ctx.aenv c.lowered,
    ← ArtifactSurface.foldIndex_correct, c.folded]
  rfl

def visits (name : String) (ctx : Context) : QParamPPMAST → Nat
  | .call callee _ _ => if callee = name then 1 else 0
  | .app a b => visits name ctx a + visits name ctx b
  | .ite pred a b => if pred.eval ctx.env ctx.aenv then visits name ctx a else visits name ctx b
  | .cond _ body => visits name ctx body
  | .condNot _ body => visits name ctx body
  | .embed off body => visits name (ctx.embedded off) body
  | .forRange binder lo hi body | .forRangeH binder lo hi body =>
      ((List.range (ctx.index hi - ctx.index lo)).map fun i ↦
        visits name { ctx with env := (binder, ctx.index lo + i) :: ctx.env } body).sum
  | .forRangeDown binder hi body =>
      ((List.range (ctx.index hi)).reverse.map fun i ↦
        visits name { ctx with env := (binder, i) :: ctx.env } body).sum
  | _ => 0

inductive Bound (name : String) : QParamPPMAST → Nat → Type where
  | leaf (zero : ∀ ctx, visits name ctx program = 0) : Bound name program 0
  | call (callee args placement) : Bound name (.call callee args placement)
      (if callee = name then 1 else 0)
  | seq (a : Bound name first x) (b : Bound name second y) : Bound name (.app first second) (x + y)
  | choice (a : Bound name first x) (b : Bound name second y) :
      Bound name (.ite pred first second) (x + y)
  | guard (inside : Bound name body count) : Bound name (.cond site body) count
  | guardNot (inside : Bound name body count) : Bound name (.condNot site body) count
  | embed (inside : Bound name body count) : Bound name (.embed off body) count
  | range (lower : Constant lo l) (upper : Constant hi h) (inside : Bound name body count) :
      Bound name (.forRange binder lo hi body) ((h - l) * count)
  | headFirst (lower : Constant lo l) (upper : Constant hi h) (inside : Bound name body count) :
      Bound name (.forRangeH binder lo hi body) ((h - l) * count)
  | descending (upper : Constant hi h) (inside : Bound name body count) :
      Bound name (.forRangeDown binder hi body) (h * count)
  | rangeSpan (span : Constant (.sub hi lo) trips) (inside : Bound name body count) :
      Bound name (.forRange binder lo hi body) (trips * count)
  | headFirstSpan (span : Constant (.sub hi lo) trips) (inside : Bound name body count) :
      Bound name (.forRangeH binder lo hi body) (trips * count)
  | rangeZero (inside : Bound name body 0) : Bound name (.forRange binder lo hi body) 0
  | headFirstZero (inside : Bound name body 0) : Bound name (.forRangeH binder lo hi body) 0
  | descendingZero (inside : Bound name body 0) : Bound name (.forRangeDown binder hi body) 0

theorem sum_bound (xs : List α) (f : α → Nat) (bound : Nat) (small : ∀ i ∈ xs, f i ≤ bound) :
    (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h := small head (by simp)
      have t := ih (fun i hi ↦ small i (by simp [hi]))
      omega

theorem Bound.sound (b : Bound name program bound) (ctx : Context) :
    visits name ctx program ≤ bound := by
  induction b generalizing ctx with
  | leaf zero => simp [zero]
  | call => exact Nat.le_refl _
  | seq a b ia ib => exact Nat.add_le_add (ia ctx) (ib ctx)
  | choice a b ia ib =>
      simp only [visits]
      split
      · exact (ia ctx).trans (Nat.le_add_right _ _)
      · exact (ib ctx).trans (Nat.le_add_left _ _)
  | guard body ih => exact ih ctx
  | guardNot body ih => exact ih ctx
  | embed body ih => exact ih _
  | @range loIndex lower hiIndex upper program count binder lo hi body ih
    | @headFirst loIndex lower hiIndex upper program count binder lo hi body ih =>
      unfold visits
      have h := sum_bound (List.range (ctx.index hiIndex - ctx.index loIndex))
        (fun i ↦ visits name { ctx with env := (binder, ctx.index loIndex + i) :: ctx.env }
          program) count (fun i _ ↦ ih _)
      simpa only [List.length_range, lo.sound ctx, hi.sound ctx] using! h
  | @descending hiIndex upper program count binder hi body ih =>
      unfold visits
      have h := sum_bound (List.range (ctx.index hiIndex)).reverse
        (fun i ↦ visits name { ctx with env := (binder, i) :: ctx.env } program) count
        (fun i _ ↦ ih _)
      simpa only [List.length_reverse, List.length_range, hi.sound ctx] using! h
  | @rangeSpan hiIndex loIndex trips program count binder span body ih
    | @headFirstSpan hiIndex loIndex trips program count binder span body ih =>
      have spanValue : ctx.index hiIndex - ctx.index loIndex = trips := span.sound ctx
      have h := sum_bound (List.range (ctx.index hiIndex - ctx.index loIndex))
        (fun i ↦ visits name { ctx with env := (binder, ctx.index loIndex + i) :: ctx.env }
          program) count (fun i _ ↦ ih _)
      simpa only [visits, List.length_range, spanValue] using! h

  | @rangeZero program binder lo hi body ih | @headFirstZero program binder lo hi body ih =>
      unfold visits
      have h := sum_bound (List.range (ctx.index hi - ctx.index lo))
        (fun i ↦ visits name { ctx with env := (binder, ctx.index lo + i) :: ctx.env }
          program) 0 (fun i _ ↦ ih _)
      simpa using! h
  | @descendingZero program binder hi body ih =>
      unfold visits
      have h := sum_bound (List.range (ctx.index hi)).reverse
        (fun i ↦ visits name { ctx with env := (binder, i) :: ctx.env } program) 0
        (fun i _ ↦ ih _)
      simpa using! h

def generate (name : String) (program : QParamPPMAST) :
    Option (Σ count, Bound name program count) :=
  match program with
  | .call callee args placement => some ⟨_, .call callee args placement⟩
  | .app a b => do
      let a ← generate name a
      let b ← generate name b
      return ⟨_, .seq a.2 b.2⟩
  | .ite _pred a b => do
      let a ← generate name a
      let b ← generate name b
      return ⟨_, .choice a.2 b.2⟩
  | .cond _site body => do
      let b ← generate name body
      return ⟨_, .guard b.2⟩
  | .condNot _site body => do
      let b ← generate name body
      return ⟨_, .guardNot b.2⟩
  | .embed _off body => do
      let b ← generate name body
      return ⟨_, .embed b.2⟩
  | .forRange _binder lo hi body => do
      let b ← generate name body
      if zero : b.1 = 0 then return ⟨0, .rangeZero (zero ▸ b.2)⟩
      else
        let span ← constant (.sub hi lo)
        return ⟨_, .rangeSpan span.2 b.2⟩
  | .forRangeH _binder lo hi body => do
      let b ← generate name body
      if zero : b.1 = 0 then return ⟨0, .headFirstZero (zero ▸ b.2)⟩
      else
        let span ← constant (.sub hi lo)
        return ⟨_, .headFirstSpan span.2 b.2⟩
  | .forRangeDown _binder hi body => do
      let b ← generate name body
      if zero : b.1 = 0 then return ⟨0, .descendingZero (zero ▸ b.2)⟩
      else
        let h ← constant hi
        return ⟨_, .descending h.2 b.2⟩
  | .nop | .gate _ | .rot _ | .meas _ _ | .measP _ _ | .frameP _ | .frameC _
      | .prepMagic _ _ | .ppmRot _ _ _ _ _ _ _ _ | .parityC _ _ _ _ _
      | .prepAutoCcz _ => some ⟨0, .leaf (fun _ ↦ rfl)⟩

#verify_clean Constant.sound
#verify_clean Bound.sound
#verify_clean generate

end FormalRV.Compile.SelfCallMultiplicity
