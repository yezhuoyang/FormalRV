import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Basis.Rail

/-!
# Rows bound to a placement

A spec whose first binder is the placement `∀ base < dim .` states its families in absolute
coordinates. The language places circuits (`@ shift(off)`), never assertions, and `Block` takes one
command, so such a row is stated one placement at a time: `PlacedRow` is `Block`'s body at
`base := off` for the command placed at `off`. `placedRow_iff_block` shows it is `Block` when the
command does not depend on the placement; `placedRow_of_blocks` and `block_of_placedRow` move
between a placed row and the blocks of the spec without its placement binder.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail

/-- `Block`'s clause at the first binder's value, of the command placed there -/
noncomputable def PlacedRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : Nat → BaseCom dim) : Prop :=
  ∀ off, off < dim → underBinders de fuel b.binders.tail (c.withVar "base" (off : ℂ))
    (fun cc ↦ SProp'.holds de fuel cc b.requires → BlockAt b de fuel cc dim (C off))

theorem placedRow_iff_block (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rest : List (String × Option SExpr)) (hb : b.binders = ("base", some (.var "dim")) :: rest)
    (hdim : c.lookupVar "dim" = (dim : ℂ)) (C : BaseCom dim) :
    PlacedRow b de fuel c dim (fun _ ↦ C) ↔ Block b de fuel c dim C := by
  unfold PlacedRow Block
  rw [hb]
  simp only [List.tail_cons, underBinders, valN_toN (valN_var de fuel c "dim" dim hdim)]

/-- A placed row from one block per placement of the spec without its placement binder. -/
theorem placedRow_of_blocks (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rest : List (String × Option SExpr)) (hb : b.binders = ("base", some (.var "dim")) :: rest)
    (C : Nat → BaseCom dim)
    (h : ∀ off, off < dim →
      Block { b with binders := rest } de fuel (c.withVar "base" (off : ℂ)) dim (C off)) :
    PlacedRow b de fuel c dim C := by
  intro off hoff
  rw [hb, List.tail_cons]
  exact h off hoff

/-- A placed row's clause at one placement is the block of the spec without its placement. -/
theorem block_of_placedRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rest : List (String × Option SExpr)) (hb : b.binders = ("base", some (.var "dim")) :: rest)
    (C : Nat → BaseCom dim) (h : PlacedRow b de fuel c dim C) (off : Nat) (hoff : off < dim) :
    Block { b with binders := rest } de fuel (c.withVar "base" (off : ℂ)) dim (C off) := by
  have h' := h off hoff
  rw [hb, List.tail_cons] at h'
  exact h'

#verify_clean placedRow_iff_block
#verify_clean placedRow_of_blocks
#verify_clean block_of_placedRow

end FormalRV.QParamSpec.Hoare
