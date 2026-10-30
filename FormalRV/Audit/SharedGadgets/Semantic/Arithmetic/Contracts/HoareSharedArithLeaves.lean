import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Swap.HoareSharedSwapRow
import FormalRV.QParamSpec.Basis.Arithmetic.CascadeBasis
import FormalRV.QParamSpec.Hoare.ActionOfCellStep
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex

/-!
# Context, geometry and lowerings for GE2021's `cuccaroMAJ` and `cuccaroUMA` rows: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareSharedArithLeaves` that
read no program: `MCtx`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareSharedArithLeaves` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.GidneyEkera2021.SharedArithLeaves

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.Framework.Boolean (majority)
open FormalRV.QParam (elabAt)

/-! ## §3 The two rows, pinned; context; geometry -/

structure MCtx (c : Ctx) (dim a b cin : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  a : c.lookupVar "a" = (a : ℂ)
  b : c.lookupVar "b" = (b : ℂ)
  cin : c.lookupVar "cin" = (cin : ℂ)

theorem MCtx.bind {c : Ctx} {dim a b cin : Nat} (h : MCtx c dim a b cin) (name : String)
    (hn : name ∉ ["dim", "a", "b", "cin"]) (z : ℂ) : MCtx (c.withVar name z) dim a b cin := by
  have hne : ∀ x ∈ ["dim", "a", "b", "cin"], name ≠ x := fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "a" (by simp))]; exact h.a,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "b" (by simp))]; exact h.b,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "cin" (by simp))]; exact h.cin⟩

end FormalRV.Audit.GidneyEkera2021.SharedArithLeaves
