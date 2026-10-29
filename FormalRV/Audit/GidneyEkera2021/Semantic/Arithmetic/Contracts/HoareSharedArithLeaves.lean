import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Swap.HoareSharedSwapRow
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.RelocAdder
import FormalRV.Arithmetic.Cuccaro.CuccaroCorrectness
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Multiplication.MulConst
import FormalRV.QParamSpec.Hoare.ActionOfCellStep
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent

/-!
# Context, geometry and lowerings for GE2021's `cuccaroMAJ` and `cuccaroUMA` rows

This module prepares GE2021's `cuccaroMAJ` and `cuccaroUMA` rows, the leaves of GE2021's shared-file adder
subtree. Both rows are coherent triple Σ-kets over three single wires
(`Σ u < 2 . Σ v < 2 . Σ z < 2 . α(u + 2v + 4z) * (|u⟩_a ⊗ |v⟩_b ⊗ |z⟩_cin)`). The module gives the rows'
requirement `mReq`, context `MCtx` and geometry `MGeom` (three distinct wires below `dim`), and the
lowerings of the parsed calls at `geGadgets` (`cuccaroMAJ_lower`, `cuccaroUMA_lower`). The sections for the
reverse bridge, the basis states and cell actions, the rows' vectors and the two rows themselves are empty:
this module does not prove the two rows.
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
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs geGadgets)

/-! ## §3 The two rows, pinned; context; geometry -/

def mReq : SProp' :=
  .and (.cmp .ne (.var "a") (.var "b"))
    (.and (.cmp .ne (.var "a") (.var "cin"))
      (.and (.cmp .ne (.var "b") (.var "cin"))
        (.and (.cmp .lt (.var "a") (.var "dim"))
          (.and (.cmp .lt (.var "b") (.var "dim")) (.cmp .lt (.var "cin") (.var "dim"))))))

structure MCtx (c : Ctx) (dim a b cin : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  a : c.lookupVar "a" = (a : ℂ)
  b : c.lookupVar "b" = (b : ℂ)
  cin : c.lookupVar "cin" = (cin : ℂ)

theorem MCtx.amps {c : Ctx} {dim a b cin : Nat} (h : MCtx c dim a b cin) (g : ℕ → ℂ) :
    MCtx { c with amps := ("α", g) :: c.amps } dim a b cin :=
  ⟨h.dim, h.a, h.b, h.cin⟩

theorem MCtx.bind {c : Ctx} {dim a b cin : Nat} (h : MCtx c dim a b cin) (name : String)
    (hn : name ∉ ["dim", "a", "b", "cin"]) (z : ℂ) : MCtx (c.withVar name z) dim a b cin := by
  have hne : ∀ x ∈ ["dim", "a", "b", "cin"], name ≠ x := fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "a" (by simp))]; exact h.a,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "b" (by simp))]; exact h.b,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "cin" (by simp))]; exact h.cin⟩

/-- the rows' geometry: three distinct wires below `dim` -/
structure MGeom (dim a b cin : Nat) : Prop where
  ab : a ≠ b
  ac : a ≠ cin
  bc : b ≠ cin
  ha : a < dim
  hb : b < dim
  hc : cin < dim

/-! ## §6 The two rows, and their parsed calls -/

/-- the parsed `cuccaroMAJ` call, at `geGadgets` -/
theorem cuccaroMAJ_lower {aenv : ArrEnv} (dim a b cin G : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (cuccaro_MAJ a b cin)) := by
  have h : (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + cin) (0 + b)))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + cin) (0 + a)))
            (Com.embedU (BaseUCom.CCX (0 + a) (0 + b) (0 + cin))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

/-- the parsed `cuccaroUMA` call, at `geGadgets` -/
theorem cuccaroUMA_lower {aenv : ArrEnv} (dim a b cin G : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (cuccaro_UMA a b cin)) := by
  have h : (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0 + a) (0 + b) (0 + cin)))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + cin) (0 + a)))
            (Com.embedU (BaseUCom.CNOT (0 + a) (0 + b))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

end FormalRV.Audit.GidneyEkera2021.SharedArithLeaves
