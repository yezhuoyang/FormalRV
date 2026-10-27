import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.RelocMajRow

/-!
# Setup for the parsed `relocUmaChainRev` row

This module prepares the parsed `relocUmaChainRev` row, the reversed UMA half of the relocated Cuccaro
adder, whose input is the MAJ half's output and whose output is the sum modulo `2^n` with the addend
restored and the carry wire clean. It defines the sum word `sumE` and the writer `outWriter`, proves that
the UMA fold is local and well typed (`umaGate_gIn`, `umaGate_local`, `umaGate_wellTyped`), and gives the
encoding facts `encReloc_off` and `not_mWin`. The row itself on the lowered fold (§3) is not proved in this
module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.RelocUmaRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs cxGadgets relocUmaChainRev_lower)
open FormalRV.Audit.CainXu2026.RelocWords
open FormalRV.Audit.CainXu2026.RelocMajRow

/-! ## §0 The binding and the parse pins -/

def sumE : SExpr := SExpr.mod (SExpr.add (.var "x") (.var "y")) ((SExpr.lit 2).pow (.var "n"))
/-- `|(x+y)%2^n⟩_acc ⊗ |y⟩_add ⊗ |0⟩_carry` -/
def outWriter : Writer :=
  .tensor (.tensor (.ketE sumE accBand) (.ketE (.var "y") addBand)) (.ketConst false carryBand)

/-! ## §1 The UMA fold: window, locality, well-typedness -/

theorem gIn_cuccaro_UMA (P : Nat → Prop) (a b c : Nat) (ha : P a) (hb : P b) (hc : P c) :
    gIn P (cuccaro_UMA a b c) :=
  ⟨⟨ha, hb, hc⟩, ⟨hc, ha⟩, ha, hb⟩

theorem umaGate_gIn (n accBase addBase : Nat) :
    gIn (mWin n accBase addBase) (ascGate (relocUmaGt n accBase addBase) n) := by
  refine gIn_ascGate _ _ _ (fun k hk => ?_)
  rw [relocUmaGt_eq]
  refine gIn_cuccaro_UMA _ _ _ _ ?_ (Or.inl ⟨n - 1 - k, by omega, rfl⟩)
    (Or.inr (Or.inl ⟨n - 1 - k, by omega, rfl⟩))
  by_cases h0 : n - 1 - k = 0
  · rw [if_pos h0]; exact Or.inr (Or.inr rfl)
  · rw [if_neg h0]; exact Or.inr (Or.inl ⟨n - 1 - k - 1, by omega, rfl⟩)

theorem umaGate_local (n accBase addBase : Nat) :
    WindowLocal (mWin n accBase addBase)
      (Gate.applyNat (ascGate (relocUmaGt n accBase addBase) n)) :=
  WindowLocal.ofGIn _ _ (umaGate_gIn n accBase addBase)

theorem umaGate_wellTyped (dim n accBase addBase : Nat) (L : Layout dim n accBase addBase) :
    Gate.WellTyped dim (ascGate (relocUmaGt n accBase addBase) n) := by
  have := L.sep; have := L.fits; have := L.positive
  refine ascGate_wellTyped _ (by omega) _ (fun k hk => ?_)
  rw [relocUmaGt_eq]
  by_cases h0 : n - 1 - k = 0
  · rw [if_pos h0]
    exact cuccaro_UMA_wellTyped dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · rw [if_neg h0]
    exact cuccaro_UMA_wellTyped dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-! ## §2 The input basis state IS the MAJ half applied to the relocated encoding -/

theorem encReloc_off (n accBase addBase x y q : Nat) (hv : accBase + n ≤ addBase)
    (hq : q < accBase ∨ (accBase + n ≤ q ∧ q < addBase) ∨ addBase + n < q) :
    encReloc n accBase addBase x y q = false := by
  unfold encReloc
  rw [writeBits_stride_off addBase 1 y n _ q (fun i hi h => by omega),
    writeBits_stride_off accBase 1 x n _ q (fun i hi h => by omega)]

theorem not_mWin (n accBase addBase q : Nat) (hv : accBase + n ≤ addBase)
    (hq : ¬ mWin n accBase addBase q) :
    q < accBase ∨ (accBase + n ≤ q ∧ q < addBase) ∨ addBase + n < q := by
  have h1 : ¬ (accBase ≤ q ∧ q < accBase + n) :=
    fun h => hq (Or.inl ⟨q - accBase, by omega, by omega⟩)
  have h2 : ¬ (addBase ≤ q ∧ q < addBase + n) :=
    fun h => hq (Or.inr (Or.inl ⟨q - addBase, by omega, by omega⟩))
  have h3 : q ≠ addBase + n := fun h => hq (Or.inr (Or.inr h))
  omega

/-! ## §3 The row on the lowered fold, then bound to the parsed call -/

end FormalRV.Audit.CainXu2026.RelocUmaRow
