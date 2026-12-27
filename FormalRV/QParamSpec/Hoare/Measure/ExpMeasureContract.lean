import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# Basis support contract of the measurement loop

This module proves that the measurement loop discharges its complete basis support contract:
`emLoop_word_contract` states it for the word band `wordBandCells`, with `wordBandCells_support` and
`wordBandCells_probability` as the read-off lemmas. The proof uses the band invariant and the coherent
loop rule; spectators are arbitrary.
-/
set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisMeasBasis FormalRV.QParamSpec.BasisRail

/-- A fixed word in a contiguous band, using the existing cell assertion. -/
def wordBandCells (base n word : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun k => (base + k, Nat.testBit word k))

theorem emLoop_word_contract (dim EW CB RB n e : Nat)
    (hE : EW + n ≤ dim) (hC : CB + n ≤ dim) (hR : RB + n ≤ dim)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b) :
    Triple (satCells dim (zeroBandCells CB n ++
      (wordBandCells EW n e ++ zeroBandCells RB n)))
      ((List.range n).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (satCells dim (zeroBandCells EW n ++
        (wordBandCells RB n e ++ wordBandCells CB n e))) := by
  have hclean (f : Nat → Bool)
      (hf : ∀ p ∈ zeroBandCells CB n ++ (wordBandCells EW n e ++ zeroBandCells RB n),
        f p.1 = p.2) (k : Nat) (hk : k < n) : f (CB + k) = false := by
    exact hf _ (List.mem_append_left _
      ((mem_zeroBandCells CB n _).mpr ⟨k, hk, rfl⟩))
  apply emLoop_support dim EW CB RB n
    (fun k hk => by omega) (fun k hk => by omega) (fun k hk => by omega)
    hEC hRC hER
  · intro p hp
    simp only [zeroBandCells, wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;>
      rw [List.mem_range] at hk <;> dsimp only <;> omega
  · intro p hp
    simp only [zeroBandCells, wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;>
      rw [List.mem_range] at hk <;> dsimp only <;> omega
  · exact hclean
  · intro f hf p hp
    have hsrc (k : Nat) (hk : k < n) : f (EW + k) = Nat.testBit e k := by
      apply hf (EW + k, Nat.testBit e k)
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    have hcopy (k : Nat) (hk : k < n) : f (RB + k) = false := by
      apply hf (RB + k, false)
      exact List.mem_append_right _ (List.mem_append_right _
        ((mem_zeroBandCells RB n _).mpr ⟨k, hk, rfl⟩))
    have hb := emFold_bands EW CB RB n e f hEC hRC hER hsrc hcopy
      (hclean f hf) n le_rfl
    simp only [zeroBandCells, wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · simpa only [ite_eq_left hk] using! (hb k hk).1
    · simpa only [ite_eq_left hk] using! (hb k hk).2.1
    · simpa only [ite_eq_left hk] using! (hb k hk).2.2

/-- Cell support implies the one-sided word projector used by classical assertions. -/
theorem wordBandCells_support (dim base n e : Nat) (ρ : DensityMat dim)
    (hρ : satCells dim (wordBandCells base n e) ρ) :
    bandProj dim (strideWires base 1 n) (Nat.testBit e) * ρ = ρ := by
  let b : Band := .range .q (.lit base) (.lit (base + n))
  have hw : Band.wires [] 0 (default : Ctx) b = strideWires base 1 n := by
    rw [wires_range_q [] 0 default _ _ base (base + n)
      (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _), Nat.add_sub_cancel_left]
  have hc : writerCells [] 0 (default : Ctx) (.ketE (.lit e) b) =
      wordBandCells base n e := by
    rw [cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ hw (valN_toN (evalF_lit_any [] 0 default e))]
    simp only [wordBandCells, Nat.one_mul]
  have hs := (satisfiesWriter_iff_satCells [] 0 (default : Ctx) dim
    (.ketE (.lit e) b) rfl ρ).mpr (hc.symm ▸ hρ)
  change (bandProj dim (Band.wires [] 0 default b)
    (Nat.testBit (toN (SExpr.evalF [] 0 default (.lit e))))) * ρ *
    (bandProj dim (Band.wires [] 0 default b)
      (Nat.testBit (toN (SExpr.evalF [] 0 default (.lit e))))).conjTranspose = ρ at hs
  rw [hw, valN_toN (evalF_lit_any [] 0 default e)] at hs
  have hi := bandProj_stride_mul_self dim base n e
  have hleft : bandProj dim (strideWires base 1 n) (Nat.testBit e) * ρ = ρ := by
    calc
      _ = bandProj dim (strideWires base 1 n) (Nat.testBit e) *
          (bandProj dim (strideWires base 1 n) (Nat.testBit e) * ρ *
            (bandProj dim (strideWires base 1 n) (Nat.testBit e)).conjTranspose) := by rw [hs]
      _ = ρ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, hs]
  exact hleft

/-- Support on the record word gives its Born probability on the same normalized state. -/
theorem wordBandCells_probability (dim base n e : Nat) (ρ : DensityMat dim)
    (hρ : satCells dim (wordBandCells base n e) ρ) (htrace : Matrix.trace ρ = 1) :
    bandReadsProb dim (strideWires base 1 n) e ρ = 1 :=
  (bandReadsProb_of_support dim _ e ρ
    (wordBandCells_support dim base n e ρ hρ)).trans htrace

#verify_clean emLoop_word_contract
#verify_clean wordBandCells_support
#verify_clean wordBandCells_probability
end FormalRV.QParamSpec.Hoare
