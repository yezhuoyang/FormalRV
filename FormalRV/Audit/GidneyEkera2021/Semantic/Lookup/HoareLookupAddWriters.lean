import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.Examples.Lookup.LookupGeneric
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.QParamSpec.Basis.BasisAct

/-!
The coherent lookup-add family is extracted from the audited `.prog` quantum assertions.
These adapters reuse `Ket.toVec`, `basisOf`, and the existing finite-sum lemmas;
there is no additional assertion evaluator or quantum state semantics.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

private def accumulatorBound : SExpr :=
  .pow (.lit 2) (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen"))

private def amplitudeIndex : SExpr :=
  .add (.var "a") (.mul (.pow (.lit 2) (.var "w")) (.var "x"))

def familyKet (writer : Writer) : Ket :=
  .sum "a" (.pow (.lit 2) (.var "w"))
    (.sum "x" accumulatorBound (.smul (.amp "α" amplitudeIndex) (.w writer)))

/-- This is the context installed by the two parsed bounded sums. -/
def familyContext (c : Ctx) (a x : Nat) : Ctx :=
  (c.withVar "a" (a : ℂ)).withVar "x" (x : ℂ)

/-- The source coefficient retains joint address/accumulator coherence. -/
theorem amplitude_value (de : DefEnv) (fuel w a x : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) :
    SExpr.evalF de fuel (familyContext c a x) (.amp "α" amplitudeIndex) =
      c.lookupAmp "α" (a + 2 ^ w * x) := by
  let cx := familyContext c a x
  have hw' : cx.lookupVar "w" = (w : ℂ) := by
    simpa [cx, familyContext, Ctx.withVar, Ctx.lookupVar] using hw
  have ha : cx.lookupVar "a" = (a : ℂ) := by simp [cx, familyContext, Ctx.withVar, Ctx.lookupVar]
  have hx : cx.lookupVar "x" = (x : ℂ) := by simp [cx, familyContext, Ctx.withVar, Ctx.lookupVar]
  have hv : SExpr.evalF de fuel cx amplitudeIndex =
      ((a + 2 ^ w * x : Nat) : ℂ) := by
    unfold amplitudeIndex
    exact valN_add _ _ _ _ _ a _ (valN_var _ _ _ _ _ ha)
      (valN_mul _ _ _ _ _ (2 ^ w) x
        (valN_pow _ _ _ _ _ 2 w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw'))
        (valN_var _ _ _ _ _ hx))
  have he : SExpr.evalF de fuel cx (.amp "α" amplitudeIndex) =
      cx.lookupAmp "α" (toN (SExpr.evalF de fuel cx amplitudeIndex)) := by
    simp only [SExpr.evalF]
  rw [he, valN_toN hv]
  rfl

/-- Evaluate the exact parsed two-sum envelope using the maintained vector
semantics. The writer itself remains the extracted source object. -/
theorem familyKet_toVec (de : DefEnv) (fuel dim w bound : Nat) (c : Ctx)
    (writer : Writer) (hwriter : isBasisWriter writer = true)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hb : ∀ a : Nat, SExpr.evalF de fuel
      (c.withVar "a" (a : ℂ)) accumulatorBound = (bound : ℂ)) :
    Ket.toVec de fuel c dim (familyKet writer) =
      ∑ a ∈ Finset.range (2 ^ w), ∑ x ∈ Finset.range bound,
        c.lookupAmp "α" (a + 2 ^ w * x) •
          f_to_vec dim (basisOf de fuel (familyContext c a x) writer (fun _ => false)) := by
  rw [familyKet, toVec_sum,
    valN_toN (valN_pow de fuel c _ _ 2 w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))]
  rw [finset_range_sum_eq_list]
  simp only [List.bind_eq_flatMap, List.pure_def, map_flatMap_singleton]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [toVec_sum, valN_toN (hb a), finset_range_sum_eq_list]
  simp only [List.bind_eq_flatMap, List.pure_def, map_flatMap_singleton]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hwriter]
  change SExpr.evalF de fuel (familyContext c a x) (.amp "α" amplitudeIndex) • _ = _
  rw [amplitude_value de fuel w a x c hw]
  rfl

/-- The parsed bound uses the existing source piece-count arithmetic. -/
theorem accumulatorBound_value (F bits gSep pieceLen : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = (bits : ℂ))
    (hg : c.lookupVar "gSep" = (gSep : ℂ))
    (hp : c.lookupVar "pieceLen" = (pieceLen : ℂ)) (hbg : 1 ≤ bits + gSep) :
    SExpr.evalF HoareLookupAddContract.definitions (F + 2) c accumulatorBound =
      ((2 ^ (((bits + gSep - 1) / gSep) * pieceLen) : Nat) : ℂ) := by
  have hcount : SExpr.evalF HoareLookupAddContract.definitions (F + 2) c
      (.app "pieceCount" [.var "bits", .var "gSep"]) =
        (((bits + gSep - 1) / gSep : Nat) : ℂ) :=
    HoareRunwayValue.piece_count_value F bits gSep c hb hg hbg
  unfold accumulatorBound
  exact valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
    (valN_mul _ _ _ _ _ _ pieceLen hcount (valN_var _ _ _ _ _ hp))

/-- At the top program's single-piece geometry, the actual parsed family has an
address index and one `bits`-bit accumulator. The general row is not narrowed. -/
theorem familyKet_toVec_single_piece (F dim w bits : Nat) (c : Ctx)
    (writer : Writer) (hwriter : isBasisWriter writer = true)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hb : c.lookupVar "bits" = (bits : ℂ)) (hg : c.lookupVar "gSep" = (bits : ℂ))
    (hp : c.lookupVar "pieceLen" = (bits : ℂ)) (hbits : 0 < bits) :
    Ket.toVec HoareLookupAddContract.definitions (F + 2) c dim (familyKet writer) =
      ∑ a ∈ Finset.range (2 ^ w), ∑ x ∈ Finset.range (2 ^ bits),
        c.lookupAmp "α" (a + 2 ^ w * x) •
          f_to_vec dim (basisOf HoareLookupAddContract.definitions (F + 2) (familyContext c a x)
            writer (fun _ => false)) := by
  apply familyKet_toVec HoareLookupAddContract.definitions (F + 2) dim w (2 ^ bits)
    c writer hwriter hw
  intro a
  have hn : (bits + bits - 1) / bits = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have h := accumulatorBound_value F bits bits bits
    (c.withVar "a" (a : ℂ))
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hb)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hg)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hp) (by omega)
  simpa only [hn, Nat.one_mul] using h

/-- The finite labels are precisely the two authored summation indices. -/
def familyIndices (w bits : Nat) : Finset (Nat × Nat) :=
  (Finset.range (2 ^ w)).product (Finset.range (2 ^ bits))

/-- The source coefficient is shared by the input and output density families. -/
noncomputable def familyAmplitude (c : Ctx) (w : Nat) (p : Nat × Nat) : ℂ :=
  c.lookupAmp "α" (p.1 + 2 ^ w * p.2)

/-- The labels are assignments from the actual parsed writer, not a second state model. -/
noncomputable def writerFamily (fuel : Nat) (c : Ctx) (writer : Writer)
    (p : Nat × Nat) : Nat → Bool :=
  basisOf HoareLookupAddContract.definitions fuel (familyContext c p.1 p.2)
    writer (fun _ ↦ false)

/-- Both source quantum columns denote the coherent density family consumed by
the existing channel theorem. The equality retains all off-diagonal terms. -/
theorem familyKet_density (F dim w bits : Nat) (c : Ctx)
    (writer : Writer) (hwriter : isBasisWriter writer = true)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hb : c.lookupVar "bits" = (bits : ℂ)) (hg : c.lookupVar "gSep" = (bits : ℂ))
    (hp : c.lookupVar "pieceLen" = (bits : ℂ)) (hbits : 0 < bits) :
    Ket.toVec HoareLookupAddContract.definitions (F + 2) c dim (familyKet writer) *
      (Ket.toVec HoareLookupAddContract.definitions (F + 2) c dim (familyKet writer))ᴴ =
      superOf dim (familyIndices w bits) (familyAmplitude c w)
        (writerFamily (F + 2) c writer) := by
  rw [superOf_eq_ket, familyKet_toVec_single_piece F dim w bits c writer hwriter
    hw hb hg hp hbits]
  simp only [familyIndices, Finset.product_eq_sprod, Finset.sum_product,
    familyAmplitude, writerFamily]

private abbrev rangeValue (e lo hi : SExpr) : Writer := .ketE e (.range .q lo hi)
private abbrev rangeZero (lo hi : SExpr) : Writer := .ketConst false (.range .q lo hi)

/-- Read a parsed contiguous value writer by the existing `writeBits` lemmas. -/
theorem rangeValue_at (de : DefEnv) (fuel : Nat) (c : Ctx)
    (value lo hi : SExpr) (v l h q : Nat) (f : BasisFn)
    (hv : SExpr.evalF de fuel c value = (v : ℂ))
    (hl : SExpr.evalF de fuel c lo = (l : ℂ))
    (hh : SExpr.evalF de fuel c hi = (h : ℂ)) :
    basisOf de fuel c (rangeValue value lo hi) f q =
      if l ≤ q ∧ q < h then v.testBit (q - l) else f q := by
  simp only [basisOf, wires_range_q de fuel c lo hi l h hl hh, valN_toN hv]
  by_cases hq : l ≤ q ∧ q < h
  · rw [if_pos hq]
    have hq' : l + 1 * (q - l) = q := by omega
    rw [← hq']
    simpa only [hq'] using writeBits_stride_at l 1 v (by decide) (h - l) f (q - l)
      (by omega)
  · rw [if_neg hq]
    exact writeBits_stride_off l 1 v (h - l) f q (by intro i hi; omega)

/-- Read a parsed clean contiguous writer by the existing constant-write lemmas. -/
theorem rangeZero_at (de : DefEnv) (fuel : Nat) (c : Ctx)
    (lo hi : SExpr) (l h q : Nat) (f : BasisFn)
    (hl : SExpr.evalF de fuel c lo = (l : ℂ))
    (hh : SExpr.evalF de fuel c hi = (h : ℂ)) :
    basisOf de fuel c (rangeZero lo hi) f q =
      if l ≤ q ∧ q < h then false else f q := by
  simp only [basisOf, wires_range_q de fuel c lo hi l h hl hh]
  by_cases hq : l ≤ q ∧ q < h
  · rw [if_pos hq]
    apply foldl_setAtC_mem
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨q - l, by omega, by omega⟩
  · rw [if_neg hq]
    apply foldl_setAtC_notMem
    intro x hx
    simp only [strideWires, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega

#verify_clean amplitude_value
#verify_clean familyKet_toVec
#verify_clean accumulatorBound_value
#verify_clean familyKet_toVec_single_piece
#verify_clean familyKet_density
#verify_clean rangeValue_at
#verify_clean rangeZero_at

end FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters
