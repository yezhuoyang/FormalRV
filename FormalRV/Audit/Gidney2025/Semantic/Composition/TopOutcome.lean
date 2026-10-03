import FormalRV.Audit.Gidney2025.Semantic.Composition.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.ReadoutEvent
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.EkeraHastad.NonzeroSuccess

/-!
The parsed `outcomes` event of the framed `gidney2025` row, read as a bound on the output
density's selected diagonal. A transcription of `OutcomesChain`'s reading (whose module this
private tree cannot import) for `trow`; the event predicate is the artifact's own, `rfl`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.TopFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open scoped BigOperators Classical
open FormalRV.Framework FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)

theorem evalF_one_eighth' (de : DefEnv) (fuel : Nat) (c : Ctx) :
    (SExpr.evalF de fuel c ((SExpr.lit 1).div (SExpr.lit 8))).re = 1 / 8 := by
  simp only [SExpr.evalF]
  norm_num

/-- the first record band — `c[cb, cb + mx)` -/
def tBand1 : SExpr :=
  SExpr.bandRead Space.c (SExpr.var "cb")
    ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1)

/-- the second band's base — `cb + mx + (mx-1)*(gradBits-1)` -/
def tBase2 : SExpr :=
  ((SExpr.var "cb").add (SExpr.var "mx")).add
    (((SExpr.var "mx").sub (SExpr.lit 1)).mul ((SExpr.var "gradBits").sub (SExpr.lit 1)))

/-- The physical upper endpoint of the source's second outcome band. -/
def tPhysicalEnd2 : SExpr :=
  ((((SExpr.var "top").add (SExpr.var "cb")).add (SExpr.var "mx")).add
    (((SExpr.var "mx").sub (SExpr.lit 1)).mul
      ((SExpr.var "gradBits").sub (SExpr.lit 1)))).add (SExpr.var "my")

/-- the second record band — `c[base2, base2 + my)` -/
def tBand2 : SExpr :=
  SExpr.bandRead Space.c tBase2 (tBase2.add (SExpr.var "my")) (SExpr.lit 1)

/-- `wordRev(mx, c[cb, cb+mx))` — the FIRST WORD, the one the `≠ 0` conjunct names. -/
def tWord1 : SExpr := SExpr.app "wordRev" [SExpr.var "mx", tBand1]

/-- `wordRev(my, c[base2, base2+my))` -/
def tWord2 : SExpr := SExpr.app "wordRev" [SExpr.var "my", tBand2]

/-- the whole parsed event predicate. -/
def tPred : SProp' :=
  SProp'.and
    (SProp'.cmp CmpOp.le
      (SExpr.app "bmodAbs"
        [ (SExpr.mul (SExpr.var "ehLogD") tWord1).add
            (SExpr.mul (SExpr.pow (SExpr.lit 2) ((SExpr.var "mx").sub (SExpr.var "my"))) tWord2)
        , SExpr.pow (SExpr.lit 2)
            ((SExpr.var "my").add ((SExpr.var "mx").sub (SExpr.var "my"))) ])
      (SExpr.pow (SExpr.lit 2) (((SExpr.var "mx").sub (SExpr.var "my")).sub (SExpr.lit 2))))
    (SProp'.cmp CmpOp.ne tWord1 (SExpr.lit 0))


theorem t_outcomes :
    trow.outcomes = Outcomes.prPred tPred CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) := rfl

theorem t_cBands :
    tPred.cBands =
      [((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")),
       (tBase2, tBase2.add (SExpr.var "my")),
       ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx"))] := by
  simp [tPred, tWord1, tWord2, tBand1, tBand2, SProp'.cBands, SExpr.cBands]

/-- The measured-readout decoder is the existing finite-width bit reversal. -/
theorem t_readout_reverse_eq (Q : HoareQftMeasureState.Inst) :
    HoareQftMeasureValues.revN Q = bitReverseVal Q.w Q.r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [HoareQftMeasureValues.revN_eq, HoareQftMeasureState.testBit_sum_ite]
  by_cases hj : j < Q.w
  · simp only [decide_eq_true hj, Bool.true_and, bitReverseVal_testBit _ _ _ hj]
  · rw [Nat.testBit_lt_two_pow ((bitReverseVal_lt Q.w Q.r).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega : Q.w ≤ j)))]
    simp [hj]

theorem t_wordRev_value (F : Nat) (c : Ctx) (N R : SExpr) (w r : Nat)
    (hw : 1 ≤ w) (hN : SExpr.evalF gDefs (F + 1) c N = (w : ℂ))
    (hR : SExpr.evalF gDefs (F + 1) c R = (r : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (.app "wordRev" [N, R]) =
      (bitReverseVal w r : ℂ) := by
  obtain ⟨d, hd, hp, hb⟩ := HoareQftMeasureValues.wordRev_lookup
  rw [evalF_app_any gDefs (F + 1) c "wordRev" "wordRev" _ d hd, hp, hb]
  let Q : HoareQftMeasureState.Inst := ⟨0, 0, w, 0, 0, 0, r⟩
  rw [← t_readout_reverse_eq Q]
  apply HoareQftMeasureValues.rev_body_value Q F
  · simp [Ctx.lookupVar, hN, Q]
  · simp [Ctx.lookupVar, hR, Q]
  · exact hw

theorem t_second_base_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs F c tBase2 =
      ((v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) : Nat) : ℂ) := by
  apply valN_add
  · exact valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (valN_var _ _ _ _ _ (hv "mx"))
  · exact valN_mul _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx")) (valN_lit _ _ _ _) hx)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "gradBits"))
        (valN_lit _ _ _ _) hg)

/-- Both words are decoded from their authored record bands, including the adder-record gap. -/
theorem t_source_words_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hy : 1 ≤ v "my") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs (F + 2) c tWord1 =
      (bitReverseVal (v "mx") (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx")) : ℂ) ∧
    SExpr.evalF gDefs (F + 2) c tWord2 =
      (bitReverseVal (v "my") (bitWord (fun j ↦ c.regs
        (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my")) : ℂ) := by
  have base2 := t_second_base_value (F + 1) c v hv hx hg
  constructor
  · apply t_wordRev_value F c _ _ _ _ hx (valN_var _ _ _ _ _ (hv "mx"))
    exact evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _
      (valN_var _ _ _ _ _ (hv "cb"))
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
        (valN_var _ _ _ _ _ (hv "mx")))
  · apply t_wordRev_value F c _ _ _ _ hy (valN_var _ _ _ _ _ (hv "my"))
    exact evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _ base2
      (valN_add _ _ _ _ _ _ _ base2 (valN_var _ _ _ _ _ (hv "my")))

/-- The actual parsed event is the analytic good-pair test on the two reversed readings. -/
theorem t_source_event_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hy : 1 ≤ v "my") (hg : 1 ≤ v "gradBits") :
    SProp'.holds gDefs (F + 3) c tPred ↔
      EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
        (bitReverseVal (v "mx") (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx")))
        (bitReverseVal (v "my") (bitWord (fun j ↦ c.regs
          (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my"))) ∧
      bitReverseVal (v "mx") (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx")) ≠ 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have hmxy : v "my" ≤ v "mx" := by omega
  have words := t_source_words_value F c v hv hx hy hg
  have words' := t_source_words_value (F + 1) c v hv hx hy hg
  exact holds_nonzeroGoodPairTest_iff gDefs (F + 2) c "u" "nMod" (by decide)
    (.sub (.var "mx") (.var "my")) (.var "my") (.var "ehLogD") tWord1 tWord2
    _ _ _ _ _ hm rfl
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx"))
      (valN_var _ _ _ _ _ (hv "my")) hmxy)
    (valN_var _ _ _ _ _ (hv "my")) (valN_var _ _ _ _ _ (hv "ehLogD")) words.1 words.2
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx"))
      (valN_var _ _ _ _ _ (hv "my")) hmxy) words'.1

/-- The probability reader covers exactly the two output words and their intervening records. -/
theorem t_source_event_width (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    eventWidth gDefs F c tPred =
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by
  have h1 := valN_toN (valN_add gDefs F c _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ (hv "mx")))
  have h2 := valN_toN (valN_add gDefs F c _ _ _ _
    (t_second_base_value F c v hv hx hg) (valN_var _ _ _ _ _ (hv "my")))
  unfold eventWidth
  rw [t_cBands]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h1, h2]
  have hle : v "cb" + v "mx" ≤
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by omega
  simp only [Nat.zero_max, max_eq_right hle, max_eq_left hle]

/-- The source outcome is a bound on the actual output density's selected physical diagonal.
No arithmetic implementation, reference distribution or success premise is assumed. -/
theorem t_source_outcome_iff (F dim : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hy : 1 ≤ v "my") (hg : 1 ≤ v "gradBits")
    (hfit : c.recBase + v "cb" + v "mx" +
      (v "mx" - 1) * (v "gradBits" - 1) + v "my" ≤ dim) (ρ : DensityMat dim) :
    specOutcomes trow gDefs (F + 3) c dim ρ ↔
      (1 / 8 : ℝ) ≤ ∑ i : Fin (2 ^ dim),
        if EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
          (bitReverseVal (v "mx") (bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx")))
          (bitReverseVal (v "my") (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + (v "cb" + v "mx" +
              (v "mx" - 1) * (v "gradBits" - 1) + j))) (v "my"))) ∧
          bitReverseVal (v "mx") (bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx")) ≠ 0
        then (ρ i i).re else 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have width := t_source_event_width (F + 3) c v hv hx hg
  have fit : c.recBase + eventWidth gDefs (F + 3) c tPred ≤ dim := by
    rw [width]
    omega
  unfold specOutcomes
  rw [t_outcomes]
  change _ ≤ (eventProb _ _ _ _ _ _).re ↔ _
  have hb := evalF_one_eighth'
    gDefs (F + 3) c
  rw [hb, eventProb_re_eq_selected_sum gDefs (F + 3) c dim ρ tPred fit]
  simp only [Finset.sum_filter]
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let bits := fun j ↦ nat_to_funbool dim i.val (c.recBase + j)
  let cc : Ctx := { c with regs := Nat.testBit (bitWord bits
    (eventWidth gDefs (F + 3) c tPred)) }
  have he := t_source_event_iff F cc v hv hm hy hg
  have hfirst := bitWord_subwindow bits (eventWidth gDefs (F + 3) c tPred)
    (v "cb") (v "mx") (by rw [width]; omega)
  have hsecond := bitWord_subwindow bits (eventWidth gDefs (F + 3) c tPred)
    (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1)) (v "my")
    (by rw [width])
  dsimp only [cc] at he
  rw [hfirst, hsecond] at he
  rw [he]
  dsimp only [bits]
  split_ifs <;> rfl

#verify_clean t_source_event_iff
#verify_clean t_source_outcome_iff

end FormalRV.Audit.Gidney2025.TopFramed
