import FormalRV.Audit.Gidney2025.Semantic.Composition.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.EkeraHastad.NonzeroSuccess

/-!
# Parsed `outcomes` event of the framed `gidney2025` row

This module reads the parsed `outcomes` event of the framed `gidney2025` row as a bound on the output
density's selected diagonal (`t_source_outcome_iff`). It transcribes `OutcomesChain`'s reading, whose
module this tree cannot import here, for `trow`; the event predicate `tPred` is the artifact's own, by
`rfl`. `t_source_event_iff` shows that the parsed event is the analytic good-pair test on the two record
words as recorded, with the first word nonzero, and `t_source_event_width` that the probability reader
covers exactly the two output words and their intervening records.

## The record words

The event reads the two record words as recorded (finding S14 of
docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md): `c[cb, cb + mx)` and
`c[cb + mx + (mx-1)*(gradBits-1), … + my)` (`tBand1`, `tBand2`), with record `base + j` at bit `j`
(`bitWord`). They are the two measured frequencies (`TopQftKernel.qφ_kernel`); no bit reversal is applied
to them. The reversal `wordRev` belongs to the data wires, where the `ensures` of `gQftMeasure` has it
(`HoareQftMeasureValues`).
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

/-- the whole parsed event predicate: the good-pair test on the two record words `tBand1` (the
word the `≠ 0` conjunct names) and `tBand2`, as recorded. -/
def tPred : SProp' :=
  SProp'.and
    (SProp'.cmp CmpOp.le
      (SExpr.app "bmodAbs"
        [ (SExpr.mul (SExpr.var "ehLogD") tBand1).add
            (SExpr.mul (SExpr.pow (SExpr.lit 2) ((SExpr.var "mx").sub (SExpr.var "my"))) tBand2)
        , SExpr.pow (SExpr.lit 2)
            ((SExpr.var "my").add ((SExpr.var "mx").sub (SExpr.var "my"))) ])
      (SExpr.pow (SExpr.lit 2) (((SExpr.var "mx").sub (SExpr.var "my")).sub (SExpr.lit 2))))
    (SProp'.cmp CmpOp.ne tBand1 (SExpr.lit 0))


theorem t_outcomes :
    trow.outcomes = Outcomes.prPred tPred CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) := rfl

theorem t_cBands :
    tPred.cBands =
      [((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")),
       (tBase2, tBase2.add (SExpr.var "my")),
       ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx"))] := by
  simp [tPred, tBand1, tBand2, SProp'.cBands, SExpr.cBands]

theorem t_second_base_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs F c tBase2 =
      ((v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) : Nat) : ℂ) := by
  apply evalF_add_nat
  · exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (valN_var _ _ _ _ _ (hv "mx"))
  · exact evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx")) (evalF_lit_any _ _ _ _) hx)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "gradBits"))
        (evalF_lit_any _ _ _ _) hg)

/-- Both words are read from their authored record bands, including the adder-record gap: record
`base + j` is bit `j` of the word. -/
theorem t_source_words_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs F c tBand1 =
      (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx") : ℂ) ∧
    SExpr.evalF gDefs F c tBand2 =
      (bitWord (fun j ↦ c.regs
        (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my") : ℂ) := by
  have base2 := t_second_base_value F c v hv hx hg
  exact ⟨evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ (hv "mx"))),
    evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _ base2
      (evalF_add_nat _ _ _ _ _ _ _ base2 (valN_var _ _ _ _ _ (hv "my")))⟩

/-- The actual parsed event is the analytic good-pair test on the two record words as recorded,
with the first word nonzero. -/
theorem t_source_event_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits") :
    SProp'.holds gDefs (F + 3) c tPred ↔
      EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
        (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx"))
        (bitWord (fun j ↦ c.regs
          (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my")) ∧
      bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx") ≠ 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have hmxy : v "my" ≤ v "mx" := by omega
  have words := t_source_words_value (F + 2) c v hv hx hg
  have words' := t_source_words_value (F + 3) c v hv hx hg
  exact holds_nonzeroGoodPairTest_iff gDefs (F + 2) c "u" "nMod" (by decide)
    (.sub (.var "mx") (.var "my")) (.var "my") (.var "ehLogD") tBand1 tBand2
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
  have h1 := valN_toN (evalF_add_nat gDefs F c _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ (hv "mx")))
  have h2 := valN_toN (evalF_add_nat gDefs F c _ _ _ _
    (t_second_base_value F c v hv hx hg) (valN_var _ _ _ _ _ (hv "my")))
  unfold eventWidth
  rw [t_cBands]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h1, h2]
  have hle : v "cb" + v "mx" ≤
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by omega
  simp only [Nat.zero_max, max_eq_right hle, max_eq_left hle]

/-- The source outcome is a bound on the actual output density's selected physical diagonal: the
mass of the basis indices whose two record words, as recorded, pass the good-pair test with the
first word nonzero. No arithmetic implementation, reference distribution or success premise is
assumed. -/
theorem t_source_outcome_iff (F dim : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits")
    (hfit : c.recBase + v "cb" + v "mx" +
      (v "mx" - 1) * (v "gradBits" - 1) + v "my" ≤ dim) (ρ : DensityMat dim) :
    specOutcomes trow gDefs (F + 3) c dim ρ ↔
      (1 / 8 : ℝ) ≤ ∑ i : Fin (2 ^ dim),
        if EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
          (bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx"))
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + (v "cb" + v "mx" +
              (v "mx" - 1) * (v "gradBits" - 1) + j))) (v "my")) ∧
          bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx") ≠ 0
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
  have he := t_source_event_iff F cc v hv hm hg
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
