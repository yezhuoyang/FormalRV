import FormalRV.Audit.AliceBob.Semantic.Success.SuccessMass
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.SharpMass

/-!
# Program mass of the single-shot recoverable event, from the `requires` of `alicebob`

This module bounds the program's mass of the Ekerå–Håstad single-shot recoverable event `recEv`
under the `requires` of `alicebob` (`abtrow.requires`), as Gidney2025's
`Composition/Success/TopRecover` and `Composition/Success/SharpMass` do under that row's
`requires`. The event `recEv`, the margins `RecMargin` and `SharpMargin` and the tail `ehTail` are
Gidney2025's definitions.

* `ab_progMassOn_recEv_ge`: under the paper's Assumption 2 for the recoverable event
  (`Assumption2On (recEv A r₀ u) u`), every `b` with the margin `RecMargin A r₀ u b` is a lower
  bound of the program's mass of the event. The loss is taken in the root of the success mass.
* `ab_progMassOn_ge_compl`: for any event, with the ideal word failing it with mass `f`, the
  program's word fails it with mass at most `(√f + √(2δ/W))²`. An event's mass and its complement's
  add up to one at both words (Gidney2025's `wordMassOn_add_compl`, from the layout alone).
* `ab_progMassOn_recEv_sharp`: the recoverable event through its complement, with the margin
  `SharpMargin A r₀ u b`.

Of the `requires` these read the layout, the mask clauses, the residue system (through T4 to T7 of
this folder) and the Ekerå–Håstad parameter facts of clauses 32 to 34.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open PrimesFramed (pre)
open HoareDlogTables (Tables)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

/-- **T9 for the recoverable event.** Under the `requires` of `alicebob`, the paper's
Assumption 2 for the recoverable event and a margin, the program's mass of the recoverable event is
at least `b`. The readout gap of T7 is proved from the `requires` (`ab_readoutGapOn`). -/
theorem ab_progMassOn_recEv_ge (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : ℝ) (hb : RecMargin A r₀ u b) :
    b ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  obtain ⟨hm, -, hdb⟩ := ab_analytic_top FL c u hu hr
  have hfloor := idealMassOn_recEv_ge u A r₀ h5 (by omega) hA hr0 hr' hdb
  exact ab_progMassOn_ge FL c T u hu hrb hTab hr (recEv A r₀ u)
    (1 - ehTail (u "my") (u "mx" - u "my") A r₀) (by linarith) hfloor hFL hA2 b hb

/-- **The program's mass of an event, through the complement.** With the ideal word failing
the event with mass `f`, the program's word fails it with mass at most `(√f + √(2δ/W))²`. -/
theorem ab_progMassOn_ge_compl (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (good : Nat → Prop)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    1 - (Real.sqrt (1 - wordMassOn good u (eI u)) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤
      progMassOn good T u := by
  have N := ab_top_num FL c u hu hr
  obtain ⟨hT, hWT, hTf⟩ := ab_mask_fits FL c u hu hr (by omega)
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" := ab_trunc_eq F c u hu (hF ▸ hr)
  have hTf' : u "trunc" ≤ 2 ^ (u "f" + 1) :=
    hTf.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hI : eI u = fun x => (x.2 + fExact u x.1 / 2 ^ u "shT") % u "trunc" := by
    funext x; rw [eI, tModN, htr]
  have hinjI : Set.InjOn (fun x : Nat × Nat => lidx u x.1 (eI u x))
      (PrimesFramed.SxQ u : Set (Nat × Nat)) := by
    rw [hI]
    exact offset_labels_inj u N (u "trunc") (fun y => fExact u y / 2 ^ u "shT") hT hWT hTf'
  have hinjA : Set.InjOn (fun x : Nat × Nat => lidx u x.1 (eA T u x))
      (PrimesFramed.SxQ u : Set (Nat × Nat)) :=
    offset_labels_inj u N (u "trunc") (pre T (uA u) (u "P")) hT hWT hTf'
  have hA := wordMassOn_add_compl c u hu hrb N good (eA T u) hinjA
  have hIc := wordMassOn_add_compl c u hu hrb N good (eI u) hinjI
  have hlip := sqrt_wordMassOn_sub_le c u hu hrb N (fun M ↦ ¬ good M) (eI u) (eA T u)
  rw [wordDist_comm] at hlip
  have hd := Real.sqrt_le_sqrt (ab_wordDist_eA_eI_le FL c T u hu hTab hr hFL)
  have hf : 1 - wordMassOn good u (eI u) = wordMassOn (fun M ↦ ¬ good M) u (eI u) := by linarith
  have h0 := wordMassOn_nonneg (fun M ↦ ¬ good M) u (eA T u)
  have hs0 := Real.sqrt_nonneg (wordMassOn (fun M ↦ ¬ good M) u (eA T u))
  have hroot : Real.sqrt (wordMassOn (fun M ↦ ¬ good M) u (eA T u)) ≤
      Real.sqrt (1 - wordMassOn good u (eI u)) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") := by
    rw [hf]; linarith
  have hsq := Real.sq_sqrt h0
  unfold progMassOn
  nlinarith [mul_self_le_mul_self hs0 hroot]

/-- **The recoverable event, through the complement.** Under the `requires` of `alicebob`, the
paper's Assumption 2 for the recoverable event and `SharpMargin`, the program's mass of the
recoverable event is at least `b`. -/
theorem ab_progMassOn_recEv_sharp (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : ℝ) (hb : SharpMargin A r₀ u b) :
    b ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  obtain ⟨hm, -, hdb⟩ := ab_analytic_top FL c u hu hr
  have hfloor := idealMassOn_recEv_ge u A r₀ h5 (by omega) hA hr0 hr' hdb
  obtain ⟨hη, hfail⟩ := hb
  set L := (1 - maskShare u) * (1 - ehTail (u "my") (u "mx" - u "my") A r₀) with hL
  set η := readoutEta u with hηdef
  have hmasked : Real.sqrt L ≤ Real.sqrt (maskedIdealMassOn (wordEv (recEv A r₀ u) u) u) := by
    unfold Assumption2On at hA2
    by_cases hS : 0 ≤ 1 - maskShare u
    · exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hfloor hS).trans hA2)
    · have hneg : L ≤ 0 := by
        rw [hL]
        have hS' := not_le.mp hS
        nlinarith
      rw [Real.sqrt_eq_zero_of_nonpos hneg]
      exact Real.sqrt_nonneg _
  have hgap := ab_readoutGapOn FL c u hu hr (by omega) (wordEv (recEv A r₀ u) u)
  unfold ReadoutGapOn at hgap
  have hroot : Real.sqrt L - η ≤ Real.sqrt (wordMassOn (wordEv (recEv A r₀ u) u) u (eI u)) := by
    linarith
  have hmass0 := wordMassOn_nonneg (wordEv (recEv A r₀ u) u) u (eI u)
  have hd0 : 0 ≤ Real.sqrt L - η := by linarith
  have hge : (Real.sqrt L - η) ^ 2 ≤ wordMassOn (wordEv (recEv A r₀ u) u) u (eI u) := by
    have h := pow_le_pow_left₀ hd0 hroot 2
    rwa [Real.sq_sqrt hmass0] at h
  have hmono : Real.sqrt (1 - wordMassOn (wordEv (recEv A r₀ u) u) u (eI u)) ≤
      Real.sqrt (1 - (Real.sqrt L - η) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hcompl := ab_progMassOn_ge_compl FL c T u hu hrb hTab hr (wordEv (recEv A r₀ u) u) hFL
  have hd := Real.sqrt_nonneg (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")
  have hf0 := Real.sqrt_nonneg (1 - wordMassOn (wordEv (recEv A r₀ u) u) u (eI u))
  have hsq : (Real.sqrt (1 - wordMassOn (wordEv (recEv A r₀ u) u) u (eI u)) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤
      (Real.sqrt (1 - (Real.sqrt L - η) ^ 2) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

#verify_clean ab_progMassOn_recEv_ge
#verify_clean ab_progMassOn_ge_compl
#verify_clean ab_progMassOn_recEv_sharp

end FormalRV.Audit.AliceBob.Semantic.Success
