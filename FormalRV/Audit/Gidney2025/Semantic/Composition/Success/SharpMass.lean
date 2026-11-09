import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopRecover

/-!
# The success mass read through its complement

`progMassOn_recEv_ge` subtracts the masked-state distance `√(2δ/W)` and the readout gap in the root of
the *success* mass, so a run that should succeed with probability near one loses about `2√(2δ/W)` of
it. The states are normalised, and the root of the *failure* mass is Lipschitz as well: at the ideal
word the failure mass is `f = 1 − wordMassOn good (eI)`, and at the program's word it is at most
`(√f + √(2δ/W))²` (`progMassOn_ge_compl`). With `f` the mask's share and the Ekerå–Håstad tail, the loss
is `D² + 2D√f`, first order in `D²` when `f` is small.

## The argument

`wordMassOn_add_compl`: an event's mass and its complement's add up to one at any word that holds
distinct values on distinct mask values, since the readout's branches carry exactly the state's weight
(`TopFamComplete.fam_complete`) and the masked state has norm one. Both `eI` and the program's `eA` are
such words (`eI_inj`, `eA_inj`).

`progMassOn_recEv_sharp` is the statement for the recoverable event: under the parsed `requires` and the
paper's Assumption 2 for that event, `b ≤` the program's mass when `SharpMargin` holds. Nothing here is
specific to a parameter point. It is a theorem about the same program and the same event as
`progMassOn_recEv_ge`, with a better bound; no stored row changes.

The parsed row of `gidney2025` judges a run by the good-pair event, of mass about `1/6`, where the
complement gives nothing: there the proved `13/100` stands.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ResourceProof (gDefs)
open PrimesFramed (pre)
open FormalRV.Shor.Program.Gidney2025Residue (cycInterval_injOn)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

section words
variable (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top") (N : TopNum u)
include N

/-- A word `(s + o y) mod T`, with the mask fitting `T` and `T` the accumulator, has distinct labels on
distinct members. -/
theorem offset_labels_inj (T : Nat) (o : Nat → Nat) (hT : 0 < T) (hWT : 2 ^ u "maskBits" ≤ T)
    (hTf : T ≤ 2 ^ (u "f" + 1)) :
    Set.InjOn (fun x : Nat × Nat => lidx u x.1 ((fun x : Nat × Nat => (x.2 + o x.1) % T) x))
      (PrimesFramed.SxQ u : Set (Nat × Nat)) := by
  intro x hx x' hx' h
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
  obtain ⟨hx1', hx2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx')
  have hlt : ∀ z : Nat, z % T < 2 ^ (u "f" + 1) := fun z => (Nat.mod_lt z hT).trans_le hTf
  obtain ⟨h1, h2⟩ := lidx_inj u N (Finset.mem_range.mp hx1) (Finset.mem_range.mp hx1') (hlt _)
    (hlt _) h
  have h3 : x.2 = x'.2 := by
    refine cycInterval_injOn T (2 ^ u "maskBits") (o x.1) hWT (Finset.mem_coe.mpr hx2)
      (Finset.mem_coe.mpr hx2') ?_
    show (x.2 + o x.1) % T = (x'.2 + o x.1) % T
    rw [h2, h1]
  exact Prod.ext h1 h3

/-- A masked state with distinct labels has norm one. -/
theorem wordKet_norm (e : Nat × Nat → Nat)
    (hinj : Set.InjOn (fun x : Nat × Nat => lidx u x.1 (e x)) (PrimesFramed.SxQ u : Set (Nat × Nat))) :
    ∑ i, Complex.normSq (wordKet u e i 0) = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [wordKet_apply u e hinj i, apply_ite Complex.normSq,
    map_zero]]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, wordSupp,
    Finset.card_image_of_injOn hinj, normSq_c0]
  show ((((Finset.range (2 ^ u "m")) ×ˢ (Finset.range (2 ^ u "maskBits"))).card : ℕ) : ℝ) * _ = 1
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  push_cast
  field_simp

include hu hrb

/-- **An event's mass and its complement's add up to one** at a word with distinct labels. -/
theorem wordMassOn_add_compl (good : Nat → Prop) (e : Nat × Nat → Nat)
    (hinj : Set.InjOn (fun x : Nat × Nat => lidx u x.1 (e x)) (PrimesFramed.SxQ u : Set (Nat × Nat))) :
    wordMassOn good u e + wordMassOn (fun M ↦ ¬ good M) u e = 1 := by
  have hcomp := fam_complete c u hu hrb N (PrimesFramed.SxQ u) (fun _ ↦ c0 u)
    (fun x ↦ L2 u x.1 (e x)) (fun x _ ↦ L2_clean u N _ _)
  rw [wordMassOn_eq_sum, wordMassOn_eq_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun M _ ↦ ?_).trans (hcomp.trans (wordKet_norm u N e hinj))
  by_cases hg : good M <;> simp [hg, wordVec]

end words

/-- The squared distance of two masked states does not depend on their order. -/
theorem wordDist_comm (u : String → Nat) (e e' : Nat × Nat → Nat) :
    wordDist u e e' = wordDist u e' e := by
  unfold wordDist
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.normSq_neg, neg_sub]

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hrb hTab hr

/-- **The program's mass of an event, through the complement.** With the ideal word failing
the event with mass `f`, the program's word fails it with mass at most `(√f + √(2δ/W))²`. -/
theorem progMassOn_ge_compl (good : Nat → Prop) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    1 - (Real.sqrt (1 - wordMassOn good u (eI u)) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤
      progMassOn good T u := by
  have N := top_num FL c u hu hr
  obtain ⟨hT, hWT, hTf⟩ := mask_fits_of_top FL c u hu hr (by omega)
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" :=
    HoareMaskAdmission.trunc_eq_of_top F c u hu (hF ▸ trow_requires ▸ hr)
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
  have hd := Real.sqrt_le_sqrt (wordDist_eA_eI_le_of_top FL c T u hu hTab hr hFL)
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

end top

/-- The margin of a bound `b` through the complement: with `L = (1 − S)(1 − ehTail)` the masked
ideal mass's floor, the readout gap fits under `√L`, and the failure `(√(1 − (√L − η)²) + √(2δ/W))²`
leaves `b`. -/
def SharpMargin (A r₀ : Nat) (u : String → Nat) (b : ℝ) : Prop :=
  readoutEta u ≤ Real.sqrt ((1 - maskShare u) * (1 - ehTail (u "my") (u "mx" - u "my") A r₀)) ∧
    (Real.sqrt (1 - (Real.sqrt ((1 - maskShare u) *
        (1 - ehTail (u "my") (u "mx" - u "my") A r₀)) - readoutEta u) ^ 2) +
      Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤ 1 - b

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hrb hTab hr

/-- **The recoverable event, through the complement.** Under the parsed `requires`, the paper's
Assumption 2 for the recoverable event and `SharpMargin`, the program's mass of the recoverable
event is at least `b`. -/
theorem progMassOn_recEv_sharp (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : ℝ) (hb : SharpMargin A r₀ u b) :
    b ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  obtain ⟨hm, -, hdb⟩ := analytic_top FL c u hu hr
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
  have hgap := readoutGapOn_of_top FL c u hu hr (by omega) (wordEv (recEv A r₀ u) u)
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
  have hcompl := progMassOn_ge_compl FL c T u hu hrb hTab hr (wordEv (recEv A r₀ u) u) hFL
  have hd := Real.sqrt_nonneg (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")
  have hf0 := Real.sqrt_nonneg (1 - wordMassOn (wordEv (recEv A r₀ u) u) u (eI u))
  have hsq : (Real.sqrt (1 - wordMassOn (wordEv (recEv A r₀ u) u) u (eI u)) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤
      (Real.sqrt (1 - (Real.sqrt L - η) ^ 2) +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

end top

#verify_clean offset_labels_inj
#verify_clean wordKet_norm
#verify_clean wordMassOn_add_compl
#verify_clean progMassOn_ge_compl
#verify_clean progMassOn_recEv_sharp

end FormalRV.Audit.Gidney2025.TopFramed
