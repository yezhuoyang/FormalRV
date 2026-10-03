import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Lowering
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherent
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutInstrument
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailWindow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryCoherent
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport

/-! # THE FIRST LOOP ON A COHERENT FAMILY, WITH ITS VENT (repair A, 2026-09-15)

The lowered parsed `gLoop1` body (`HoareLoop1Lowering.command`: `W1` windows of copy ; power
product ; ANF table ; measured adder ; X-readout ; vent ; release ; uncopy) on ANY superposition
of labels of the row's shape.  Every leaf is a maintained channel theorem: the copy
(`HoareTailWindow.copy_family`), the power product (`HoarePowerProductCoh.whole_superposition`),
the ANF table (`HoareLookupCoherent.table_pair`), the measured adder
(`HoareAddNoCarryCoherent.addNoCarry_superposition`), the X-basis readout of the lookup register
(`HoareXReadoutInstrument.chain_family`), the vent (`vent_step`: a diagonal `Z` row under each
readout record) and the release (`HoarePPReleaseCoh.release_superposition`).

★ THE VENT CANCELS THE READOUT'S PHASE.  The X-readout of the lookup word `a` with outcome `m`
marks its branch with `(-1)^{popcount(m ∧ a)}` (`chain_family`'s `phase`).  On the live one-hot
tree `pp[S] = [S ⊆ addr]` the vent's `Z`s apply, for every set outcome bit `b`,
`(-1)^{#{S ⊆ addr : bit b of the cube entry T_S}}`, and bit `b` of the ANF word `a` is exactly
that count mod 2 (`TableLoop.tblAcc_eq_anfFold_bit`), so the two signs cancel (`phase_cancel`).
After the window the readout branches differ only in their record wires, so their sum is the
record MIXTURE (`sum_branch_mix`): a window is `state j ↦ (1/2)^stride · mix (its records)
(state (j+1))` with NO phase left on the exponent register (`window_eval`), and the whole body
chains through the accumulating mixture (`command_eval`).  Before the repair
(`tmp/HoareLoop1Coherent.lean.v1`, validated 2026-09-15) the same development ended in the
sign `sgn D m (tv j y)` on every branch — the compiled form of the source's "OPEN FINDING".

No `sorry`, no `axiom`, no `native_decide`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cif_pair_channel cifKappa cifSem
  rzPhase embedU_Rz_pair rzPhase_neg_pi_true)
open FormalRV.QParamSpec.Hoare (ComAvoids xConj_superOf)
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisMeasChain (Frames Frames_fixes)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_zero bandOverW_succ bandOverW_at bandOverW_off)
open FormalRV.Examples.Lookup.ListDriver (xConj)
open FormalRV.Examples.Lookup.SegCohGeneric (mix mix_smul mix_append mix_nil mix_add mix_cons
  mix_xConj cEval_mix XCov)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct ppCom ppAct_bands relAct_clears_pp
  FixesOn_ppAct FixesOn_relAct relFold_miss Frames_ppAct tblAcc_congr)
open FormalRV.Audit.Gidney2025.PPRelease (relUndoAll actFold relInnerAct Frames_relUndoAll
  ppReleaseCom lamCZ relBandWidth wsum relW)
open FormalRV.Audit.Gidney2025.TableLoop (tblAll tblAcc tblBit tbl_outer_fold tblBit_eq_testBit
  tblAcc_eq_anfFold_bit tblAllCom tblOuterCom tblInnerCom)
open FormalRV.Audit.Gidney2025.SubmaskPP (subProd_eq_ppProd)
open FormalRV.Audit.Gidney2025.AnfFold (anfFoldN)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppProd_eq)
open FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh (whole_superposition)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_superposition)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareAddNoCarryCoherent (XCov_of_avoids recs mem_recs addNoCarry_superposition)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open HoareXReadoutInstrument (branch phase chain_family branch_data branch_record branch_off)
open HoareLookupCoherent (table_pair)
open HoareLoop1LookupContract (recordStride LoopLayout)
open HoareLoop1CopyContract (width)
open HoareLoop1AdderContract (recordBase)
open HoareLoop1Lowering (copyCommand ppCommand tableCommand adderCommand mxBase mxCommand zRow
  ventCommand relBase releaseCommand iterationCommand command)
open HoareTailWindow (copy_family)

/-! ## §0 FAMILY CONGRUENCES (local copies of `HoareQftMeasureSteps`', whose module sits above
the tail row and so cannot be imported here) -/

theorem superOf_map {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (C : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c_eval C (outerOf dim (F x) (F y)) = outerOf dim (π (F x)) (π (F y))) :
    c_eval C (superOf dim S α F) = superOf dim S α (fun x ↦ π (F x)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, h x hx y hy]

theorem superOf_congr_amp {ι : Type} (dim : Nat) (S : Finset ι) (α β : ι → ℂ)
    (F : ι → Nat → Bool) (h : ∀ x ∈ S, α x = β x) : superOf dim S α F = superOf dim S β F := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

theorem superOf_congr_lab {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (h : ∀ x ∈ S, F x = G x) : superOf dim S α F = superOf dim S α G := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

/-- ★ a record-controlled DIAGONAL command on a family whose record is deterministic: the
labels stay, the branch amplitude picks up the body's phase when the record is set -/
theorem cif_phase_superOf {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F : ι → Nat → Bool) (n : Nat) (hn : n < dim) (T : BaseCom dim) (ω : (Nat → Bool) → ℂ)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = (ω f * star (ω g)) • outerOf dim f g) (c : Bool)
    (hF : ∀ x ∈ S, F x n = c) :
    c_eval (Com.meas n T Com.cskip) (superOf dim S α F) =
      superOf dim S (fun x ↦ α x * (if c then ω (F x) else 1)) F := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, cif_pair_channel dim n hn T id (fun f g ↦ ω f * star (ω g))
    (fun f g ↦ by simpa using hT f g) (F x) (F y)]
  simp only [cifKappa, cifSem, id_eq, hF x hx, hF y hy, ite_self, if_true, smul_smul]
  congr 1
  cases c
  · simp
  · simp only [↓reduceIte, star_mul']
    ring

/-- a fold of diagonal cells is diagonal with the product phase -/
theorem fold_phase_pair (dim : Nat) (cell : Nat → BaseCom dim) (ω : Nat → (Nat → Bool) → ℂ) :
    ∀ n, (∀ k, k < n → ∀ f g,
        c_eval (cell k) (outerOf dim f g) = (ω k f * star (ω k g)) • outerOf dim f g) →
      ∀ f g, c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip)
          (outerOf dim f g) =
        ((∏ k ∈ Finset.range n, ω k f) * star (∏ k ∈ Finset.range n, ω k g)) • outerOf dim f g
  | 0, _, f, g => by
    simp only [List.range_zero, List.foldl_nil, Finset.prod_range_zero, star_one, mul_one,
      one_smul]
    rfl
  | n + 1, h, f, g => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      fold_phase_pair dim cell ω n (fun k hk ↦ h k (by omega)) f g, c_eval_smul, h n (by omega),
      smul_smul, Finset.prod_range_succ, Finset.prod_range_succ]
    congr 1
    rw [star_mul']
    ring

/-- conjugation by a record flip is linear over finite sums -/
theorem xConj_finset_sum {κ : Type} (dim w : Nat) (s : Finset κ) (f : κ → DensityMat dim) :
    xConj dim w (∑ k ∈ s, f k) = ∑ k ∈ s, xConj dim w (f k) := by
  unfold xConj
  rw [Finset.mul_sum, Finset.sum_mul]

theorem bandOverW_congr (bg : Nat → Bool) (wire : Nat → Nat) :
    ∀ n (x y : Nat), (∀ k, k < n → x.testBit k = y.testBit k) →
      bandOverW bg wire n x = bandOverW bg wire n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    rw [bandOverW_succ, bandOverW_succ, bandOverW_congr bg wire n x y (fun k hk ↦ h k (by omega)),
      h n (by omega)]

/-- ★ THE BRANCHES OF A CLEAN RECORD BAND SUM TO ITS MIXTURE: when the family's labels agree
off the band and the band starts clean, summing the label over every word on the band is
`mix` over the band's wires -/
theorem sum_branch_mix {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (wire : Nat → Nat) :
    ∀ n, (∀ k, k < n → wire k < dim) → (∀ a b, a < n → b < n → wire a = wire b → a = b) →
      (∀ x ∈ S, ∀ k, k < n → F x (wire k) = false) →
      ∑ m ∈ Finset.range (2 ^ n), superOf dim S α (fun x ↦ bandOverW (F x) wire n m) =
        mix dim ((List.range n).map wire) (superOf dim S α F)
  | 0, _, _, _ => by
    simp only [pow_zero, Finset.sum_range_one, bandOverW_zero, List.range_zero, List.map_nil,
      mix_nil]
  | n + 1, hlt, hinj, hF => by
    have ih := sum_branch_mix dim S α F wire n (fun k hk ↦ hlt k (by omega))
      (fun a b ha hb h ↦ hinj a b (by omega) (by omega) h) (fun x hx k hk ↦ hF x hx k (by omega))
    have hsplit : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have h0 : ∀ x ∈ S, ∀ m, bandOverW (F x) wire n m (wire n) = false := by
      intro x hx m
      rw [bandOverW_off _ _ _ n (wire n)
        (fun i hi he ↦ by have := hinj n i (by omega) (by omega) he; omega)]
      exact hF x hx n (by omega)
    have hlow : ∀ m ∈ Finset.range (2 ^ n),
        superOf dim S α (fun x ↦ bandOverW (F x) wire (n + 1) m) =
          superOf dim S α (fun x ↦ bandOverW (F x) wire n m) := by
      intro m hm
      refine superOf_congr_lab dim S α _ _ (fun x hx ↦ ?_)
      rw [bandOverW_succ, Nat.testBit_lt_two_pow (Finset.mem_range.mp hm)]
      have h := update_self (bandOverW (F x) wire n m) (wire n)
      rw [h0 x hx m] at h
      exact h
    have hhigh : ∀ m ∈ Finset.range (2 ^ n),
        superOf dim S α (fun x ↦ bandOverW (F x) wire (n + 1) (2 ^ n + m)) =
          xConj dim (wire n) (superOf dim S α (fun x ↦ bandOverW (F x) wire n m)) := by
      intro m hm
      rw [xConj_superOf dim (wire n) (hlt n (by omega))]
      refine superOf_congr_lab dim S α _ _ (fun x hx ↦ ?_)
      rw [bandOverW_succ, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (Finset.mem_range.mp hm),
        bandOverW_congr (F x) wire n (2 ^ n + m) m (fun k hk ↦ Nat.testBit_two_pow_add_gt hk m),
        h0 x hx m]
    rw [hsplit, Finset.sum_range_add, Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh,
      ← xConj_finset_sum, ih, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      mix_append, mix_cons, mix_nil, mix_add, mix_xConj]

/-- the linear map `mix` -/
noncomputable def mixL (dim : Nat) (ws : List Nat) : DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun := mix dim ws
  map_add' := mix_add dim ws
  map_smul' := fun c ρ ↦ by simpa only [RingHom.id_apply] using mix_smul dim ws c ρ

theorem sum_smul_mix (dim : Nat) (s : Finset Nat) (W : List Nat) (c : ℂ)
    (X : Nat → DensityMat dim) :
    ∑ m ∈ s, c • mix dim W (X m) = c • mix dim W (∑ m ∈ s, X m) := by
  change ∑ m ∈ s, c • mixL dim W (X m) = c • mixL dim W (∑ m ∈ s, X m)
  simp only [map_sum, Finset.smul_sum]

/-! ## §1 GEOMETRY AND THE RECORD LAYOUT OF A WINDOW -/

/-- the release records per window -/
def lk (v : String → Nat) : Nat := 2 ^ v "w1" - v "w1" - 1

/-- the geometry facts every read uses -/
structure Geo (v : String → Nat) : Prop where
  w_pos : 0 < v "w1"
  D2 : 2 ≤ v "D"
  W1w : v "W1" * v "w1" < v "m" + v "w1"
  m_cov : v "m" ≤ v "W1" * v "w1"
  exp_dlog : v "expBase" + v "m" ≤ v "dlogBase"
  dlog_addr : v "dlogBase" + 3 * v "D" ≤ v "addrBase"
  addr_pp : v "addrBase" + v "w1" ≤ v "ppBase"
  pp_cb : v "ppBase" + 2 ^ v "w1" ≤ v "cb"
  cb_dim : v "cb" + v "W1" * recordStride v ≤ v "dim"
  w1_pow : v "w1" + 1 ≤ 2 ^ v "w1"
  stride : recordStride v = (v "D" - 1) + v "D" + lk v

theorem stride_eq (v : String → Nat) (hD : 2 ≤ v "D") :
    recordStride v = (v "D" - 1) + v "D" + lk v := by
  have : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  unfold recordStride lk
  omega

theorem geo_of (v : String → Nat) (h : LoopLayout v) : Geo v :=
  ⟨h.window_pos, h.adder_width, h.last_window, h.covers_exponent, h.exponent_before_data,
    h.data_before_address, h.address_before_product, h.product_before_records, h.records_fit,
    Nat.succ_le_of_lt Nat.lt_two_pow_self, stride_eq v h.adder_width⟩

theorem recordBase_eq (v : String → Nat) (j : Nat) :
    recordBase v j = v "cb" + j * recordStride v := rfl

theorem mxBase_eq (v : String → Nat) (j : Nat) :
    mxBase v j = v "cb" + j * recordStride v + (v "D" - 1) := rfl

theorem relBase_eq (v : String → Nat) (j : Nat) :
    relBase v j = v "cb" + j * recordStride v + (2 * v "D" - 1) := rfl

/-- the records of window `j`, in the order the proof produces them (adder, release, readout) -/
def winRecs (v : String → Nat) (j : Nat) : List Nat :=
  recs (recordBase v j) (v "D" - 1) ++ (recs (relBase v j) (lk v) ++ recs (mxBase v j) (v "D"))

/-- the records of the windows `< n` -/
def allRecs (v : String → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => allRecs v n ++ winRecs v n

theorem mem_winRecs (v : String → Nat) (G : Geo v) (j q : Nat) :
    q ∈ winRecs v j ↔
      v "cb" + j * recordStride v ≤ q ∧ q < v "cb" + (j + 1) * recordStride v := by
  have := G.stride; have := G.D2
  rw [Nat.add_mul, Nat.one_mul]
  simp only [winRecs, List.mem_append, mem_recs, recordBase_eq, relBase_eq, mxBase_eq]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  · rintro ⟨h1, h2⟩
    by_cases hA : q < v "cb" + j * recordStride v + (v "D" - 1)
    · exact Or.inl ⟨q - (v "cb" + j * recordStride v), by omega, by omega⟩
    by_cases hM : q < v "cb" + j * recordStride v + (2 * v "D" - 1)
    · exact Or.inr (Or.inr ⟨q - (v "cb" + j * recordStride v + (v "D" - 1)), by omega,
        by omega⟩)
    · exact Or.inr (Or.inl ⟨q - (v "cb" + j * recordStride v + (2 * v "D" - 1)), by omega,
        by omega⟩)

theorem mem_allRecs (v : String → Nat) (G : Geo v) (n q : Nat) :
    q ∈ allRecs v n ↔ v "cb" ≤ q ∧ q < v "cb" + n * recordStride v := by
  induction n with
  | zero => simp [allRecs]
  | succ n ih =>
    simp only [allRecs, List.mem_append, ih, mem_winRecs v G]
    have h1 : n.succ * recordStride v = n * recordStride v + recordStride v := Nat.succ_mul _ _
    have h2 : (n + 1) * recordStride v = n * recordStride v + recordStride v := Nat.succ_mul _ _
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h : q < v "cb" + n * recordStride v
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨by omega, h2⟩

/-! ## §2 THE LABEL FAMILY -/

/-- the exponent slice window `j` copies into the address register -/
def slice (v : String → Nat) (j y : Nat) : Nat := (y >>> (j * v "w1")) % 2 ^ width v j

/-- the lookup word of window `j`: the ANF fold of the table cube at `tOff + j·2^w1` -/
def tv (v : String → Nat) (tanf : Nat → Nat) (j y : Nat) : Nat :=
  anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") (slice v j y) (2 ^ v "w1")

/-- the dlog rail after `j` windows: the no-carry sum of the lookup words, mod `2^D` -/
def dl (v : String → Nat) (tanf : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, x0, _ => x0
  | j + 1, x0, y => (dl v tanf j x0 y + tv v tanf j y) % 2 ^ v "D"

/-- the label after `j` windows: the exponent word `y`; the dlog word `dl j` on rail 1 with
rails 0 and 2 clean; a clean address register, product workspace and record band (the
records live in the mixture, not in the label); `sp` elsewhere -/
def lab (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y j : Nat) (q : Nat) :
    Bool :=
  if v "expBase" ≤ q ∧ q < v "expBase" + v "m" then y.testBit (q - v "expBase")
  else if v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" then
    (if (q - v "dlogBase") % 3 = 1 then (dl v tanf j x0 y).testBit ((q - v "dlogBase") / 3)
     else false)
  else if v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1" then false
  else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1" then false
  else if v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v then false
  else sp q

section Reads

variable (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y j : Nat)

theorem lab_exp (i : Nat) (hi : i < v "m") :
    lab v tanf sp x0 y j (v "expBase" + i) = y.testBit i := by
  unfold lab
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem lab_rail0 (G : Geo v) (k : Nat) (hk : k < v "D") :
    lab v tanf sp x0 y j (v "dlogBase" + 3 * k) = false := by
  have := G.exp_dlog
  unfold lab
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
    if_neg (by omega)]

theorem lab_rail1 (G : Geo v) (k : Nat) (hk : k < v "D") :
    lab v tanf sp x0 y j (v "dlogBase" + 3 * k + 1) = (dl v tanf j x0 y).testBit k := by
  have := G.exp_dlog
  unfold lab
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    show v "dlogBase" + 3 * k + 1 - v "dlogBase" = 3 * k + 1 by omega,
    if_pos (by omega), show (3 * k + 1) / 3 = k by omega]

theorem lab_rail2 (G : Geo v) (k : Nat) (hk : k < v "D") :
    lab v tanf sp x0 y j (v "dlogBase" + 3 * k + 2) = false := by
  have := G.exp_dlog
  unfold lab
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    show v "dlogBase" + 3 * k + 2 - v "dlogBase" = 3 * k + 2 by omega, if_neg (by omega)]

theorem lab_addr (G : Geo v) (i : Nat) (hi : i < v "w1") :
    lab v tanf sp x0 y j (v "addrBase" + i) = false := by
  have := G.exp_dlog; have := G.dlog_addr
  unfold lab
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem lab_pp (G : Geo v) (s : Nat) (hs : s < 2 ^ v "w1") :
    lab v tanf sp x0 y j (v "ppBase" + s) = false := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp
  unfold lab
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem lab_rec (G : Geo v) (q : Nat)
    (hq : v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) :
    lab v tanf sp x0 y j q = false := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  unfold lab
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hq]

/-- a wire outside every named band -/
abbrev Outside (v : String → Nat) (q : Nat) : Prop :=
  ¬ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∧
  ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D") ∧
  ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∧
  ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∧
  ¬ (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v)

theorem lab_out (q : Nat) (h : Outside v q) : lab v tanf sp x0 y j q = sp q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold lab
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

/-- every wire is an exponent wire, a rail cell, an address wire, a product wire, a record
slot or outside -/
theorem classify (G : Geo v) (q : Nat) :
    (∃ i, i < v "m" ∧ q = v "expBase" + i) ∨
    (∃ k, k < v "D" ∧ q = v "dlogBase" + 3 * k) ∨
    (∃ k, k < v "D" ∧ q = v "dlogBase" + 3 * k + 1) ∨
    (∃ k, k < v "D" ∧ q = v "dlogBase" + 3 * k + 2) ∨
    (∃ i, i < v "w1" ∧ q = v "addrBase" + i) ∨
    (∃ s, s < 2 ^ v "w1" ∧ q = v "ppBase" + s) ∨
    (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) ∨
    Outside v q := by
  have := G.stride
  by_cases h1 : v "expBase" ≤ q ∧ q < v "expBase" + v "m"
  · exact Or.inl ⟨q - v "expBase", by omega, by omega⟩
  by_cases h2 : v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D"
  · have hk : (q - v "dlogBase") / 3 < v "D" := by omega
    rcases (show (q - v "dlogBase") % 3 = 0 ∨ (q - v "dlogBase") % 3 = 1 ∨
        (q - v "dlogBase") % 3 = 2 by omega) with h | h | h
    · exact Or.inr (Or.inl ⟨(q - v "dlogBase") / 3, hk, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(q - v "dlogBase") / 3, hk, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(q - v "dlogBase") / 3, hk, by omega⟩)))
  by_cases h3 : v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1"
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q - v "addrBase", by omega, by omega⟩))))
  by_cases h4 : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1"
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨q - v "ppBase", by omega, by omega⟩)))))
  by_cases h5 : v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩))))))

end Reads

/-! ## §3 ONE WINDOW AS A LABEL ACTION -/

section Window

variable (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y j m : Nat)

/-- after the copy -/
def g1 : Nat → Bool :=
  cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1 (width v j) (lab v tanf sp x0 y j)

/-- after the power product -/
noncomputable def g2 : Nat → Bool :=
  ppAct (v "w1") (v "addrBase") (v "ppBase") (g1 v tanf sp x0 y j)

/-- after the table -/
noncomputable def g3 : Nat → Bool :=
  tblAll tanf (v "tOff" + j * 2 ^ v "w1") (v "ppBase") (v "dlogBase") 3 (v "D") (2 ^ v "w1")
    (g2 v tanf sp x0 y j)

/-- after the adder -/
noncomputable def g4 : Nat → Bool := addAct (v "dlogBase") (v "D" - 2) (g3 v tanf sp x0 y j)

/-- after the X-readout with outcome word `m` (the vent leaves the label alone) -/
noncomputable def g5 : Nat → Bool :=
  branch (v "dlogBase") 3 (mxBase v j) (v "D") m (g4 v tanf sp x0 y j)

/-- after the release -/
noncomputable def g6 : Nat → Bool :=
  relAct (v "w1") (v "addrBase") (v "ppBase") (g5 v tanf sp x0 y j m)

/-- the window's label action, closed by the uncopy -/
noncomputable def winAct : Nat → Bool :=
  cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1 (width v j) (g6 v tanf sp x0 y j m)

theorem width_le : width v j ≤ v "w1" := Nat.min_le_left _ _

theorem slice_bound (G : Geo v) (hj : j < v "W1") : j * v "w1" + width v j ≤ v "m" := by
  have := G.W1w
  have hmul : (j + 1) * v "w1" ≤ v "W1" * v "w1" := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have := Nat.min_le_right (v "w1") (v "m" - j * v "w1")
  have := Nat.min_le_left (v "w1") (v "m" - j * v "w1")
  unfold width
  omega

/-! ### the copy -/

theorem g1_addr (G : Geo v) (hj : j < v "W1") (i : Nat) (hi : i < width v j) :
    g1 v tanf sp x0 y j (v "addrBase" + i) = y.testBit (j * v "w1" + i) := by
  have hw := width_le v j
  have hsl := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr
  have h := cascActS_at (v "expBase" + j * v "w1") 1 (v "addrBase") 1
    (lab v tanf sp x0 y j) (width v j) i hi (fun a b _ _ ↦ by omega)
    (fun a b _ _ hab ↦ by omega)
  simp only [Nat.one_mul] at h
  unfold g1
  rw [h, lab_addr v tanf sp x0 y j G i (by omega),
    show v "expBase" + j * v "w1" + i = v "expBase" + (j * v "w1" + i) by omega,
    lab_exp v tanf sp x0 y j _ (by omega), Bool.false_xor]

theorem g1_off (q : Nat) (hq : ∀ i, i < width v j → q ≠ v "addrBase" + i) :
    g1 v tanf sp x0 y j q = lab v tanf sp x0 y j q := by
  unfold g1
  exact cascActS_off _ _ _ _ _ _ q (fun i hi ↦ by have := hq i hi; omega)

theorem slice_testBit (i : Nat) :
    (slice v j y).testBit i = (decide (i < width v j) && y.testBit (j * v "w1" + i)) := by
  unfold slice
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem g1_slice (G : Geo v) (hj : j < v "W1") (i : Nat) (hi : i < v "w1") :
    g1 v tanf sp x0 y j (v "addrBase" + i) = (slice v j y).testBit i := by
  rw [slice_testBit]
  by_cases hiw : i < width v j
  · rw [g1_addr v tanf sp x0 y j G hj i hiw, decide_eq_true hiw, Bool.true_and]
  · rw [g1_off v tanf sp x0 y j (v "addrBase" + i) (fun i' hi' ↦ by omega),
      lab_addr v tanf sp x0 y j G i hi, decide_eq_false hiw, Bool.false_and]

theorem g1_pp (G : Geo v) (s : Nat) (hs : s < 2 ^ v "w1") :
    g1 v tanf sp x0 y j (v "ppBase" + s) = false := by
  have hw := width_le v j; have := G.addr_pp
  rw [g1_off v tanf sp x0 y j _ (fun i hi ↦ by omega), lab_pp v tanf sp x0 y j G s hs]

/-- a wire off the address register is read through the copy -/
theorem g1_far (q : Nat) (hq : q < v "addrBase" ∨ v "addrBase" + v "w1" ≤ q) :
    g1 v tanf sp x0 y j q = lab v tanf sp x0 y j q := by
  have hw := width_le v j
  exact g1_off v tanf sp x0 y j q (fun i hi ↦ by omega)

/-! ### the power product -/

theorem g2_bands (G : Geo v) (hj : j < v "W1") :
    (∀ s, s < 2 ^ v "w1" →
      g2 v tanf sp x0 y j (v "ppBase" + s) = ppUpto (slice v j y) s (v "w1")) ∧
    (∀ i, i < v "w1" → g2 v tanf sp x0 y j (v "addrBase" + i) = (slice v j y).testBit i) :=
  ppAct_bands (v "w1") (v "addrBase") (v "ppBase") (slice v j y) G.w_pos G.addr_pp _
    (g1_pp v tanf sp x0 y j G) (g1_slice v tanf sp x0 y j G hj)

theorem g2_low (q : Nat) (hq : q < v "ppBase") :
    g2 v tanf sp x0 y j q = g1 v tanf sp x0 y j q :=
  FixesOn_ppAct (v "w1") (v "addrBase") (v "ppBase") _ q hq

theorem g2_high (G : Geo v) (q : Nat) (hq : v "ppBase" + 2 ^ v "w1" ≤ q) :
    g2 v tanf sp x0 y j q = g1 v tanf sp x0 y j q :=
  Frames_fixes (Frames_ppAct (v "w1") (v "addrBase") (v "ppBase") G.w_pos G.addr_pp) _ q hq

/-- a wire off the address register and off the product workspace is read through the copy
and the power product -/
theorem g2_lab (G : Geo v) (q : Nat) (ha : q < v "addrBase" ∨ v "addrBase" + v "w1" ≤ q)
    (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ v "w1" ≤ q) :
    g2 v tanf sp x0 y j q = lab v tanf sp x0 y j q := by
  rcases hp with h | h
  · rw [g2_low v tanf sp x0 y j q h, g1_far v tanf sp x0 y j q ha]
  · rw [g2_high v tanf sp x0 y j G q h, g1_far v tanf sp x0 y j q ha]

/-! ### the table -/

theorem g3_off (G : Geo v) (q : Nat) (hq : ∀ k, k < v "D" → q ≠ v "dlogBase" + 3 * k) :
    g3 v tanf sp x0 y j q = g2 v tanf sp x0 y j q := by
  have := G.dlog_addr; have := G.addr_pp
  exact (tbl_outer_fold tanf (v "tOff" + j * 2 ^ v "w1") (v "ppBase") (v "dlogBase") 3 (v "D")
    (by omega) (by omega) _ (2 ^ v "w1")).1 q hq

/-- ★ the table writes the ANF word of the window's slice onto rail 0 -/
theorem g3_rail0 (G : Geo v) (hj : j < v "W1") (k : Nat) (hk : k < v "D") :
    g3 v tanf sp x0 y j (v "dlogBase" + 3 * k) = (tv v tanf j y).testBit k := by
  have := G.dlog_addr; have := G.addr_pp
  have hsel : ∀ S, FormalRV.Audit.Gidney2025.SubmaskPP.subProd (slice v j y) S (v "w1")
      = if ppUpto (slice v j y) S (v "w1") then 1 else 0 :=
    fun S ↦ by rw [subProd_eq_ppProd, ppProd_eq]
  unfold g3
  rw [(tbl_outer_fold tanf (v "tOff" + j * 2 ^ v "w1") (v "ppBase") (v "dlogBase") 3 (v "D")
      (by omega) (by omega) _ (2 ^ v "w1")).2 k hk,
    g2_lab v tanf sp x0 y j G _ (Or.inl (by omega)) (Or.inl (by omega)),
    lab_rail0 v tanf sp x0 y j G k hk, Bool.false_xor,
    tblAcc_congr tanf _ k _ (fun S ↦ ppUpto (slice v j y) S (v "w1")) (2 ^ v "w1")
      (fun S hS ↦ (g2_bands v tanf sp x0 y j G hj).1 S hS)]
  exact tblAcc_eq_anfFold_bit tanf (v "w1") (v "D") _ (slice v j y) _ hsel k hk (2 ^ v "w1")

/-! ### the adder -/

theorem g3_clean (G : Geo v) : ∀ k, k ≤ v "D" - 2 + 1 →
    g3 v tanf sp x0 y j (v "dlogBase" + 3 * k + 2) = false := by
  intro k hk
  have := G.D2; have := G.dlog_addr; have := G.addr_pp
  rw [g3_off v tanf sp x0 y j G _ (fun k' _ ↦ by omega),
    g2_lab v tanf sp x0 y j G _ (Or.inl (by omega)) (Or.inl (by omega)),
    lab_rail2 v tanf sp x0 y j G k (by omega)]

theorem g4_rail0 (G : Geo v) (hj : j < v "W1") (k : Nat) (hk : k < v "D") :
    g4 v tanf sp x0 y j (v "dlogBase" + 3 * k) = (tv v tanf j y).testBit k := by
  have := G.D2
  unfold g4
  rw [final_read _ _ _ (g3_clean v tanf sp x0 y j G) k (by omega)]
  exact g3_rail0 v tanf sp x0 y j G hj k hk

theorem g4_rail1 (G : Geo v) (hj : j < v "W1") (k : Nat) (hk : k < v "D") :
    g4 v tanf sp x0 y j (v "dlogBase" + 3 * k + 1) = (dl v tanf (j + 1) x0 y).testBit k := by
  have := G.D2; have := G.dlog_addr; have := G.addr_pp
  unfold g4
  rw [final_target_sum _ _ _ (g3_clean v tanf sp x0 y j G) (tv v tanf j y) (dl v tanf j x0 y)
    (fun k' hk' ↦ g3_rail0 v tanf sp x0 y j G hj k' (by omega))
    (fun k' hk' ↦ by
      rw [g3_off v tanf sp x0 y j G _ (fun k'' _ ↦ by omega),
        g2_lab v tanf sp x0 y j G _ (Or.inl (by omega)) (Or.inl (by omega)),
        lab_rail1 v tanf sp x0 y j G k' (by omega)])
    k (by omega)]
  show _ = ((dl v tanf j x0 y + tv v tanf j y) % 2 ^ v "D").testBit k
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.add_comm]

theorem g4_rail2 (G : Geo v) (k : Nat) (hk : k < v "D") :
    g4 v tanf sp x0 y j (v "dlogBase" + 3 * k + 2) = false := by
  have := G.D2
  exact final_carry _ _ _ (g3_clean v tanf sp x0 y j G) k (by omega)

theorem g4_off (G : Geo v) (q : Nat) (hq : ∀ k, k < v "D" →
    q ≠ v "dlogBase" + 3 * k ∧ q ≠ v "dlogBase" + 3 * k + 1 ∧ q ≠ v "dlogBase" + 3 * k + 2) :
    g4 v tanf sp x0 y j q = g3 v tanf sp x0 y j q := by
  have := G.D2
  exact final_rest _ _ _ (g3_clean v tanf sp x0 y j G) q (fun k hk ↦ hq k (by omega))

/-- a wire that is not a rail cell is read through the table and the adder -/
theorem g4_spectator (G : Geo v) (q : Nat) (hq : ∀ k, k < v "D" →
    q ≠ v "dlogBase" + 3 * k ∧ q ≠ v "dlogBase" + 3 * k + 1 ∧ q ≠ v "dlogBase" + 3 * k + 2) :
    g4 v tanf sp x0 y j q = g2 v tanf sp x0 y j q := by
  rw [g4_off v tanf sp x0 y j G q hq, g3_off v tanf sp x0 y j G q (fun k hk ↦ (hq k hk).1)]

/-- a record slot is clean before the readout -/
theorem g4_rec (G : Geo v) (q : Nat)
    (hq : v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) :
    g4 v tanf sp x0 y j q = false := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  rw [g4_spectator v tanf sp x0 y j G q (fun k hk ↦ ⟨by omega, by omega, by omega⟩),
    g2_lab v tanf sp x0 y j G q (Or.inr (by omega)) (Or.inr (by omega)),
    lab_rec v tanf sp x0 y j G q hq]

/-! ### the readout -/

theorem mx_sep (G : Geo v) :
    ∀ a b, a < v "D" → b < v "D" → v "dlogBase" + 3 * a ≠ mxBase v j + b := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  intro a b _ _
  rw [mxBase_eq]
  omega

theorem g5_rail0 (G : Geo v) (k : Nat) (hk : k < v "D") :
    g5 v tanf sp x0 y j m (v "dlogBase" + 3 * k) = false :=
  branch_data _ _ _ _ _ _ (by omega) (mx_sep v j G) k hk

theorem g5_rec (k : Nat) (hk : k < v "D") :
    g5 v tanf sp x0 y j m (mxBase v j + k) = m.testBit k :=
  branch_record _ _ _ _ _ _ k hk

theorem g5_off (q : Nat) (hd : ∀ k, k < v "D" → q ≠ v "dlogBase" + 3 * k)
    (hr : ∀ k, k < v "D" → q ≠ mxBase v j + k) :
    g5 v tanf sp x0 y j m q = g4 v tanf sp x0 y j q :=
  branch_off _ _ _ _ _ _ _ hd hr

/-- a wire that is neither a rail cell nor a readout record is read through the table, the
adder and the readout -/
theorem g5_spectator (G : Geo v) (q : Nat) (hq : ∀ k, k < v "D" →
      q ≠ v "dlogBase" + 3 * k ∧ q ≠ v "dlogBase" + 3 * k + 1 ∧ q ≠ v "dlogBase" + 3 * k + 2)
    (hr : ∀ k, k < v "D" → q ≠ mxBase v j + k) :
    g5 v tanf sp x0 y j m q = g2 v tanf sp x0 y j q := by
  rw [g5_off v tanf sp x0 y j m q (fun k hk ↦ (hq k hk).1) hr,
    g4_spectator v tanf sp x0 y j G q hq]

theorem g5_addr (G : Geo v) (hj : j < v "W1") (i : Nat) (hi : i < v "w1") :
    g5 v tanf sp x0 y j m (v "addrBase" + i) = (slice v j y).testBit i := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  rw [g5_spectator v tanf sp x0 y j m G _ (fun k hk ↦ ⟨by omega, by omega, by omega⟩)
    (fun k hk ↦ by rw [mxBase_eq]; omega)]
  exact (g2_bands v tanf sp x0 y j G hj).2 i hi

theorem g5_pp (G : Geo v) (hj : j < v "W1") (s : Nat) (hs : s < 2 ^ v "w1") :
    g5 v tanf sp x0 y j m (v "ppBase" + s) = ppUpto (slice v j y) s (v "w1") := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  rw [g5_spectator v tanf sp x0 y j m G _ (fun k hk ↦ ⟨by omega, by omega, by omega⟩)
    (fun k hk ↦ by rw [mxBase_eq]; omega)]
  exact (g2_bands v tanf sp x0 y j G hj).1 s hs

/-- a record slot outside the window's readout band is clean after the readout -/
theorem g5_rec_off (G : Geo v) (q : Nat)
    (hq : v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v)
    (hr : ∀ k, k < v "D" → q ≠ mxBase v j + k) :
    g5 v tanf sp x0 y j m q = false := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  rw [g5_off v tanf sp x0 y j m q (fun k hk ↦ by omega) hr, g4_rec v tanf sp x0 y j G q hq]

/-! ### the release -/

theorem g6_low (q : Nat) (hq : q < v "ppBase") :
    g6 v tanf sp x0 y j m q = g5 v tanf sp x0 y j m q :=
  FixesOn_relAct (v "w1") (v "addrBase") (v "ppBase") _ q hq

theorem g6_high (G : Geo v) (q : Nat) (hq : v "ppBase" + 2 ^ v "w1" ≤ q) :
    g6 v tanf sp x0 y j m q = g5 v tanf sp x0 y j m q := by
  change relUndoAll (v "w1") (v "addrBase") (v "ppBase")
    (actFold (relInnerAct (v "ppBase") (v "w1")) (v "w1") (g5 v tanf sp x0 y j m)) q = _
  rw [Frames_fixes (Frames_relUndoAll (v "w1") (v "addrBase") (v "ppBase") G.addr_pp) _ _ hq]
  apply relFold_miss (v "ppBase") (v "w1") (v "w1") q le_rfl _
  intro i w hi _ hw
  have hpow : 2 ^ (v "w1" - i) ≤ 2 ^ v "w1" := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- ★ the release returns every product cell to `|0⟩` -/
theorem g6_pp (G : Geo v) (hj : j < v "W1") (s : Nat) (hs : s < 2 ^ v "w1") :
    g6 v tanf sp x0 y j m (v "ppBase" + s) = false :=
  relAct_clears_pp (v "w1") (v "addrBase") (v "ppBase") (slice v j y) s G.w_pos G.addr_pp _ hs
    (g5_pp v tanf sp x0 y j m G hj) (g5_addr v tanf sp x0 y j m G hj)

/-- a wire off the product workspace, the rails and the readout band is read through the whole
window but the copies -/
theorem g6_spectator (G : Geo v) (q : Nat)
    (hpp : q < v "ppBase" ∨ v "ppBase" + 2 ^ v "w1" ≤ q)
    (hq : ∀ k, k < v "D" →
      q ≠ v "dlogBase" + 3 * k ∧ q ≠ v "dlogBase" + 3 * k + 1 ∧ q ≠ v "dlogBase" + 3 * k + 2)
    (hr : ∀ k, k < v "D" → q ≠ mxBase v j + k) :
    g6 v tanf sp x0 y j m q = g2 v tanf sp x0 y j q := by
  rcases hpp with h | h
  · rw [g6_low v tanf sp x0 y j m q h, g5_spectator v tanf sp x0 y j m G q hq hr]
  · rw [g6_high v tanf sp x0 y j m G q h, g5_spectator v tanf sp x0 y j m G q hq hr]

/-! ### the window -/

/-- ★ the window on the label family: rail 1 gains the window word, the readout records of
window `j` hold `m`, nothing else moves -/
theorem winAct_lab (G : Geo v) (hj : j < v "W1") :
    winAct v tanf sp x0 y j m =
      bandOverW (lab v tanf sp x0 y (j + 1)) (fun k ↦ mxBase v j + k) (v "D") m := by
  have hw := width_le v j
  have hsl := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.D2
  have hstride := G.stride
  have hmulj : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hmulj
  have hmx : mxBase v j = v "cb" + j * recordStride v + (v "D" - 1) := rfl
  have hinj : ∀ a b, a < v "D" → b < v "D" → mxBase v j + a = mxBase v j + b → a = b :=
    fun a b _ _ h ↦ Nat.add_left_cancel h
  funext q
  unfold winAct
  rcases classify v G q with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩ | hrec | hout
  · -- an exponent wire
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_spectator v tanf sp x0 y j m G _ (Or.inl (by omega))
        (fun k hk ↦ ⟨by omega, by omega, by omega⟩) (fun k hk ↦ by omega),
      g2_lab v tanf sp x0 y j G _ (Or.inl (by omega)) (Or.inl (by omega)),
      lab_exp v tanf sp x0 y j i hi,
      bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega), lab_exp v tanf sp x0 y _ i hi]
  · -- rail 0
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_low v tanf sp x0 y j m _ (by omega), g5_rail0 v tanf sp x0 y j m G k hk,
      bandOverW_off _ _ _ _ _ (fun k' hk' ↦ by omega), lab_rail0 v tanf sp x0 y _ G k hk]
  · -- rail 1
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_low v tanf sp x0 y j m _ (by omega),
      g5_off v tanf sp x0 y j m _ (fun k' _ ↦ by omega) (fun k' _ ↦ by omega),
      g4_rail1 v tanf sp x0 y j G hj k hk,
      bandOverW_off _ _ _ _ _ (fun k' hk' ↦ by omega), lab_rail1 v tanf sp x0 y _ G k hk]
  · -- rail 2
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_low v tanf sp x0 y j m _ (by omega),
      g5_off v tanf sp x0 y j m _ (fun k' _ ↦ by omega) (fun k' _ ↦ by omega),
      g4_rail2 v tanf sp x0 y j G k hk,
      bandOverW_off _ _ _ _ _ (fun k' hk' ↦ by omega), lab_rail2 v tanf sp x0 y _ G k hk]
  · -- an address wire
    rw [bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega), lab_addr v tanf sp x0 y _ G i hi]
    have hg6 : g6 v tanf sp x0 y j m (v "addrBase" + i) = (slice v j y).testBit i := by
      rw [g6_low v tanf sp x0 y j m _ (by omega), g5_addr v tanf sp x0 y j m G hj i hi]
    by_cases hiw : i < width v j
    · have h := cascActS_at (v "expBase" + j * v "w1") 1 (v "addrBase") 1
        (g6 v tanf sp x0 y j m) (width v j) i hiw (fun a b _ _ ↦ by omega)
        (fun a b _ _ hab ↦ by omega)
      simp only [Nat.one_mul] at h
      rw [h, hg6, slice_testBit, decide_eq_true hiw, Bool.true_and,
        g6_spectator v tanf sp x0 y j m G _ (Or.inl (by omega))
          (fun k hk ↦ ⟨by omega, by omega, by omega⟩) (fun k hk ↦ by omega),
        g2_lab v tanf sp x0 y j G _ (Or.inl (by omega)) (Or.inl (by omega)),
        show v "expBase" + j * v "w1" + i = v "expBase" + (j * v "w1" + i) by omega,
        lab_exp v tanf sp x0 y j _ (by omega), Bool.xor_self]
    · rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega), hg6, slice_testBit,
        decide_eq_false hiw, Bool.false_and]
  · -- a product wire
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega), g6_pp v tanf sp x0 y j m G hj s hs,
      bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega), lab_pp v tanf sp x0 y _ G s hs]
  · -- a record slot
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_high v tanf sp x0 y j m G q (by omega)]
    by_cases hmxq : mxBase v j ≤ q ∧ q < mxBase v j + v "D"
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < v "D" ∧ q = mxBase v j + k :=
        ⟨q - mxBase v j, by omega, by omega⟩
      rw [g5_rec v tanf sp x0 y j m k hk, bandOverW_at _ _ _ _ k hk hinj]
    · have hr : ∀ k, k < v "D" → q ≠ mxBase v j + k := fun k hk he ↦ hmxq ⟨by omega, by omega⟩
      rw [g5_rec_off v tanf sp x0 y j m G q hrec hr, bandOverW_off _ _ _ _ _ hr,
        lab_rec v tanf sp x0 y _ G q hrec]
  · -- outside every band
    obtain ⟨h1, h2, h3, h4, h5⟩ := hout
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by omega),
      g6_spectator v tanf sp x0 y j m G _ (by omega)
        (fun k hk ↦ ⟨by omega, by omega, by omega⟩) (fun k hk ↦ by omega),
      g2_lab v tanf sp x0 y j G _ (by omega) (by omega),
      lab_out v tanf sp x0 y j q ⟨h1, h2, h3, h4, h5⟩,
      bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega),
      lab_out v tanf sp x0 y _ q ⟨h1, h2, h3, h4, h5⟩]

/-! ## §4 THE PHASES: THE READOUT'S AND THE VENT'S, AND THEIR CANCELLATION -/

/-- the phase the vent's `Z` row for readout bit `b` puts on a label -/
noncomputable def zph (b : Nat) (f : Nat → Bool) : ℂ :=
  ∏ S ∈ Finset.range (2 ^ v "w1"),
    if (tanf (v "tOff" + j * 2 ^ v "w1" + S)).testBit b then rzPhase (-Real.pi) (f (v "ppBase" + S))
    else 1

/-- a product of `Z` signs over a selection is the parity of the selected table bits -/
theorem prod_sign (tOff b : Nat) (sel : Nat → Bool) : ∀ A : Nat,
    (∏ S ∈ Finset.range A,
        if (tanf (tOff + S)).testBit b then (if sel S then (-1 : ℂ) else 1) else 1) =
      if tblAcc tanf tOff sel b A then -1 else 1
  | 0 => by simp [tblAcc]
  | A + 1 => by
    rw [Finset.prod_range_succ, prod_sign tOff b sel A]
    show _ = if xor (tblAcc tanf tOff sel b A) (tblBit tanf tOff A b && sel A) then -1 else 1
    rw [tblBit_eq_testBit]
    generalize tblAcc tanf tOff sel b A = t
    generalize (tanf (tOff + A)).testBit b = u
    generalize sel A = s
    cases t <;> cases u <;> cases s <;> simp

/-- ★ on the live one-hot tree the vent's row for bit `b` is exactly `(-1)^{bit b of the
window word}` -/
theorem zph_eq (G : Geo v) (hj : j < v "W1") (b : Nat) (hb : b < v "D") :
    zph v tanf j b (g5 v tanf sp x0 y j m) = if (tv v tanf j y).testBit b then -1 else 1 := by
  have hsel : ∀ S, FormalRV.Audit.Gidney2025.SubmaskPP.subProd (slice v j y) S (v "w1")
      = if ppUpto (slice v j y) S (v "w1") then 1 else 0 :=
    fun S ↦ by rw [subProd_eq_ppProd, ppProd_eq]
  have htv : (tv v tanf j y).testBit b =
      tblAcc tanf (v "tOff" + j * 2 ^ v "w1") (fun S ↦ ppUpto (slice v j y) S (v "w1")) b
        (2 ^ v "w1") :=
    (tblAcc_eq_anfFold_bit tanf (v "w1") (v "D") _ (slice v j y) _ hsel b hb (2 ^ v "w1")).symm
  rw [htv, ← prod_sign]
  unfold zph
  refine Finset.prod_congr rfl (fun S hS ↦ ?_)
  rw [g5_pp v tanf sp x0 y j m G hj S (Finset.mem_range.mp hS)]
  generalize ppUpto (slice v j y) S (v "w1") = p
  cases p
  · simp [rzPhase]
  · rw [rzPhase_neg_pi_true]
    simp

theorem phase_eq (G : Geo v) (hj : j < v "W1") :
    phase (v "dlogBase") 3 (v "D") m (g4 v tanf sp x0 y j) =
      ∏ k ∈ Finset.range (v "D"),
        if m.testBit k then (if (tv v tanf j y).testBit k then (-1 : ℂ) else 1) else 1 := by
  unfold phase
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [g4_rail0 v tanf sp x0 y j G hj k (Finset.mem_range.mp hk)]

/-- ★★ THE VENT CANCELS THE READOUT'S PHASE, branch by branch -/
theorem phase_cancel (G : Geo v) (hj : j < v "W1") :
    phase (v "dlogBase") 3 (v "D") m (g4 v tanf sp x0 y j) *
      ∏ b ∈ Finset.range (v "D"),
        (if m.testBit b then zph v tanf j b (g5 v tanf sp x0 y j m) else 1) = 1 := by
  rw [phase_eq v tanf sp x0 y j m G hj, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun k hk ↦ ?_)
  rw [zph_eq v tanf sp x0 y j m G hj k (Finset.mem_range.mp hk)]
  generalize m.testBit k = a
  generalize (tv v tanf j y).testBit k = t
  cases a <;> cases t <;> simp

end Window

/-! ## §5 THE COMMANDS AVOID THE RECORDS THEY DO NOT OWN -/

theorem copyCommand_eq (v : String → Nat) (j : Nat) :
    copyCommand v j = gateCom (v "dim") (ascGate (cascGateS (v "expBase" + j * v "w1") 1
      (v "addrBase") 1) (min (v "w1") (v "m" - j * v "w1"))) := rfl

/-- the copy avoids every record wire -/
theorem copy_avoids (v : String → Nat) (j : Nat) (G : Geo v) (q : Nat) (hq : v "cb" ≤ q) :
    ComAvoids q (copyCommand v j) := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.m_cov
  unfold copyCommand
  apply HoareCascadeContract.command_avoids
  · intro i hi
    simp only [HoareLoop1CopyContract.values, HoareLoop1CopyContract.width] at hi ⊢
    have := Nat.min_le_right (v "w1") (v "m" - j * v "w1")
    omega
  · intro i hi
    simp only [HoareLoop1CopyContract.values, HoareLoop1CopyContract.width] at hi ⊢
    have := Nat.min_le_left (v "w1") (v "m" - j * v "w1")
    omega

theorem pp_avoids (v : String → Nat) (G : Geo v) (q : Nat)
    (ha : ∀ i, i < v "w1" → q ≠ v "addrBase" + i)
    (hp : ∀ s, s < 2 ^ v "w1" → q ≠ v "ppBase" + s) :
    ComAvoids q (ppCommand v) := by
  unfold ppCommand ppCom
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.command_avoids (v "dim") (v "w1")
    (v "addrBase") (v "ppBase") q G.w_pos ha hp

theorem table_avoids (v : String → Nat) (j : Nat) (aenv : ArrEnv) (q : Nat)
    (hp : ∀ s, s < 2 ^ v "w1" → q ≠ v "ppBase" + s)
    (hd : ∀ k, k < v "D" → q ≠ v "dlogBase" + 3 * k) :
    ComAvoids q (tableCommand v j aenv) := by
  unfold tableCommand tblAllCom
  refine ComAvoids.foldl_range q (2 ^ v "w1") _ (fun S hS ↦ ?_)
  unfold tblOuterCom
  refine ComAvoids.foldl_range q (v "D") _ (fun k hk ↦ ?_)
  unfold tblInnerCom
  split
  · exact .embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hp S hS, hd k hk⟩)
  · exact .cskip

theorem adder_avoids (v : String → Nat) (j : Nat) (q : Nat)
    (hoff : ∀ i, i < 3 * v "D" → q ≠ v "dlogBase" + i)
    (hcb : ∀ i, i < v "D" - 1 → q ≠ recordBase v j + i) :
    ComAvoids q (adderCommand v j) := by
  unfold adderCommand
  exact addNoCarryComAt_avoids _ _ _ _ _ hoff hcb

theorem mx_avoids (v : String → Nat) (j : Nat) (q : Nat)
    (hd : ∀ k, k < v "D" → q ≠ v "dlogBase" + 3 * k)
    (hr : ∀ k, k < v "D" → q ≠ mxBase v j + k) :
    ComAvoids q (mxCommand v j) := by
  unfold mxCommand
  exact HoareReadoutFrame.mx_avoids _ _ _ _ _ (fun k hk ↦ ⟨hd k hk, hr k hk⟩)

theorem vent_avoids (v : String → Nat) (j : Nat) (aenv : ArrEnv) (q : Nat)
    (hp : ∀ s, s < 2 ^ v "w1" → q ≠ v "ppBase" + s)
    (hr : ∀ b, b < v "D" → q ≠ mxBase v j + b) :
    ComAvoids q (ventCommand v j aenv) := by
  unfold ventCommand
  refine ComAvoids.foldl_range q (v "D") _ (fun b hb ↦ ?_)
  refine .meas _ (hr b hb).symm ?_ .cskip
  unfold zRow
  refine ComAvoids.foldl_range q (2 ^ v "w1") _ (fun S hS ↦ ?_)
  split
  · exact .embedU _ (by show q ≠ _; exact hp S hS)
  · exact .cskip

theorem release_avoids (v : String → Nat) (j : Nat) (q : Nat)
    (ha : ∀ i, i < v "w1" → q ≠ v "addrBase" + i)
    (hp : ∀ s, s < 2 ^ v "w1" → q ≠ v "ppBase" + s)
    (hr : ∀ i, i < 2 ^ v "w1" - v "w1" - 1 → q ≠ relBase v j + i) :
    ComAvoids q (releaseCommand v j) := by
  unfold releaseCommand
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.release_avoids _ q _ _ _ _ _
    ha hp hr

/-- the whole window avoids every record wire of the windows before it -/
theorem iteration_avoids (v : String → Nat) (aenv : ArrEnv) (G : Geo v) (n : Nat)
    (hn : n < v "W1") (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + n * recordStride v) :
    ComAvoids q (iterationCommand v n aenv) := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.stride; have := G.D2
  have hlk : lk v = 2 ^ v "w1" - v "w1" - 1 := rfl
  have hcopy := copy_avoids v n G q hq.1
  refine .useq hcopy (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ hcopy))))))
  · exact pp_avoids v G q (fun i hi ↦ by omega) (fun s hs ↦ by omega)
  · exact table_avoids v n aenv q (fun s hs ↦ by omega) (fun k hk ↦ by omega)
  · exact adder_avoids v n q (fun i hi ↦ by omega) (fun i hi ↦ by rw [recordBase_eq]; omega)
  · exact mx_avoids v n q (fun k hk ↦ by omega) (fun k hk ↦ by rw [mxBase_eq]; omega)
  · exact vent_avoids v n aenv q (fun s hs ↦ by omega) (fun b hb ↦ by rw [mxBase_eq]; omega)
  · exact release_avoids v n q (fun i hi ↦ by omega) (fun s hs ↦ by omega)
      (fun i hi ↦ by rw [relBase_eq]; omega)

/-! ## §6 THE CHANNEL -/

section Channel

variable (v : String → Nat) (aenv : ArrEnv) {ι : Type} (S : Finset ι) (α : ι → ℂ)
  (x0 y : ι → Nat) (sp : ι → Nat → Bool)


theorem table_step (G : Geo v) (j : Nat) (F : ι → Nat → Bool) :
    c_eval (tableCommand v j aenv) (superOf (v "dim") S α F) =
      superOf (v "dim") S α (fun x ↦ tblAll (arrAt aenv "Tanf") (v "tOff" + j * 2 ^ v "w1")
        (v "ppBase") (v "dlogBase") 3 (v "D") (2 ^ v "w1") (F x)) := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.cb_dim
  unfold tableCommand
  exact superOf_map (v "dim") S α F _ _ (fun x _ y _ ↦
    table_pair (v "dim") (arrAt aenv "Tanf") (v "tOff" + j * 2 ^ v "w1") (v "ppBase")
      (v "dlogBase") 3 (v "D") (2 ^ v "w1") (by omega) (by omega) (by omega) (F x) (F y))


/-- the vent's `Z` row for bit `b` is diagonal with the phase `zph b` -/
theorem zRow_pair (G : Geo v) (j b : Nat) (f g : Nat → Bool) :
    c_eval (zRow v j aenv b) (outerOf (v "dim") f g) =
      (zph v (arrAt aenv "Tanf") j b f * star (zph v (arrAt aenv "Tanf") j b g)) •
        outerOf (v "dim") f g := by
  have := G.pp_cb; have := G.cb_dim; have := G.w1_pow
  unfold zRow zph
  refine fold_phase_pair (v "dim") _
    (fun S f ↦ if (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
      then rzPhase (-Real.pi) (f (v "ppBase" + S)) else 1) (2 ^ v "w1") (fun S hS f g ↦ ?_) f g
  by_cases h : (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b = true
  · simp only [h, ↓reduceIte]
    exact embedU_Rz_pair (v "dim") (v "ppBase" + S) (by omega) (-Real.pi) f g
  · simp only [h, Bool.false_eq_true, ↓reduceIte, star_one, mul_one, one_smul]
    rfl

/-- the vent's first `n` rows on branch `m` -/
theorem vent_fold (G : Geo v) (j : Nat) (hj : j < v "W1") (m : Nat) (β : ι → ℂ) :
    ∀ n, n ≤ v "D" →
      c_eval ((List.range n).foldl (fun acc b ↦ Com.useq acc
          (Com.meas (mxBase v j + b) (zRow v j aenv b) Com.cskip)) Com.cskip)
        (superOf (v "dim") S β (fun x ↦ g5 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m)) =
      superOf (v "dim") S (fun x ↦ β x * ∏ b ∈ Finset.range n,
          (if m.testBit b then zph v (arrAt aenv "Tanf") j b
            (g5 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m) else 1))
        (fun x ↦ g5 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m) := by
  intro n
  induction n with
  | zero =>
    intro _
    show superOf (v "dim") S β _ = _
    refine superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
    simp
  | succ n ih =>
    intro hn
    have := G.pp_cb; have := G.w1_pow; have := G.cb_dim; have := G.stride; have := G.D2
    have hmul : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega),
      cif_phase_superOf (v "dim") S _ _ (mxBase v j + n) (by rw [mxBase_eq]; omega)
        (zRow v j aenv n) (zph v (arrAt aenv "Tanf") j n) (zRow_pair v aenv G j n)
        (m.testBit n) (fun x _ ↦ g5_rec v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m n
          (by omega))]
    refine superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
    dsimp only
    rw [Finset.prod_range_succ, mul_assoc]

/-- ★★ THE VENT: on branch `m` it multiplies the readout's phase away and leaves the label -/
theorem vent_step (G : Geo v) (j : Nat) (hj : j < v "W1") (m : Nat) :
    c_eval (ventCommand v j aenv)
        (superOf (v "dim") S
          (fun x ↦ α x * phase (v "dlogBase") 3 (v "D") m
            (g4 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j))
          (fun x ↦ g5 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m)) =
      superOf (v "dim") S α (fun x ↦ g5 v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m) := by
  unfold ventCommand
  rw [vent_fold v aenv S x0 y sp G j hj m _ (v "D") le_rfl]
  refine superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
  dsimp only
  rw [mul_assoc, phase_cancel v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j m G hj, mul_one]


end Channel


#verify_clean sum_branch_mix
#verify_clean phase_cancel
#verify_clean winAct_lab
#verify_clean vent_step

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
