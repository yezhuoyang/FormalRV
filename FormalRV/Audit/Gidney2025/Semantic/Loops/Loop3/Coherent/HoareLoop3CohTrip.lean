import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohInitChain
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3CoherentArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterFamily

/-!
# Outer trips of the coherent gLoop3 row in closed form

This module gives the coherent `gLoop3` row's outer trips in closed form. During trip `u` (window `j = u + 2`)
after `k` steps a member's label `labAt` holds the records written so far (the key word), the accumulator on
the helper's rail 1 and the trip's residue on the residue lane. A step's parsed row moves the label to the
next step's (its saved reading appended to the key) with the saved-sign phase of the parent table's borrow
(`step_label`). `tripsW` and `recW` are the record wires, and `ampAt` with `amp_step` and `amp_mx` is the
amplitude, a sign per record bit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop3InnerState (window)

/-! ### Record wires and the trip label -/

/-- The helper's rail 1. -/
def rail1W (v : String → Nat) : List Nat := strideWires (v "helpBase" + 1) 3 (v "ell" + 1)

/-- Trip `j`'s first `k` saved slots. -/
def slotsW (v : String → Nat) (j k : Nat) : List Nat :=
  (List.range k).map (HoareLoop3Layout.slot v j)

/-- Trip `j`'s X-readout records. -/
def mxW (v : String → Nat) (j : Nat) : List Nat :=
  strideWires (HoareLoop3RoundCalls.recordBase v j) 1 (v "ell" + 1)

/-- The records of the first `u` trips, in the order they are written. -/
def tripsW (v : String → Nat) : Nat → List Nat
  | 0 => []
  | u + 1 => tripsW v u ++ (slotsW v (u + 2) (v "W3b") ++ mxW v (u + 2))

/-- The records written within trip `u` after `k` steps. -/
def recW (v : String → Nat) (u k : Nat) : List Nat := tripsW v u ++ slotsW v (u + 2) k

/-- The label during trip `u` after `k` steps at key word `M`. -/
noncomputable def labAt (T : Tables) (v : String → Nat) (u k M z d : Nat) : Nat → Bool :=
  writeBits (recW v u k) M
    (writeBits (rail1W v) (accumulator T v (u + 2) k d (residue T v u d))
      (labR v (residue T v u d) z d))

/-- The step's values at trip `u`, step `k`. -/
abbrev stepV (v : String → Nat) (u k : Nat) : String → Nat := HoareLoop3Layout.values v (u + 2) k

theorem recW_succ (v : String → Nat) (u k : Nat) :
    recW v u (k + 1) = recW v u k ++ [HoareLoop3Layout.slot v (u + 2) k] := by
  simp [recW, slotsW, List.range_succ]

theorem recW_length (v : String → Nat) (u k : Nat) :
    (recW v u k).length = (tripsW v u).length + k := by
  simp [recW, slotsW]

#verify_clean recW_succ
#verify_clean recW_length

/-! ### Writing bits on concatenated wire lists -/

theorem writeBits_append (L1 L2 : List Nat) (x : Nat) (f : Nat → Bool) :
    writeBits (L1 ++ L2) x f = writeBits L2 (x >>> L1.length) (writeBits L1 x f) := by
  unfold writeBits
  rw [List.zipIdx_append, List.foldl_append, Nat.zero_add,
    List.zipIdx_eq_map_add (l := L2) (i := L1.length), List.foldl_map]
  congr 1
  funext g p
  rw [Nat.testBit_shiftRight]

theorem writeBits_bits_congr (L : List Nat) (x y : Nat) (f : Nat → Bool)
    (h : ∀ t < L.length, x.testBit t = y.testBit t) : writeBits L x f = writeBits L y f := by
  unfold writeBits
  apply List.foldl_ext
  intro g p hp
  have hl : p.2 < L.length := by simpa using List.snd_lt_of_mem_zipIdx hp
  rw [h p.2 hl]

theorem writeBits_notMem (L : List Nat) (x : Nat) (f : Nat → Bool) (q : Nat) (hq : q ∉ L) :
    writeBits L x f q = f q := by
  unfold writeBits
  rw [show L.zipIdx.foldl (fun g p ↦ setAt g p.1 (x.testBit p.2)) f =
      (L.zipIdx.map (fun p ↦ (p.1, x.testBit p.2))).foldl (fun g p ↦ setAt g p.1 p.2) f by
    rw [List.foldl_map]]
  apply foldl_setAt_notMem
  intro p hp he
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  apply hq
  rw [← he]
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp')

theorem writeBits_single (w x : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits [w] x f q = if q = w then x.testBit 0 else f q := by
  by_cases h : q = w
  · subst h; simp [writeBits, setAt]
  · simp [writeBits, setAt, h]

#verify_clean writeBits_append
#verify_clean writeBits_bits_congr
#verify_clean writeBits_notMem
#verify_clean writeBits_single

/-! ### Where the records lie -/

theorem mem_tripsW (v : String → Nat) (u q : Nat) :
    q ∈ tripsW v u ↔ (∃ u' < u, ∃ k' < v "W3b", q = HoareLoop3Layout.slot v (u' + 2) k') ∨
      (∃ u' < u, ∃ b < v "ell" + 1, q = HoareLoop3RoundCalls.recordBase v (u' + 2) + b) := by
  induction u with
  | zero => simp [tripsW]
  | succ n ih =>
    simp only [tripsW, List.mem_append, ih, slotsW, mxW, List.mem_map, List.mem_range,
      HoareConstAddCoherent.mem_stride1]
    constructor
    · rintro ((⟨u', hu', k', hk', rfl⟩ | ⟨u', hu', b, hb, rfl⟩) | (⟨k', hk', rfl⟩ | ⟨h1, h2⟩))
      · exact Or.inl ⟨u', by omega, k', hk', rfl⟩
      · exact Or.inr ⟨u', by omega, b, hb, rfl⟩
      · exact Or.inl ⟨n, by omega, k', hk', rfl⟩
      · exact Or.inr ⟨n, by omega, q - HoareLoop3RoundCalls.recordBase v (n + 2), by omega,
          by omega⟩
    · rintro (⟨u', hu', k', hk', rfl⟩ | ⟨u', hu', b, hb, rfl⟩)
      · by_cases h : u' < n
        · exact Or.inl (Or.inl ⟨u', h, k', hk', rfl⟩)
        · have : u' = n := by omega
          subst this
          exact Or.inr (Or.inl ⟨k', hk', rfl⟩)
      · by_cases h : u' < n
        · exact Or.inl (Or.inr ⟨u', h, b, hb, rfl⟩)
        · have : u' = n := by omega
          subst this
          exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem mem_recW (v : String → Nat) (u k q : Nat) :
    q ∈ recW v u k ↔ (∃ u' < u, ∃ k' < v "W3b", q = HoareLoop3Layout.slot v (u' + 2) k') ∨
      (∃ u' < u, ∃ b < v "ell" + 1, q = HoareLoop3RoundCalls.recordBase v (u' + 2) + b) ∨
      (∃ k' < k, q = HoareLoop3Layout.slot v (u + 2) k') := by
  simp only [recW, List.mem_append, mem_tripsW, slotsW, List.mem_map, List.mem_range]
  constructor
  · rintro ((h | h) | ⟨k', hk', rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k', hk', rfl⟩)
  · rintro (h | h | ⟨k', hk', rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨k', hk', rfl⟩

section geo
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

/-- Every record lies in the local region's readout slices or in the saved band. -/
theorem recW_where (u k : Nat) (hu : u < v "W3a" - 2) (hk : k ≤ v "W3b") (q : Nat)
    (hq : q ∈ recW v u k) :
    (v "recBase" ≤ q ∧ q < v "recBase" + u * v "W3b" + k) ∨
      (v "cb" ≤ q ∧ q < HoareLoop3Layout.stepBase v (u + 2) 0) := by
  have hs := h.local_before_persistent
  rw [mem_recW] at hq
  rcases hq with ⟨u', hu', k', hk', rfl⟩ | ⟨u', hu', b, hb, rfl⟩ | ⟨k', hk', rfl⟩
  · left
    have := Nat.mul_le_mul_right (v "W3b") (show u' + 1 ≤ u by omega)
    unfold HoareLoop3Layout.slot
    rw [show u' + 2 - 2 = u' by omega]
    simp only [Nat.add_mul, Nat.one_mul] at this
    constructor <;> nlinarith
  · right
    have hrp := (HoareLoop3RoundCalls.record_partition v (u' + 2) (by omega)).1
    have hmono : HoareLoop3Layout.stepBase v (u' + 2 + 1) 0 ≤
        HoareLoop3Layout.stepBase v (u + 2) 0 := by
      unfold HoareLoop3Layout.stepBase
      have := Nat.mul_le_mul_right (HoareLoop3Layout.roundSize v)
        (show u' + 2 + 1 - 2 ≤ u + 2 - 2 by omega)
      omega
    unfold HoareLoop3RoundCalls.recordBase HoareLoop3Layout.stepBase at *
    constructor <;> omega
  · left
    unfold HoareLoop3Layout.slot
    rw [show u + 2 - 2 = u by omega]
    constructor <;> omega

end geo

#verify_clean mem_recW
#verify_clean recW_where

/-! ### A step on a trip label -/

theorem window_testBit (w j x i : Nat) :
    (window w j x).testBit i = (decide (i < w) && x.testBit (j * w + i)) := by
  unfold window
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]

/-- Every wire below `cb` is off the records. -/
theorem low_notMem_recW (v : String → Nat) (h : HoareLoop3Layout.Layout v) (u k q : Nat)
    (hu : u < v "W3a" - 2) (hk : k ≤ v "W3b") (hq : q < v "cb") : q ∉ recW v u k := by
  intro hm
  have hs := h.local_before_persistent
  unfold HoareLoop3Layout.localEnd at hs
  rcases recW_where v h u k hu hk q hm with h1 | h1 <;> omega

section step
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

theorem modulus_eq : v "modulus" = T.pr (v "i") ∧ v "modulus" ≤ 2 ^ v "ell" := by
  have hf : HoareLoop3TableAgreement.fuel F v = (HoareLoop3TableAgreement.fuel F v - 2) + 2 := by
    unfold HoareLoop3TableAgreement.fuel; omega
  exact HoareLoop3TableAgreement.modulus_facts _ c v hv T hT (by rwa [← hf])

/-- The trip label off the records and rail 1 is the input label with the trip's residue. -/
theorem labAt_low (u k M z d q : Nat) (hu : u < v "W3a" - 2) (hk : k ≤ v "W3b")
    (hq : q < v "cb") (hr : ∀ i < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * i) :
    labAt T v u k M z d q = labR v (residue T v u d) z d q := by
  unfold labAt
  rw [writeBits_notMem _ _ _ _ (low_notMem_recW v h u k q hu hk hq)]
  rw [rail1W, HoareConstAddCoherent.writeBits_ite3, if_neg (by
    rintro ⟨h1, h2, h3⟩
    exact hr ((q - (v "helpBase" + 1)) / 3) (by omega) (by omega))]

/-- The words a step reads off a trip label. -/
theorem step_words (u k M z d : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    dlogWin (stepV v u k) (labAt T v u k M z d) = window (v "w3") (u + 2) d ∧
    resWin (stepV v u k) (labAt T v u k M z d) = window (v "w3") k (residue T v u d) ∧
    accW (stepV v u k) (labAt T v u k M z d) = accumulator T v (u + 2) k d (residue T v u d) := by
  obtain ⟨hmod, hmle⟩ := modulus_eq F c v hv h aenv ht T hT hold
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have e7 := h.padded_residue; have e8 := h.window_pos
  have hjw : (u + 2) * v "w3" + v "w3" ≤ v "W3a" * v "w3" := by
    have := Nat.mul_le_mul_right (v "w3") (show u + 2 + 1 ≤ v "W3a" by omega)
    rwa [Nat.succ_mul] at this
  have hkw : k * v "w3" + v "w3" ≤ v "W3b" * v "w3" := by
    have := Nat.mul_le_mul_right (v "w3") (show k + 1 ≤ v "W3b" by omega)
    rwa [Nat.succ_mul] at this
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hpos : 0 < v "modulus" := by have := h.modulus_pos; omega
  have hr2 : residue T v u d < 2 ^ (v "ell" + 1) := by
    have := Nat.mod_lt (T.gr (v "i") ^ (d % 2 ^ ((u + 2) * v "w3"))) hpos
    unfold residue
    calc _ < v "modulus" := this
      _ ≤ 2 ^ v "ell" := hmle
      _ ≤ 2 ^ (v "ell" + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha2 : accumulator T v (u + 2) k d (residue T v u d) < 2 ^ (v "ell" + 1) := by
    have := Nat.mod_lt (residue T v u d % 2 ^ (k * v "w3") * HoareLoop3A2InnerInvariant.factor T v
      (u + 2) d) hpos
    unfold accumulator
    calc _ < v "modulus" := this
      _ ≤ 2 ^ v "ell" := hmle
      _ ≤ 2 ^ (v "ell" + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
    intro i hi
    change i < v "w3" at hi
    change labAt T v u k M z d (v "dlogBase" + 3 * ((u + 2) * v "w3") + 1 + 3 * i) = _
    rw [labAt_low F c v hv h aenv ht T hT hold u k M z d _ hu hk.le (by omega) (fun i' _ ↦ by omega),
      labR, HoareConstAddCoherent.writeBits_ite3, if_neg (by omega), lab0_ite]
    have hs := h.local_before_persistent
    unfold HoareLoop3Layout.localEnd at hs
    simp (disch := omega) only [if_neg]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    change _ = (decide (i < v "w3") && _)
    rw [decide_eq_true hi, Bool.true_and, if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  · apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
    intro i hi
    change i < v "w3" at hi
    change labAt T v u k M z d (v "resBase" + 3 * (k * v "w3") + 1 + 3 * i) = _
    rw [labAt_low F c v hv h aenv ht T hT hold u k M z d _ hu hk.le (by omega) (fun i' _ ↦ by omega),
      labR, HoareConstAddCoherent.writeBits_ite3]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    change _ = (decide (i < v "w3") && _)
    rw [decide_eq_true hi, Bool.true_and]
    by_cases hlo : k * v "w3" + i < v "ell" + 1
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
      congr 1; omega
    · rw [if_neg (by omega), lab0_ite]
      simp (disch := omega) only [if_pos, if_neg, ite_self]
      symm
      apply Nat.testBit_lt_two_pow
      calc residue T v u d < 2 ^ (v "ell" + 1) := hr2
        _ ≤ 2 ^ (i + k * v "w3") := Nat.pow_le_pow_right (by norm_num) (by omega)
  · apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ ha2).mpr
    intro i hi
    change i < v "ell" + 1 at hi
    change labAt T v u k M z d (v "helpBase" + (3 * i + 1)) = _
    unfold labAt
    rw [writeBits_notMem _ _ _ _ (low_notMem_recW v h u k _ hu hk.le (by omega)), rail1W,
      HoareConstAddCoherent.writeBits_ite3, if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega

end step

#verify_clean window_testBit
#verify_clean low_notMem_recW
#verify_clean step_words

/-! ### The step's result, borrow and label on a trip label -/

theorem writeBits_congr_at (L : List Nat) (x : Nat) (f g : Nat → Bool) (q : Nat)
    (h : f q = g q) : writeBits L x f q = writeBits L x g q := by
  unfold writeBits
  generalize L.zipIdx = P
  induction P generalizing f g with
  | nil => exact h
  | cons p P ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold setAt
    split
    · rfl
    · exact h

theorem key_shift (n M s : Nat) (hM : M < 2 ^ n) : (M + 2 ^ n * s) >>> n = s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt hM, Nat.zero_add]

theorem key_low (n M s t : Nat) (hM : M < 2 ^ n) (ht : t < n) :
    (M + 2 ^ n * s).testBit t = M.testBit t := by
  have := Nat.testBit_mod_two_pow (M + 2 ^ n * s) n t
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM, decide_eq_true ht, Bool.true_and] at this
  exact this.symm

theorem middle_word (V : String → Nat) (aenv : ArrEnv) (a b : Nat) :
    HoareLoop3Middle.result V aenv a b = HoareModAddBackChain.result (V "ell") (V "modulus")
      (HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values V) 0 aenv a b) := by
  unfold HoareLoop3Middle.result HoareLoop3LookupArithmetic.operand
  rw [HoareConstAddChain.xor_zero_mod,
    Nat.mod_eq_of_lt (HoareLoop3StepValue.fold_lt _ _ _ _ _ _)]
  simp [HoareAnfMiddleConsume.word, HoareLoop3A2Lowering.values,
    HoareLoop3A2VentLowering.values]

/-- The parent table's borrow at trip `u`, step `k`. -/
noncomputable def borrowAt (T : Tables) (v : String → Nat) (u k d : Nat) : Nat :=
  HoareLoop3CoherentArithmetic.borrow T v (u + 2) k d (residue T v u d)
    (accumulator T v (u + 2) k d (residue T v u d))

section step2
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The step's result on a trip label is the next accumulator. -/
theorem step_res (u k M z d : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    stepRes (stepV v u k) aenv (labAt T v u k M z d) =
      accumulator T v (u + 2) (k + 1) d (residue T v u d) := by
  obtain ⟨hmod, -⟩ := modulus_eq F c v hv h aenv ht T hT hold
  obtain ⟨h1, h2, h3⟩ := step_words F c v hv h aenv ht T hT hold u k M z d hu hk
  have hpos : 0 < v "modulus" := by have := h.modulus_pos; omega
  unfold stepRes stepWord
  rw [h1, h2, h3, ← middle_word (stepV v u k)]
  change HoareLoop3Middle.result (HoareLoop3Layout.values v (u + 2) k) aenv
    (HoareLoop3Address.copied v (window (v "w3") (u + 2) d)
      (window (v "w3") k (residue T v u d)) 0)
    (accumulator T v (u + 2) k d (residue T v u d)) = _
  rw [HoareLoop3TableAgreement.intended_result F c v hv hold aenv ht T hT u k
    (HoareLoop3Address.copied v (window (v "w3") (u + 2) d) (window (v "w3") k (residue T v u d)) 0)
    (accumulator T v (u + 2) k d (residue T v u d)) hu hk (xorNN_lt _ _ _) (Nat.mod_lt _ hpos)]
  exact HoareLoop3A2InnerInvariant.accumulator_succ T v (u + 2) k d (residue T v u d) hmod

/-- The step's wrap on a trip label is the parent table's borrow. -/
theorem step_wrap (u k M z d : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    HoareModAddBackChain.wrap (v "ell") (stepWord (stepV v u k) aenv (labAt T v u k M z d)) =
      borrowAt T v u k d := by
  obtain ⟨h1, h2, h3⟩ := step_words F c v hv h aenv ht T hT hold u k M z d hu hk
  have hpos : 0 < v "modulus" := by have := h.modulus_pos; omega
  unfold stepWord
  rw [h1, h2, h3]
  change HoareModAddBackChain.wrap (v "ell") (HoareAnfMiddleConsume.word
    (HoareLoop3A2Lowering.values (HoareLoop3Layout.values v (u + 2) k)) 0 aenv
    (HoareLoop3Address.copied v (window (v "w3") (u + 2) d)
      (window (v "w3") k (residue T v u d)) 0)
    (accumulator T v (u + 2) k d (residue T v u d))) = _
  rw [HoareLoop3ParentPhase.source_wrap F c v hv hold aenv ht T hT u k
    (HoareLoop3Address.copied v (window (v "w3") (u + 2) d) (window (v "w3") k (residue T v u d)) 0)
    (accumulator T v (u + 2) k d (residue T v u d)) hu hk (xorNN_lt _ _ _) (Nat.mod_lt _ hpos)]
  rfl

/-- The step's branch amplitude on a trip label. -/
theorem step_phi (u k M z d s : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    stepPhi (stepV v u k) aenv s (labAt T v u k M z d) =
      (Real.sqrt (1 / 2) : ℂ) * (-1 : ℂ) ^ (s * borrowAt T v u k d) := by
  unfold stepPhi stepPh
  rw [show stepV v u k "ell" = v "ell" from rfl, step_wrap F c v hv h aenv ht T hT hold u k M z d hu hk]

/-- The step moves a trip label to the next step's, its saved reading on top of the key. -/
theorem step_label (u k M z d s : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (hM : M < 2 ^ (recW v u k).length) (q : Nat) :
    stepOut (stepV v u k) aenv s (labAt T v u k M z d) q =
      labAt T v u (k + 1) (M + 2 ^ (recW v u k).length * s) z d q := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hres := step_res F c v hv h aenv ht T hT hold u k M z d hu hk
  have hL : labAt T v u (k + 1) (M + 2 ^ (recW v u k).length * s) z d =
      writeBits [HoareLoop3Layout.slot v (u + 2) k] s
        (writeBits (recW v u k) M (writeBits (rail1W v)
          (accumulator T v (u + 2) (k + 1) d (residue T v u d)) (labR v (residue T v u d) z d))) := by
    unfold labAt
    rw [recW_succ, writeBits_append, key_shift _ _ _ hM,
      writeBits_bits_congr _ _ M _ (fun t ht ↦ key_low _ _ _ _ hM ht)]
  have hrs : stepV v u k "rslot" = HoareLoop3Layout.slot v (u + 2) k := rfl
  have hhb : stepV v u k "helpBase" = v "helpBase" := rfl
  have hel : stepV v u k "ell" = v "ell" := rfl
  rw [hL, writeBits_single]
  unfold stepOut
  rw [hrs]
  by_cases hq : q = HoareLoop3Layout.slot v (u + 2) k
  · rw [if_pos hq, if_pos hq]
  · rw [if_neg hq, if_neg hq]
    by_cases hr1 : isRail1 (stepV v u k) q
    · have hr1' : v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 1 := hr1
      rw [if_pos hr1, hres, writeBits_notMem _ _ _ _
        (low_notMem_recW v h u k q hu hk.le (by omega)), rail1W,
        HoareConstAddCoherent.writeBits_ite3, if_pos ⟨by omega, by omega, by omega⟩, hhb]
      congr 1; omega
    · have hr1' : ¬ (v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 1) := hr1
      rw [if_neg hr1]
      unfold labAt
      apply writeBits_congr_at
      rw [rail1W, HoareConstAddCoherent.writeBits_ite3, HoareConstAddCoherent.writeBits_ite3]
      simp (disch := omega) only [if_neg]

end step2

#verify_clean writeBits_congr_at
#verify_clean key_shift
#verify_clean key_low
#verify_clean middle_word
#verify_clean step_res
#verify_clean step_wrap
#verify_clean step_phi
#verify_clean step_label

/-! ### The trip amplitude: a sign per record bit -/

/-- The records one trip writes: its saved slots, then its readout records. -/
def tripLen (v : String → Nat) : Nat := v "W3b" + (v "ell" + 1)

theorem tripsW_length (v : String → Nat) (u : Nat) : (tripsW v u).length = u * tripLen v := by
  induction u with
  | zero => simp [tripsW]
  | succ n ih =>
    simp only [tripsW, List.length_append, ih, slotsW, mxW, strideWires, List.length_map,
      List.length_range, tripLen, Nat.succ_mul]

theorem tripsW_succ_length (v : String → Nat) (u : Nat) :
    (tripsW v (u + 1)).length = (recW v u (v "W3b")).length + (v "ell" + 1) := by
  simp only [tripsW, recW, List.length_append, slotsW, mxW, strideWires, List.length_map,
    List.length_range]
  omega

/-- The sign coefficient of the record at stage position `t`: a saved slot's borrow or a
readout record's old-residue bit. -/
noncomputable def coefT (T : Tables) (v : String → Nat) (t d : Nat) : Nat :=
  if t % tripLen v < v "W3b" then borrowAt T v (t / tripLen v) (t % tripLen v) d
  else ((residue T v (t / tripLen v) d).testBit (t % tripLen v - v "W3b")).toNat

noncomputable def phaseAt (T : Tables) (v : String → Nat) (n M d : Nat) : Nat :=
  ∑ t ∈ Finset.range n, (M.testBit t).toNat * coefT T v t d

/-- The amplitude factor of key word `M` after `n` records. -/
noncomputable def ampAt (T : Tables) (v : String → Nat) (n M d : Nat) : ℂ :=
  (Real.sqrt (1 / 2) : ℂ) ^ n * (-1 : ℂ) ^ phaseAt T v n M d

theorem phaseAt_mod (T : Tables) (v : String → Nat) (n M d : Nat) :
    phaseAt T v n (M % 2 ^ n) d = phaseAt T v n M d := by
  unfold phaseAt
  refine Finset.sum_congr rfl (fun t ht ↦ ?_)
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp ht), Bool.true_and]

theorem coefT_at (T : Tables) (v : String → Nat) (u r d : Nat) (hr : r < tripLen v) :
    coefT T v (u * tripLen v + r) d =
      if r < v "W3b" then borrowAt T v u r d
      else ((residue T v u d).testBit (r - v "W3b")).toNat := by
  have hT : 0 < tripLen v := by unfold tripLen; omega
  unfold coefT
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- A step's saved reading extends the amplitude by its borrow sign. -/
theorem amp_step (T : Tables) (v : String → Nat) (u k M d : Nat) (hk : k < v "W3b")
    (hM : M < 2 ^ ((recW v u k).length + 1)) :
    ampAt T v (recW v u k).length (M % 2 ^ (recW v u k).length) d *
        ((Real.sqrt (1 / 2) : ℂ) * (-1 : ℂ) ^ (M / 2 ^ (recW v u k).length * borrowAt T v u k d)) =
      ampAt T v (recW v u (k + 1)).length M d := by
  have hn1 : (recW v u (k + 1)).length = (recW v u k).length + 1 := by
    rw [recW_length, recW_length]; omega
  have hc : coefT T v (recW v u k).length d = borrowAt T v u k d := by
    rw [recW_length, tripsW_length, coefT_at T v u k d (by unfold tripLen; omega), if_pos hk]
  have htop : (M.testBit (recW v u k).length).toNat = M / 2 ^ (recW v u k).length := by
    rw [Nat.toNat_testBit]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [pow_succ] at hM
    omega
  rw [hn1]
  unfold ampAt
  rw [phaseAt_mod]
  unfold phaseAt
  rw [Finset.sum_range_succ, htop, hc, pow_succ, pow_add]
  ring

theorem phase_readout (base stride W m : Nat) (f : Nat → Bool) :
    HoareXReadoutInstrument.phase base stride W m f =
      (-1 : ℂ) ^ (∑ b ∈ Finset.range W, (m.testBit b).toNat * (f (base + stride * b)).toNat) := by
  unfold HoareXReadoutInstrument.phase
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun b _ ↦ ?_)
  cases m.testBit b <;> cases f (base + stride * b) <;> simp

/-- A trip's readout reading extends the amplitude by the old residue's signs. -/
theorem amp_mx (T : Tables) (v : String → Nat) (u M d : Nat) (f : Nat → Bool)
    (hM : M < 2 ^ ((recW v u (v "W3b")).length + (v "ell" + 1)))
    (hf : ∀ b < v "ell" + 1, f (v "helpBase" + 1 + 3 * b) = (residue T v u d).testBit b) :
    ampAt T v (recW v u (v "W3b")).length (M % 2 ^ (recW v u (v "W3b")).length) d *
        mxPhi (v "helpBase" + 1) 3 (v "ell" + 1) (M / 2 ^ (recW v u (v "W3b")).length) f =
      ampAt T v (tripsW v (u + 1)).length M d := by
  have hn : (recW v u (v "W3b")).length = u * tripLen v + v "W3b" := by
    rw [recW_length, tripsW_length]
  have hterm : ∀ b ∈ Finset.range (v "ell" + 1),
      ((M / 2 ^ (recW v u (v "W3b")).length).testBit b).toNat *
          (f (v "helpBase" + 1 + 3 * b)).toNat =
        (M.testBit ((recW v u (v "W3b")).length + b)).toNat *
          coefT T v ((recW v u (v "W3b")).length + b) d := by
    intro b hb
    have hb' := Finset.mem_range.mp hb
    rw [Nat.testBit_div_two_pow, hf b hb', Nat.add_comm b, hn, Nat.add_assoc,
      coefT_at T v u (v "W3b" + b) d (by unfold tripLen; omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
  rw [tripsW_succ_length]
  unfold ampAt mxPhi
  rw [phaseAt_mod, phase_readout]
  unfold phaseAt
  rw [Finset.sum_range_add _ (recW v u (v "W3b")).length (v "ell" + 1),
    Finset.sum_congr rfl hterm, pow_add, pow_add]
  ring

/-- A branch invariant is kept when labels and amplitudes agree on its readings and members. -/
theorem BrInv.congr' {dim : Nat} {ι : Type} {W B : List Nat} {S : Finset ι}
    {amp amp' : Nat → ι → ℂ} {lab lab' : Nat → ι → Nat → Bool} {rho : DensityMat dim}
    (I : BrInv W B S amp lab rho) (hW : ∀ w ∈ W, w < dim)
    (ha : ∀ m < 2 ^ W.length, ∀ x ∈ S, amp m x = amp' m x)
    (hl : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ q, q < dim → lab m x q = lab' m x q) :
    BrInv W B S amp' lab' rho := by
  refine ⟨I.pos, I.cl, fun m hm ↦ ?_, fun m hm x hx ↦ ?_⟩
  · rw [I.br m hm]
    congr 1
    exact HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x hx ↦ ha m hm x hx)
      (fun x hx q hq ↦ hl m hm x hx q hq)
  · rw [← keyL_congr W _ _ (fun q hq ↦ hl m hm x hx q (hW q hq))]
    exact I.key m hm x hx

#verify_clean tripsW_length
#verify_clean tripsW_succ_length
#verify_clean phaseAt_mod
#verify_clean coefT_at
#verify_clean amp_step
#verify_clean phase_readout
#verify_clean amp_mx
#verify_clean BrInv.congr'

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
