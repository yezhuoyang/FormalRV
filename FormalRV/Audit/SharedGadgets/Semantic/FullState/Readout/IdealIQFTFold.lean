import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTRead

/-!
# The ideal IQFT as a fold of read rows

This module proves, in namespace `IQFT`, that chaining IQFT read rows builds the Fourier transform
of a register one window at a time, from the rows alone. Each read's row says only that it maps the
word `u` to `iqrOut u`; the step is the phase identity `ladder_phase`, built from the bit-reversal
split `revN_add` and the phase rescaling `ph_scale`. `ladder_fold` shows that a ladder of read rows
is the Fourier transform of its register, and `iqft_fold` that reads `0 … K-1` and `K … M-1` build
the low and high registers of the two-register transform `iqftState`.
-/

set_option autoImplicit false

/-! ## The IQFT as a fold of read rows

Each read's row says only that it maps the word `u` to `iqrOut u`. Chained, the reads of one
ladder build the Fourier transform of a register one window at a time. `ladder_fold` proves
this from the rows alone. The step is the phase identity `ladder_phase`: bit reversal of a
concatenation splits (`revN_add`), and a phase over `2^(m+k)` of a multiple of `2^k` is a phase
over `2^m` (`ph_scale`). -/

namespace FormalRV.Audit.SharedGadgets.IQFT

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QftInv
open FormalRV.Audit.SharedGadgets.SemanticProof (iqrFloor iqrDepth)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### Bit reversal and phases -/

theorem revN_congr : ∀ (n v v' : Nat), (∀ k, k < n → v.testBit k = v'.testBit k) →
    revN n v = revN n v'
  | 0, _, _, _ => rfl
  | n + 1, v, v', h => by
    rw [revN_succ, revN_succ, revN_congr n v v' (fun k hk ↦ h k (by omega)), h n (by omega)]

/-- reversing `a + b` bits: the low `a` bits go to the top -/
theorem revN_add (a v : Nat) : ∀ b, revN (a + b) v = 2 ^ b * revN a v + revN b (v >>> a)
  | 0 => by simp [show revN 0 (v >>> a) = 0 from rfl]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from rfl, revN_succ, revN_add a v b, revN_succ,
      Nat.testBit_shiftRight, pow_succ]
    ring

/-- a phase over `2^(m+k)` of a multiple of `2^k` is a phase over `2^m` -/
theorem ph_scale (a m : Nat) : ∀ k, ph (2 ^ k * a) (m + k) = ph a m
  | 0 => by simp
  | k + 1 => by
    rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring, show m + (k + 1) = (m + k) + 1 from rfl,
      ph_double, ph_scale a m k]

/-- the ladder's phase step -/
theorem ladder_phase (A w Y y R rA : Nat) :
    ph (Y * rA) A * ph ((Y + 2 ^ A * y) * R) (A + w)
      = ph ((Y + 2 ^ A * y) * (2 ^ w * rA + R)) (A + w) := by
  rw [show (Y + 2 ^ A * y) * (2 ^ w * rA + R)
      = (Y + 2 ^ A * y) * R + 2 ^ w * (Y * rA + 2 ^ A * (y * rA)) by ring,
    ph_add, ph_scale, ph_shift]
  ring

/-- `Σ_{Y<A} Σ_{y<B} F(Y + A*y) = Σ_{t<A*B} F t` -/
theorem sum_split {M : Type*} [AddCommMonoid M] (A : Nat) (F : Nat → M) :
    ∀ B, ∑ Y ∈ Finset.range A, ∑ y ∈ Finset.range B, F (Y + A * y)
      = ∑ t ∈ Finset.range (A * B), F t
  | 0 => by simp
  | B + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, ← sum_split A F B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun Y _ ↦ ?_)
    rw [Finset.sum_range_succ]
    congr 2
    ring

/-! ### Chaining rows whose outputs are superpositions -/

/-- GE2021's `PairAction.seqSum`, with a coefficient that depends on the word and the branch -/
theorem PairAction.seqSumF {dim : Nat} {C₁ C₂ : BaseCom dim} {inp₁ : Nat → Nat}
    {out₂ : Nat → Vec dim} (M : Nat) (s : Nat → Nat → ℂ) (g : Nat → Nat → Nat)
    (h₁ : PairAction C₁ inp₁ (fun z ↦ ∑ e ∈ Finset.range M, s z e • word dim (g z e)))
    (h₂ : PairAction C₂ id out₂) (hg : ∀ z e, z < 2 ^ dim → e < M → g z e < 2 ^ dim) :
    PairAction (Com.useq C₁ C₂) inp₁ (fun z ↦ ∑ e ∈ Finset.range M, s z e • out₂ (g z e)) := by
  have expand : ∀ (u v : Nat → Vec dim) (a b : Nat → ℂ),
      (∑ e ∈ Finset.range M, a e • u e) * (∑ e ∈ Finset.range M, b e • v e)ᴴ
        = ∑ e ∈ Finset.range M, ∑ e' ∈ Finset.range M, (a e * star (b e')) • (u e * (v e')ᴴ) := by
    intro u v a b
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun e _ ↦ ?_)
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun e' _ ↦ ?_)
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  intro z z' hz hz'
  show c_eval C₂ (c_eval C₁ _) = _
  rw [h₁ z z' hz hz', expand, expand, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun e he ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun e' he' ↦ ?_)
  rw [c_eval_smul]
  congr 1
  exact h₂ _ _ (hg z e hz (Finset.mem_range.mp he)) (hg z' e' hz' (Finset.mem_range.mp he'))

/-! ### One ladder -/

/-- read `i` of a ladder at base `b0`: window `i` joins the transformed register -/
noncomputable def ladOut (dim b0 w i u : Nat) : Vec dim :=
  ∑ y ∈ Finset.range (2 ^ w),
    ((Real.sqrt 2 / 2 : ℂ) ^ w
      * ph ((getRegN u b0 (i * w) + 2 ^ (i * w) * y) * revN w (getRegN u (b0 + i * w) w))
          (i * w + w))
      • word dim (setRegN u b0 (i * w + w) (getRegN u b0 (i * w) + 2 ^ (i * w) * y))

/-- the ladder after `n` reads: the first `n` windows transformed -/
noncomputable def ladState (dim b0 w n z : Nat) : Vec dim :=
  ∑ Y ∈ Finset.range (2 ^ (n * w)),
    ((Real.sqrt 2 / 2 : ℂ) ^ (n * w) * ph (Y * revN (n * w) (getRegN z b0 (n * w))) (n * w))
      • word dim (setRegN z b0 (n * w) Y)

theorem ladState_zero (dim b0 w z : Nat) : ladState dim b0 w 0 z = word dim z := by
  simp only [ladState, Nat.zero_mul, pow_zero, Finset.sum_range_one, Nat.zero_mul, one_mul,
    show revN 0 (getRegN z b0 0) = 0 from rfl, Nat.mul_zero, ph_zero, one_smul]
  rw [setRegN_eq_self (by rw [pow_zero, Nat.mod_one]; exact Nat.mod_one _)]

theorem ladder_step (dim b0 w N z : Nat) :
    ∑ Y ∈ Finset.range (2 ^ (N * w)),
      ((Real.sqrt 2 / 2 : ℂ) ^ (N * w) * ph (Y * revN (N * w) (getRegN z b0 (N * w))) (N * w))
        • ladOut dim b0 w N (setRegN z b0 (N * w) Y)
      = ladState dim b0 w (N + 1) z := by
  have hNw : (N + 1) * w = N * w + w := Nat.succ_mul N w
  have hrev : revN (N * w + w) (getRegN z b0 (N * w + w))
      = 2 ^ w * revN (N * w) (getRegN z b0 (N * w)) + revN w (getRegN z (b0 + N * w) w) := by
    rw [revN_add, revN_congr (N * w) _ (getRegN z b0 (N * w)) (fun k hk ↦ by
        rw [testBit_getRegN, testBit_getRegN]; simp [hk, show k < N * w + w by omega]),
      revN_congr w _ (getRegN z (b0 + N * w) w) (fun k hk ↦ by
        rw [Nat.testBit_shiftRight, testBit_getRegN, testBit_getRegN]
        simp [hk, Nat.add_assoc])]
  rw [ladState, hNw, pow_add, ← sum_split (2 ^ (N * w)) _ (2 ^ w)]
  refine Finset.sum_congr rfl (fun Y hY ↦ ?_)
  have hY := Finset.mem_range.mp hY
  have hx : getRegN (setRegN z b0 (N * w) Y) b0 (N * w) = Y := by
    rw [getRegN_setRegN_same, Nat.mod_eq_of_lt hY]
  have hzc : getRegN (setRegN z b0 (N * w) Y) (b0 + N * w) w = getRegN z (b0 + N * w) w :=
    getRegN_setRegN_off (Or.inr le_rfl)
  rw [ladOut, hx, hzc, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [smul_smul, setRegN_setRegN_sub (by omega), hrev]
  congr 1
  rw [show (Real.sqrt 2 / 2 : ℂ) ^ (N * w) * ph (Y * revN (N * w) (getRegN z b0 (N * w))) (N * w)
        * ((Real.sqrt 2 / 2 : ℂ) ^ w * ph ((Y + 2 ^ (N * w) * y)
          * revN w (getRegN z (b0 + N * w) w)) (N * w + w))
      = (Real.sqrt 2 / 2 : ℂ) ^ (N * w) * (Real.sqrt 2 / 2 : ℂ) ^ w
        * (ph (Y * revN (N * w) (getRegN z b0 (N * w))) (N * w)
          * ph ((Y + 2 ^ (N * w) * y) * revN w (getRegN z (b0 + N * w) w)) (N * w + w)) by ring,
    ladder_phase, ← pow_add]

/-- **A ladder of read rows is the Fourier transform of its register.** -/
theorem ladder_fold {dim b0 w : Nat} (C : Nat → BaseCom dim) :
    ∀ N, (∀ i, i < N → PairAction (C i) id (ladOut dim b0 w i)) → b0 + N * w ≤ dim →
      PairAction ((List.range N).foldl (fun acc i ↦ Com.useq acc (C i)) Com.cskip) id
        (ladState dim b0 w N)
  | 0, _, _ => (PairAction.skip dim).congr (fun z _ ↦ (ladState_zero dim b0 w z).symm)
  | N + 1, hC, hfit => by
    have hNw : (N + 1) * w = N * w + w := Nat.succ_mul N w
    have ih := ladder_fold C N (fun i hi ↦ hC i (by omega)) (by rw [hNw] at hfit; omega)
    have step := PairAction.seqSumF (2 ^ (N * w))
      (fun z Y ↦ (Real.sqrt 2 / 2 : ℂ) ^ (N * w)
        * ph (Y * revN (N * w) (getRegN z b0 (N * w))) (N * w))
      (fun z Y ↦ setRegN z b0 (N * w) Y) ih (hC N (by omega))
      (fun z Y hz _ ↦ setRegN_lt hz (by rw [hNw] at hfit; omega))
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact step.congr (fun z _ ↦ ladder_step dim b0 w N z)

/-! ### The whole IQFT: two ladders -/

/-- a read whose floor is `L` and whose depth is `i` windows is read `i` of the ladder at `E + L` -/
theorem iqrOut_eq_ladOut (dim E m w nA L i : Nat) (hL : iqrFloor w m nA = L)
    (hD : m * w = L + i * w) (u : Nat) :
    iqrOut dim E m w nA u = ladOut dim (E + L) w i u := by
  have hd : iqrDepth w m nA = i * w := by simp only [iqrDepth, hL]; omega
  unfold iqrOut ladOut
  rw [hL, hd, show E + m * w = E + L + i * w by omega]

theorem floor_low {w m K : Nat} (hm : m < K) (hw : 0 < w) : iqrFloor w m (K * w) = 0 := by
  have : m * w < K * w := Nat.mul_lt_mul_of_pos_right hm hw
  simp only [iqrFloor, Nat.div_eq_of_lt this, Nat.zero_mul]

theorem floor_high {w K i K' : Nat} (hi : i < K') (hB : K' * w ≤ K * w) (hw : 0 < w) :
    iqrFloor w (K + i) (K * w) = K * w := by
  have hiw : i * w < K * w := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hw) hB
  have hK : 0 < K * w := lt_of_le_of_lt (Nat.zero_le _) hiw
  simp only [iqrFloor, show (K + i) * w = i * w + K * w by ring, Nat.add_div_right _ hK,
    Nat.div_eq_of_lt hiw, Nat.zero_add, Nat.one_mul]

/-- the IQFT's output column on the word `z`: both registers transformed -/
noncomputable def iqftState (dim E w nA M z : Nat) : Vec dim :=
  ∑ v ∈ Finset.range (2 ^ (M * w)),
    ((Real.sqrt 2 / 2 : ℂ) ^ (M * w)
      * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
        * ph (v / 2 ^ nA * revN (M * w - nA) (getRegN z (E + nA) (M * w - nA))) (M * w - nA)))
      • word dim (setRegN z E (M * w) v)

theorem c_eval_foldl_useq {dim : Nat} (C : Nat → BaseCom dim) :
    ∀ (l : List Nat) (A : BaseCom dim) (ρ : DensityMat dim),
      c_eval (l.foldl (fun acc i ↦ Com.useq acc (C i)) A) ρ
        = c_eval (l.foldl (fun acc i ↦ Com.useq acc (C i)) Com.cskip) (c_eval A ρ)
  | [], _, _ => rfl
  | i :: l, A, ρ => by
    simp only [List.foldl_cons]
    rw [c_eval_foldl_useq C l (Com.useq A (C i)), c_eval_foldl_useq C l (Com.useq Com.cskip (C i))]
    rfl

theorem PairAction.of_ceval {dim : Nat} {C C' : BaseCom dim} {inp : Nat → Nat}
    {out : Nat → Vec dim} (h : ∀ ρ, c_eval C ρ = c_eval C' ρ) (h' : PairAction C' inp out) :
    PairAction C inp out := fun z z' hz hz' ↦ (h _).trans (h' z z' hz hz')

theorem iqft_combine (dim E w K K' z : Nat) :
    ∑ a ∈ Finset.range (2 ^ (K * w)),
      ((Real.sqrt 2 / 2 : ℂ) ^ (K * w) * ph (a * revN (K * w) (getRegN z E (K * w))) (K * w))
        • ladState dim (E + K * w) w K' (setRegN z E (K * w) a)
      = iqftState dim E w (K * w) (K + K') z := by
  have hM : (K + K') * w - K * w = K' * w := by rw [Nat.add_mul]; omega
  rw [iqftState, hM, show (K + K') * w = K * w + K' * w by ring, pow_add,
    ← sum_split (2 ^ (K * w)) _ (2 ^ (K' * w))]
  refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  have ha := Finset.mem_range.mp ha
  rw [ladState, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b hb ↦ ?_)
  have hb := Finset.mem_range.mp hb
  have hoff : getRegN (setRegN z E (K * w) a) (E + K * w) (K' * w)
      = getRegN z (E + K * w) (K' * w) := getRegN_setRegN_off (Or.inr le_rfl)
  have hmod : (a + 2 ^ (K * w) * b) % 2 ^ (K * w) = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + 2 ^ (K * w) * b) / 2 ^ (K * w) = b := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hoff, smul_smul, setRegN_append, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hmod, hdiv,
    show a + b * 2 ^ (K * w) = a + 2 ^ (K * w) * b by ring, pow_add]
  congr 1
  ring

/-- **A fold of IQFT read rows is the two-register Fourier transform.** Reads `0 … K-1`
build the low register, reads `K … M-1` the high one. -/
theorem iqft_fold {dim E w K M : Nat} (C : Nat → BaseCom dim) (hw : 0 < w) (hKM : K ≤ M)
    (hB : (M - K) * w ≤ K * w) (hfit : E + M * w ≤ dim)
    (hC : ∀ m, m < M → PairAction (C m) id (iqrOut dim E m w (K * w))) :
    PairAction ((List.range M).foldl (fun acc m ↦ Com.useq acc (C m)) Com.cskip) id
      (iqftState dim E w (K * w) M) := by
  obtain ⟨K', rfl⟩ : ∃ K', M = K + K' := ⟨M - K, by omega⟩
  have hK' : K + K' - K = K' := by omega
  rw [hK'] at hB
  have hA := ladder_fold (b0 := E + 0) (w := w) C K (fun m hm ↦ by
      have := hC m (by omega)
      rwa [show iqrOut dim E m w (K * w) = ladOut dim (E + 0) w m from
        funext (iqrOut_eq_ladOut dim E m w (K * w) 0 m (floor_low hm hw) (by ring))] at this)
    (by rw [Nat.add_mul] at hfit; omega)
  have hBf := ladder_fold (b0 := E + K * w) (w := w) (fun i ↦ C (K + i)) K' (fun i hi ↦ by
      have := hC (K + i) (by omega)
      rwa [show iqrOut dim E (K + i) w (K * w) = ladOut dim (E + K * w) w i from
        funext (iqrOut_eq_ladOut dim E (K + i) w (K * w) (K * w) i (floor_high hi hB hw)
          (by ring))] at this)
    (by rw [Nat.add_mul] at hfit; omega)
  simp only [Nat.add_zero] at hA
  have hseq := PairAction.seqSumF (2 ^ (K * w))
    (fun z a ↦ (Real.sqrt 2 / 2 : ℂ) ^ (K * w)
      * ph (a * revN (K * w) (getRegN z E (K * w))) (K * w))
    (fun z a ↦ setRegN z E (K * w) a) hA hBf
    (fun z a hz _ ↦ setRegN_lt hz (by rw [Nat.add_mul] at hfit; omega))
  refine PairAction.of_ceval (fun ρ ↦ ?_) (hseq.congr (fun z _ ↦ iqft_combine dim E w K K' z))
  rw [List.range_add, List.foldl_append, List.foldl_map]
  exact c_eval_foldl_useq (fun i ↦ C (K + i)) (List.range K') _ ρ

#verify_clean revN_add
#verify_clean ph_scale
#verify_clean ladder_phase
#verify_clean sum_split
#verify_clean PairAction.seqSumF
#verify_clean ladder_step
#verify_clean ladder_fold
#verify_clean iqft_combine
#verify_clean iqft_fold

end FormalRV.Audit.SharedGadgets.IQFT
