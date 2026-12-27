import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Norm
import FormalRV.Core.UnitarySem.WirePermutation

/-!
# The blocks of a window that reads the exponent wires as controls

`blk_loop` and `blk_readout` take, for every Kraus operator `K` of a window, blocks with
`K · blkVec a r u = blkVec a r (Λ a u)`.  Here the blocks are constructed (`blkBlock`, the
amplitudes of `K · blkVec a 0 u` on the words of the exponent value `a`) and the equation is
proved from two properties of `K` (`blk_of_controls`):

* it commutes with every single-wire operator on the readout's records (`PadComm`: every Kraus
  operator of a command that avoids them, `KrausForm.krausList_padComm`);
* it commutes with the basis projectors of the exponent wires: the window reads them as controls.

The first gives the independence of the records (`recFlip`: the records' word is set by flips that
`K` commutes with) and, with the second, that `K` keeps the exponent value and the records
(`wordAmp_sector`).  The blocks are linear (`blkBlock_linear`).

`vec_expand`: a vector is the sum of its amplitudes on the words (`wordAmp`).

`ReadsAsControl q C`: every Kraus operator of the command commutes with the basis projectors of
the wire `q`.  It holds of a command that avoids `q`, and is kept by sequencing and by any
measurement (`of_avoids`, `useq`, `meas`); a gate layer has it when its matrix commutes with the
projectors (`embedU`).  `blk_hyp_of_controls`: the loop's block hypothesis for windows that avoid
the readout's records and read the exponent wires as controls.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.Semiclassical

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (PadComm ComAvoids krausList krausList_padComm)
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.QParamSpec.QftInv (revN_lt revN_revN bnat tb_band)
open GEWordContract (Vec word)
open Matrix

/-! ## Amplitudes on words -/

/-- The entry of a vector at a basis index. -/
noncomputable def vecAt {dim : Nat} (V : Vec dim) (k : Nat) : ℂ :=
  if h : k < 2 ^ dim then V ⟨k, h⟩ 0 else 0

/-- The amplitude of a vector on the word `x`. -/
noncomputable def wordAmp {dim : Nat} (V : Vec dim) (x : Nat) : ℂ := vecAt V (revN dim x)

/-- A word is the basis vector at its reversed index. -/
theorem word_eq_basis (dim x : Nat) : word dim x = basis_vector (2 ^ dim) (revN dim x) := by
  have h : revN dim x = funbool_to_nat dim (fun j ↦ Nat.testBit x j) := by
    rw [show revN dim x = FormalRV.QParamSpec.CorpusShor.revBitsN dim dim x from rfl,
      FormalRV.QParamSpec.CorpusShor.revBitsN_eq_fb dim x dim (le_refl dim)]
    simp
  rw [h]
  rfl

theorem vecAt_sum_smul {dim : Nat} {ι : Type} (s : Finset ι) (c : ι → ℂ) (V : ι → Vec dim)
    (k : Nat) : vecAt (∑ i ∈ s, c i • V i) k = ∑ i ∈ s, c i * vecAt (V i) k := by
  unfold vecAt
  by_cases h : k < 2 ^ dim
  · simp only [dite_eq_left h, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [dite_eq_right h, mul_zero, Finset.sum_const_zero]

theorem wordAmp_sum_smul {dim : Nat} {ι : Type} (s : Finset ι) (c : ι → ℂ) (V : ι → Vec dim)
    (x : Nat) : wordAmp (∑ i ∈ s, c i • V i) x = ∑ i ∈ s, c i * wordAmp (V i) x :=
  vecAt_sum_smul s c V _

theorem wordAmp_word {dim x y : Nat} (hx : x < 2 ^ dim) (hy : y < 2 ^ dim) :
    wordAmp (word dim y) x = if x = y then 1 else 0 := by
  unfold wordAmp vecAt
  rw [dite_eq_left (revN_lt dim x), word_eq_basis, basis_vector_apply]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    apply h
    have := congrArg (revN dim) h'
    rwa [revN_revN dim x hx, revN_revN dim y hy] at this

/-- **A vector is the sum of its amplitudes on the words.** -/
theorem vec_expand {dim : Nat} (V : Vec dim) :
    V = ∑ x ∈ Finset.range (2 ^ dim), wordAmp V x • word dim x := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, word_eq_basis, basis_vector_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [sum_range_rev dim]
  have hterm : ∀ a ∈ Finset.range (2 ^ dim),
      (if i.val = revN dim (revN dim a) then wordAmp V (revN dim a) else 0) =
        if i.val = a then vecAt V a else 0 := by
    intro a ha
    unfold wordAmp
    rw [revN_revN dim a (Finset.mem_range.mp ha)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range (2 ^ dim)) i.val,
    ite_eq_left (Finset.mem_range.mpr i.isLt)]
  unfold vecAt
  rw [dite_eq_left i.isLt]

/-- **The amplitudes of a projected vector**: those of the words with the projected bit. -/
theorem wordAmp_proj {dim q : Nat} (hq : q < dim) (b : Bool) (V : Vec dim) {x : Nat}
    (hx : x < 2 ^ dim) :
    wordAmp (BaseUCom.proj q dim b * V) x = if x.testBit q = b then wordAmp V x else 0 := by
  conv_lhs => rw [vec_expand V]
  rw [Matrix.mul_sum]
  have hterm : ∀ y ∈ Finset.range (2 ^ dim),
      BaseUCom.proj q dim b * (wordAmp V y • word dim y) =
        (wordAmp V y * if y.testBit q = b then (1 : ℂ) else 0) • word dim y := by
    intro y _
    rw [Matrix.mul_smul, show word dim y = f_to_vec dim (Nat.testBit y) from rfl,
      f_to_vec_proj dim q hq b, smul_smul]
  rw [Finset.sum_congr rfl hterm, wordAmp_sum_smul]
  have h2 : ∀ y ∈ Finset.range (2 ^ dim),
      (wordAmp V y * if y.testBit q = b then (1 : ℂ) else 0) * wordAmp (word dim y) x =
        if x = y then (wordAmp V y * if y.testBit q = b then (1 : ℂ) else 0) else 0 := by
    intro y hy
    rw [wordAmp_word hx (Finset.mem_range.mp hy)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq (Finset.range (2 ^ dim)) x,
    ite_eq_left (Finset.mem_range.mpr hx)]
  split_ifs <;> simp

/-- **An operator that commutes with a projector keeps its range.** -/
theorem wordAmp_sector {dim q : Nat} (hq : q < dim) (b : Bool) (K : Square dim)
    (hK : K * BaseUCom.proj q dim b = BaseUCom.proj q dim b * K) (V : Vec dim)
    (hV : BaseUCom.proj q dim b * V = V) {x : Nat} (hx : x < 2 ^ dim) (hbit : x.testBit q ≠ b) :
    wordAmp (K * V) x = 0 := by
  have h : K * V = BaseUCom.proj q dim b * (K * V) := by
    conv_lhs => rw [← hV]
    rw [← Matrix.mul_assoc, hK, Matrix.mul_assoc]
  rw [h, wordAmp_proj hq b _ hx, ite_eq_right hbit]

/-! ## The records' flips -/

/-- The flips that write the first `j` bits of the record word `r`. -/
noncomputable def recFlip (dim R0 r : Nat) : Nat → Square dim
  | 0 => 1
  | j + 1 => (if r.testBit j then pad_u dim (R0 + j) σx else 1) * recFlip dim R0 r j

theorem recFlip_comm {dim R0 nE : Nat} (K : Square dim)
    (hrec : ∀ q, R0 ≤ q → q < R0 + nE → PadComm dim q K) (r : Nat) :
    ∀ j ≤ nE, K * recFlip dim R0 r j = recFlip dim R0 r j * K
  | 0, _ => by simp [recFlip]
  | j + 1, hj => by
      have ih := recFlip_comm K hrec r j (by omega)
      unfold recFlip
      by_cases hb : r.testBit j
      · rw [ite_eq_left hb, ← Matrix.mul_assoc, hrec (R0 + j) (by omega) (by omega) σx,
          Matrix.mul_assoc, ih, Matrix.mul_assoc]
      · rw [ite_eq_right hb, Matrix.one_mul]
        exact ih

section Blocks

variable {dim xw wE R0 nE : Nat}

/-- Setting the exponent wires and the records forgets what they held. -/
theorem blkWord_blkWord (a r a' r' z : Nat) :
    blkWord xw wE R0 nE a r (blkWord xw wE R0 nE a' r' z) = blkWord xw wE R0 nE a r z := by
  refine Nat.eq_of_testBit_eq fun q ↦ ?_
  simp only [blkWord_bit]
  split_ifs <;> rfl

/-- **The flips write the record word.** -/
theorem recFlip_word (hfit : R0 + nE ≤ dim) (a r z : Nat) :
    ∀ j ≤ nE, recFlip dim R0 r j * word dim (blkWord xw wE R0 nE a 0 z) =
      word dim (blkWord xw wE R0 nE a (r % 2 ^ j) z)
  | 0, _ => by simp [recFlip, Nat.mod_one]
  | j + 1, hj => by
      have ih := recFlip_word hfit a r z j (by omega)
      unfold recFlip
      rw [Matrix.mul_assoc, ih, FormalRV.Arithmetic.nat_mod_two_pow_succ_eq r j]
      by_cases hb : r.testBit j
      · rw [ite_eq_left hb, hb, show word dim (blkWord xw wE R0 nE a (r % 2 ^ j) z) =
          f_to_vec dim (Nat.testBit (blkWord xw wE R0 nE a (r % 2 ^ j) z)) from rfl,
          pad_u_f_to_vec dim (R0 + j) (by omega)]
        have hbit : (blkWord xw wE R0 nE a (r % 2 ^ j) z).testBit (R0 + j) = false := by
          rw [blkWord_bit, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
            Nat.testBit_mod_two_pow]
          simp
        simp only [hbit]
        have h0 : σx 0 ⟨0, by omega⟩ = 0 := by simp [σx]
        have h1 : σx 1 ⟨0, by omega⟩ = 1 := by simp [σx]
        simp only [Bool.false_eq_true, ite_false, h0, h1, zero_smul, one_smul, zero_add]
        show _ = f_to_vec dim (Nat.testBit (blkWord xw wE R0 nE a (r % 2 ^ j + 2 ^ j * bnat true) z))
        apply f_to_vec_congr
        intro q _
        have hlt : r % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
        by_cases hq : q = R0 + j
        · subst hq
          rw [update_eq, blkWord_bit, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
            tb_band _ _ j j hlt, ite_eq_right (by omega), Nat.sub_self]
          rfl
        · rw [update_neq _ _ _ _ hq, blkWord_bit, blkWord_bit]
          by_cases hR : R0 ≤ q ∧ q < R0 + nE
          · rw [ite_eq_left hR, ite_eq_left hR, tb_band _ _ j _ hlt]
            by_cases hqj : q - R0 < j
            · rw [ite_eq_left hqj]
            · rw [ite_eq_right hqj, Nat.testBit_mod_two_pow]
              have h1 : (bnat true).testBit (q - R0 - j) = false := by
                show (1 : Nat).testBit (q - R0 - j) = false
                exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))
              rw [h1]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              left; omega
          · rw [ite_eq_right hR, ite_eq_right hR]
      · have hb' : r.testBit j = false := by simpa using! hb
        rw [ite_eq_right hb, hb', Matrix.one_mul]
        simp [bnat]

/-- The branch of the records `r` is the flipped branch of clear records. -/
theorem recFlip_blkVec (hfit : R0 + nE ≤ dim) (a r : Nat) (hr : r < 2 ^ nE) (u : Nat → ℂ) :
    recFlip dim R0 r nE * blkVec dim xw wE R0 nE a 0 u = blkVec dim xw wE R0 nE a r u := by
  unfold blkVec
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_smul, recFlip_word hfit a r z nE (le_refl nE), Nat.mod_eq_of_lt hr]

/-- The block of the operator `K` on the exponent value `a`: the amplitudes of
`K · blkVec a 0 u` on the words of `a`. -/
noncomputable def blkBlock (dim xw wE R0 nE : Nat) (K : Square dim) (a : Nat) (u : Nat → ℂ) :
    Nat → ℂ :=
  fun c ↦ if blkWord xw wE R0 nE 0 0 c = c then
    wordAmp (K * blkVec dim xw wE R0 nE a 0 u) (blkWord xw wE R0 nE a 0 c) else 0

/-- A branch is linear in its amplitudes. -/
theorem blkVec_sum (a r : Nat) (s : Finset Nat) (k : Nat → ℂ) (f : Nat → Nat → ℂ) :
    blkVec dim xw wE R0 nE a r (fun z ↦ ∑ e ∈ s, k e * f e z) =
      ∑ e ∈ s, k e • blkVec dim xw wE R0 nE a r (f e) := by
  unfold blkVec
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- **The blocks are linear.** -/
theorem blkBlock_linear (K : Square dim) (a : Nat) :
    BlkLinear (blkBlock dim xw wE R0 nE K a) := by
  intro s k f
  funext c
  unfold blkBlock
  by_cases hc : blkWord xw wE R0 nE 0 0 c = c
  · simp only [ite_eq_left hc]
    rw [blkVec_sum, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
    rw [wordAmp_sum_smul]
  · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero]

/-- A branch lies in the range of the projector of each of its exponent and record bits. -/
theorem blkVec_proj (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (a r : Nat) (u : Nat → ℂ)
    (q : Nat) (hq : (xw ≤ q ∧ q < xw + wE) ∨ (R0 ≤ q ∧ q < R0 + nE)) :
    BaseUCom.proj q dim ((blkWord xw wE R0 nE a r 0).testBit q) * blkVec dim xw wE R0 nE a r u =
      blkVec dim xw wE R0 nE a r u := by
  unfold blkVec
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_smul, show word dim (blkWord xw wE R0 nE a r z) =
    f_to_vec dim (Nat.testBit (blkWord xw wE R0 nE a r z)) from rfl,
    f_to_vec_proj_eq dim q (by omega)]
  simp only [blkWord_bit]
  rcases hq with hq | hq
  · by_cases hR : R0 ≤ q ∧ q < R0 + nE
    · rw [ite_eq_left hR, ite_eq_left hR]
    · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_left hq, ite_eq_left hq]

/-- **The block equation on clear records.** -/
theorem blk_block_zero (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (K : Square dim)
    (hproj : ∀ q, (xw ≤ q ∧ q < xw + wE) ∨ (R0 ≤ q ∧ q < R0 + nE) → ∀ b,
      K * BaseUCom.proj q dim b = BaseUCom.proj q dim b * K) (a : Nat) (u : Nat → ℂ) :
    K * blkVec dim xw wE R0 nE a 0 u =
      blkVec dim xw wE R0 nE a 0 (blkBlock dim xw wE R0 nE K a u) := by
  obtain ⟨V, hV⟩ : ∃ V, V = K * blkVec dim xw wE R0 nE a 0 u := ⟨_, rfl⟩
  -- the amplitudes of `V` live on the words of the exponent value `a` and clear records
  have hsec : ∀ x, x < 2 ^ dim → wordAmp V x ≠ 0 → blkWord xw wE R0 nE a 0 x = x := by
    intro x hx' hne
    by_contra hx2
    obtain ⟨q, hq⟩ : ∃ q, (blkWord xw wE R0 nE a 0 x).testBit q ≠ x.testBit q := by
      by_contra hall
      exact hx2 (Nat.eq_of_testBit_eq fun q ↦ by
        by_contra hq
        exact hall ⟨q, hq⟩)
    have hqr : (xw ≤ q ∧ q < xw + wE) ∨ (R0 ≤ q ∧ q < R0 + nE) := by
      by_contra hno
      apply hq
      rw [blkWord_bit, ite_eq_right (fun h ↦ hno (Or.inr h)), ite_eq_right (fun h ↦ hno (Or.inl h))]
    have hbit : x.testBit q ≠ (blkWord xw wE R0 nE a 0 0).testBit q := by
      intro h
      apply hq
      rw [h]
      simp only [blkWord_bit]
      rcases hqr with h' | h'
      · by_cases hR : R0 ≤ q ∧ q < R0 + nE
        · rw [ite_eq_left hR, ite_eq_left hR]
        · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_left h', ite_eq_left h']
      · rw [ite_eq_left h', ite_eq_left h']
    apply hne
    rw [hV]
    exact wordAmp_sector (by omega) _ K (hproj q hqr _) _ (blkVec_proj hx hfit a 0 u q hqr) hx' hbit
  rw [← hV]
  conv_lhs => rw [vec_expand V]
  unfold blkVec
  -- both sums run over the words they carry
  rw [← Finset.sum_filter_of_ne (p := fun x ↦ blkWord xw wE R0 nE a 0 x = x) (fun x hx' hne ↦
      hsec x (Finset.mem_range.mp hx') (fun h0 ↦ hne (by rw [h0, zero_smul]))),
    ← Finset.sum_filter_of_ne (p := fun c ↦ blkWord xw wE R0 nE 0 0 c = c)
      (f := fun c ↦ blkBlock dim xw wE R0 nE K a u c • word dim (blkWord xw wE R0 nE a 0 c))
      (fun c _ hne ↦ by
        by_contra hc
        have hc' : ¬ blkWord xw wE R0 nE 0 0 c = c := hc
        apply hne
        show blkBlock dim xw wE R0 nE K a u c • word dim (blkWord xw wE R0 nE a 0 c) = 0
        unfold blkBlock
        rw [ite_eq_right hc', zero_smul])]
  refine Finset.sum_nbij' (fun x ↦ blkWord xw wE R0 nE 0 0 x) (fun c ↦ blkWord xw wE R0 nE a 0 c)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx'
    rw [Finset.mem_filter, Finset.mem_range] at hx' ⊢
    exact ⟨blkWord_lt hx hfit 0 0 hx'.1, blkWord_blkWord 0 0 0 0 x⟩
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc ⊢
    exact ⟨blkWord_lt hx hfit a 0 hc.1, blkWord_blkWord a 0 a 0 c⟩
  · intro x hx'
    rw [Finset.mem_filter] at hx'
    show blkWord xw wE R0 nE a 0 (blkWord xw wE R0 nE 0 0 x) = x
    rw [blkWord_blkWord, hx'.2]
  · intro c hc
    rw [Finset.mem_filter] at hc
    show blkWord xw wE R0 nE 0 0 (blkWord xw wE R0 nE a 0 c) = c
    rw [blkWord_blkWord, hc.2]
  · intro x hx'
    rw [Finset.mem_filter] at hx'
    show wordAmp V x • word dim x =
      blkBlock dim xw wE R0 nE K a u (blkWord xw wE R0 nE 0 0 x) •
        word dim (blkWord xw wE R0 nE a 0 (blkWord xw wE R0 nE 0 0 x))
    unfold blkBlock
    rw [ite_eq_left (blkWord_blkWord 0 0 0 0 x), blkWord_blkWord, hx'.2, hV]

/-- **The blocks of a window that reads the exponent wires as controls.**  An operator that
commutes with every single-wire operator on the readout's records and with the basis projectors
of the exponent wires acts on the exponent values by the blocks `blkBlock`, whatever the
records. -/
theorem blk_of_controls (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (K : Square dim)
    (hrec : ∀ q, R0 ≤ q → q < R0 + nE → PadComm dim q K)
    (hexp : ∀ q, xw ≤ q → q < xw + wE → ∀ b,
      K * BaseUCom.proj q dim b = BaseUCom.proj q dim b * K)
    (a r : Nat) (hr : r < 2 ^ nE) (u : Nat → ℂ) :
    K * blkVec dim xw wE R0 nE a r u =
      blkVec dim xw wE R0 nE a r (blkBlock dim xw wE R0 nE K a u) := by
  have hproj : ∀ q, (xw ≤ q ∧ q < xw + wE) ∨ (R0 ≤ q ∧ q < R0 + nE) → ∀ b,
      K * BaseUCom.proj q dim b = BaseUCom.proj q dim b * K := by
    intro q hq b
    rcases hq with hq | hq
    · exact hexp q hq.1 hq.2 b
    · exact hrec q hq.1 hq.2 (BaseUCom.bool_to_matrix b)
  rw [← recFlip_blkVec hfit a r hr u, ← Matrix.mul_assoc, recFlip_comm K hrec r nE (le_refl nE),
    Matrix.mul_assoc, blk_block_zero hx hfit K hproj a u, recFlip_blkVec hfit a r hr]

end Blocks

/-! ## Commands that read a wire as a control -/

/-- The command reads the wire `q` as a control: each of its Kraus operators commutes with the
basis projectors of `q`. -/
def ReadsAsControl {dim : Nat} (q : Nat) (C : BaseCom dim) : Prop :=
  ∀ K ∈ krausList C, ∀ b, K * BaseUCom.proj q dim b = BaseUCom.proj q dim b * K

namespace ReadsAsControl

variable {dim q : Nat}

/-- A command that avoids the wire reads it as a control. -/
theorem of_avoids {C : BaseCom dim} (h : ComAvoids q C) : ReadsAsControl q C :=
  fun K hK b ↦ krausList_padComm h K hK (BaseUCom.bool_to_matrix b)

theorem cskip : ReadsAsControl q (Com.cskip : BaseCom dim) := by
  intro K hK b
  simp only [krausList, List.mem_singleton] at hK
  rw [hK, Matrix.one_mul, Matrix.mul_one]

/-- A gate layer whose matrix commutes with the wire's projectors. -/
theorem embedU {u : BaseUCom dim}
    (hu : ∀ b, uc_eval u * BaseUCom.proj q dim b = BaseUCom.proj q dim b * uc_eval u) :
    ReadsAsControl q (Com.embedU u) := by
  intro K hK b
  simp only [krausList, List.mem_singleton] at hK
  rw [hK]
  exact hu b

theorem useq {C₁ C₂ : BaseCom dim} (h₁ : ReadsAsControl q C₁) (h₂ : ReadsAsControl q C₂) :
    ReadsAsControl q (Com.useq C₁ C₂) := by
  intro K hK b
  simp only [krausList, List.mem_flatMap, List.mem_map] at hK
  obtain ⟨K₂, hK₂, K₁, hK₁, rfl⟩ := hK
  rw [Matrix.mul_assoc, h₁ K₁ hK₁ b, ← Matrix.mul_assoc, h₂ K₂ hK₂ b, Matrix.mul_assoc]

/-- A measurement of any wire, the wire itself included, keeps the property. -/
theorem meas (n : Nat) {C₁ C₂ : BaseCom dim} (h₁ : ReadsAsControl q C₁)
    (h₂ : ReadsAsControl q C₂) : ReadsAsControl q (Com.meas n C₁ C₂) := by
  intro K hK b
  simp only [krausList, List.mem_append, List.mem_map] at hK
  rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
  · rw [Matrix.mul_assoc, FormalRV.QParamSpec.Hoare.proj_comm_proj dim n q true b,
      ← Matrix.mul_assoc, h₁ K' hK' b, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, FormalRV.QParamSpec.Hoare.proj_comm_proj dim n q false b,
      ← Matrix.mul_assoc, h₂ K' hK' b, Matrix.mul_assoc]

end ReadsAsControl

/-- The read positions grow with the windows. -/
theorem blkPos_le (wid : Nat → Nat) {k n : Nat} (h : k ≤ n) : blkPos wid k ≤ blkPos wid n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
      rcases Nat.lt_or_ge k (n + 1) with hk | hk
      · have := ih (by omega)
        simp only [blkPos]
        omega
      · rw [show k = n + 1 by omega]

/-- **The block hypothesis of the loop, for windows that avoid the readout's records and read
the exponent wires as controls.** -/
theorem blk_hyp_of_controls {dim xw wE R0 nE : Nat} (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (M : Nat → BaseCom dim) (wid : Nat → Nat) (n : Nat) (hpos : blkPos wid n ≤ nE)
    (hrec : ∀ k < n, ∀ q, R0 ≤ q → q < R0 + nE → ComAvoids q (M k))
    (hexp : ∀ k < n, ∀ q, xw ≤ q → q < xw + wE → ReadsAsControl q (M k)) :
    ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ r < 2 ^ blkPos wid k, ∀ u,
      K * blkVec dim xw wE R0 nE a r u =
        blkVec dim xw wE R0 nE a r (blkBlock dim xw wE R0 nE K a u) := by
  intro k hk K hK a _ r hr u
  have hle : blkPos wid k ≤ nE := (blkPos_le wid (Nat.le_of_lt hk)).trans hpos
  exact blk_of_controls hx hfit K
    (fun q h1 h2 ↦ krausList_padComm (hrec k hk q h1 h2) K hK)
    (fun q h1 h2 b ↦ hexp k hk q h1 h2 K hK b) a r
    (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hle)) u

#verify_clean ReadsAsControl.of_avoids
#verify_clean ReadsAsControl.useq
#verify_clean ReadsAsControl.meas
#verify_clean blk_hyp_of_controls
#verify_clean vec_expand
#verify_clean wordAmp_proj
#verify_clean wordAmp_sector
#verify_clean recFlip_comm
#verify_clean recFlip_word
#verify_clean blkBlock_linear
#verify_clean blk_block_zero
#verify_clean blk_of_controls

end FormalRV.Audit.Shared.Semiclassical
