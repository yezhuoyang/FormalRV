import FormalRV.Audit.IonQ.Semantic.Failure.GcdBad

/-!
# The recorded GCD's replays fail on few inputs

`QD`, `QM` (`WindowCount`) count the pairs `(u, v)`, `u ≠ 0`, on which the recorded division or
multiplication fails.  When the record of `u` is exact and generic (`RecGen`), the replay on `v`
fails at a first step whose registers are `c` times the record's, `c = v/u` for the division and
`v` for the multiplication: up to that step the replay is exact (`Run/GcdValue.divAB_zmod`,
`mulAB_zmod_le`; `divAB_state`, `mulAB_state`), and the step's failing registers (`GcdBad`) are,
as `c` ranges over the nonzero field, a residue in a window: at most `betaD`, `betaM` values of
`c` per step (`card_divBad`, `card_mulBad`).  So (`card_QD_le`, `card_QM_le`)

    QD ≤ p·RB + (p − 1)·(1 + (nS − 1)·betaD),   QM ≤ p·RB + (p − 1)·(1 + (nS − 1)·betaM),

with `nS = 3·gG` the record's steps and `RB` the inputs `u ≠ 0` whose record is not exact or not
generic.  `RB` is a property of the binary GCD of `p` and `u` alone: whether its record fits its
shrinking registers, does not wrap and ends at `(1, 1)` within `nS` steps, and no register is zero
modulo `p` where a step cannot represent it (`RecGen`).  It is not bounded here; the paper's
Monte Carlo fraction is its premise (`Secp.pf_rec_secp`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Run
open scoped Classical

/-- **A predicate of `c·γ` on the nonzero field**: as many `c` as values meeting it, when `γ` is
not zero or zero fails it. -/
theorem card_mul_val_le {p : Nat} [Fact p.Prime] (γ : ZMod p) (T : Nat → Prop)
    [DecidablePred T] (h0 : γ = 0 → ¬ T 0) :
    ((univ : Finset (ZMod p)).filter (fun c ↦ c ≠ 0 ∧ T (c * γ).val)).card ≤
      ((range p).filter T).card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases hγ : γ = 0
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ hc ↦ by
      rw [hγ, mul_zero, ZMod.val_zero] at hc
      exact h0 hγ hc.2)]
    exact Nat.zero_le _
  · refine card_le_card_of_injOn (fun c ↦ (c * γ).val) (fun c hc ↦ ?_) (fun a _ b _ hab ↦ ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨ZMod.val_lt _, hc.2⟩
    · exact mul_right_cancel₀ hγ (ZMod.val_injective _ hab)

variable {P : WinPar}

/-! ## The windows' counts -/

theorem card_topAll_nz (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (fun s ↦ s ≠ 0 ∧ topAll P.nb P.tau s = true)).card ≤
      2 * 2 ^ (P.nb - P.tau) := by
  have hc : ({0, 2 ^ P.tau - 1} : Finset Nat).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  refine (card_le_card (t := (range (2 ^ P.nb)).filter
    (fun s ↦ s / 2 ^ (P.nb - P.tau) % 2 ^ P.tau ∈ ({0, 2 ^ P.tau - 1} : Finset Nat)))
    fun s hs ↦ ?_).trans ((card_window_le P.nb (P.nb - P.tau) P.tau
      (by have := F.taun; omega) _).trans (Nat.mul_le_mul_right _ hc))
  simp only [mem_filter, mem_range] at hs ⊢
  exact ⟨by omega, top_of_topAll F.taun hs.2.2⟩

theorem card_bad3 (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (Bad3 P)).card ≤ P.K * 2 ^ (P.nb - P.kap) := by
  refine (card_le_of_inj_window (f := fun s ↦ s - 1) (M := P.nb) (m := P.kap)
    (B := Ico (2 ^ P.kap - P.K) (2 ^ P.kap)) F.kn (fun s hs ↦ ?_)
    (fun a ha b hb h ↦ ?_)).trans ?_
  · simp only [mem_filter, mem_range, mem_Ico, Bad3] at hs ⊢
    have hm := Nat.mod_lt (s - 1) (show 0 < 2 ^ P.kap by positivity)
    exact ⟨by omega, by omega, hm⟩
  · simp only [mem_coe, mem_filter, mem_range, Bad3] at ha hb
    have h' : a - 1 = b - 1 := h
    omega
  · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)

theorem card_oddLow (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (OddLow P)).card ≤ P.K * 2 ^ (P.nb - P.kap) := by
  refine (card_le_card (t := (range (2 ^ P.nb)).filter
    (fun s ↦ s / 2 ^ 0 % 2 ^ P.kap ∈ range P.K)) fun s hs ↦ ?_).trans
    ((card_window_le P.nb 0 P.kap (by have := F.kn; omega) _).trans (by rw [card_range]))
  simp only [mem_filter, mem_range, OddLow, pow_zero, Nat.div_one] at hs ⊢
  exact ⟨by omega, hs.2.2⟩

theorem card_high (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (fun s ↦ 2 ^ P.nb < s + 2 ^ (P.nb - P.del))).card ≤
      2 ^ (P.nb - P.del) := by
  have := F.hN
  refine (card_le_card (t := Ico (2 ^ P.nb + 1 - 2 ^ (P.nb - P.del)) (2 ^ P.nb + 1))
    fun s hs ↦ ?_).trans (by rw [Nat.card_Ico]; omega)
  simp only [mem_filter, mem_range, mem_Ico] at hs ⊢
  omega

theorem card_low (Q : Nat → Prop) [DecidablePred Q] :
    ((range (2 ^ P.nb - P.K)).filter (fun s ↦ s + 1 < 2 ^ (P.nb - P.del) ∧ Q s)).card ≤
      2 ^ (P.nb - P.del) :=
  (card_le_card (t := range (2 ^ (P.nb - P.del))) fun s hs ↦ by
    simp only [mem_filter, mem_range] at hs ⊢; omega).trans (card_range _).le

theorem card_topBad (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (TopBad P)).card ≤ 2 * 2 ^ (P.nb - P.tau) + P.K := by
  have h2 : ((range (2 ^ P.nb - P.K)).filter (fun s ↦ 1 ≤ s ∧ s < P.K)).card ≤ P.K :=
    (card_le_card (t := range P.K) fun s hs ↦ by
      simp only [mem_filter, mem_range] at hs ⊢; exact hs.2.2).trans (card_range _).le
  refine (card_le_card fun s hs ↦ ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_topAll_nz F) h2))
  simp only [mem_filter, mem_union, TopBad] at hs ⊢
  rcases hs with ⟨hs, h | h⟩
  · exact Or.inl ⟨hs, h⟩
  · exact Or.inr ⟨hs, h⟩

theorem card_not_double (F : GcdFacts P) :
    ((range (2 ^ P.nb - P.K)).filter (fun B ↦ ¬ DoubleExact P.nb P.kap P.K B)).card ≤
      betaA P := by
  have hn1 : 2 ^ P.nb = 2 * 2 ^ (P.nb - 1) := by
    rw [← pow_succ']; congr 1; have := F.n1; omega
  have h1 : ((range (2 ^ P.nb - P.K)).filter (fun B ↦ B < 2 ^ (P.nb - 1) ∧
      ¬ 2 * B < 2 ^ P.nb - P.K)).card ≤ P.K :=
    (card_le_card (t := Ico (2 ^ (P.nb - 1) - P.K) (2 ^ (P.nb - 1))) fun B hB ↦ by
      simp only [mem_filter, mem_range, mem_Ico] at hB ⊢; omega).trans
      (by rw [Nat.card_Ico]; omega)
  have h2 : ((range (2 ^ P.nb - P.K)).filter (fun B ↦ ¬ B < 2 ^ (P.nb - 1) ∧
      ¬ P.K + 2 * (B - 2 ^ (P.nb - 1)) % 2 ^ P.kap < 2 ^ P.kap)).card ≤
      P.K * 2 ^ (P.nb - P.kap) := by
    refine (card_le_of_inj_window (f := fun B ↦ 2 * (B - 2 ^ (P.nb - 1))) (M := P.nb)
      (m := P.kap) (B := Ico (2 ^ P.kap - P.K) (2 ^ P.kap)) F.kn (fun B hB ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico] at hB ⊢
      have hm := Nat.mod_lt (2 * (B - 2 ^ (P.nb - 1))) (show 0 < 2 ^ P.kap by positivity)
      exact ⟨by omega, by omega, hm⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : 2 * (a - 2 ^ (P.nb - 1)) = 2 * (b - 2 ^ (P.nb - 1)) := h
      omega
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by have := F.Kk; omega)
  refine (card_le_card fun B hB ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
  simp only [mem_filter, mem_union] at hB ⊢
  obtain ⟨hB, hd⟩ := hB
  unfold DoubleExact at hd
  split_ifs at hd with hlo
  · exact Or.inl ⟨hB, hlo, hd⟩
  · exact Or.inr ⟨hB, hlo, hd⟩

/-! ## A step's failing multipliers -/

section Steps

variable [Fact (2 ^ P.nb - P.K).Prime]

/-- A number's residue: its value modulo `p`. -/
theorem mod_val_of_cast {e : Nat} {x : ZMod (2 ^ P.nb - P.K)}
    (h : ((e : ℕ) : ZMod (2 ^ P.nb - P.K)) = x) : e % (2 ^ P.nb - P.K) = x.val := by
  rw [← h, ZMod.val_natCast]

theorem val_eq_zero_of_mul {c a : ZMod (2 ^ P.nb - P.K)} (hc : c ≠ 0) (h : (c * a).val = 0) :
    a = 0 := by
  rw [ZMod.val_eq_zero, mul_eq_zero] at h
  exact h.resolve_left hc

/-- The division's failing multipliers per step. -/
def betaD (P : WinPar) : Nat :=
  max (betaA P + P.K * 2 ^ (P.nb - P.kap) + 2 ^ (P.nb - P.del))
    (2 * 2 ^ (P.nb - P.tau) + P.K * 2 ^ (P.nb - P.kap) + P.K * 2 ^ (P.nb - P.kap) +
      2 ^ (P.nb - P.del))

/-- **A step of the division fails on at most `betaD` nonzero multipliers** `c` of the record's
registers `(α, β)`, when they are not both zero, their sum is not zero under an addition, and `β`
is not zero under a subtraction that does not swap zero and the modulus. -/
theorem card_divBad (F : GcdFacts P) {fix : Nat} {z : Bool} {α β : ZMod (2 ^ P.nb - P.K)}
    (g0 : ¬ (α = 0 ∧ β = 0)) (g1 : z = false → α + β ≠ 0)
    (g2 : fix = 0 → z = true → β ≠ 0) :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun c ↦ c ≠ 0 ∧
      DivBad P fix z (c * α).val (c * β).val)).card ≤ betaD P := by
  have hab : ∀ c : ZMod (2 ^ P.nb - P.K),
      ((c * α).val + (c * β).val) % (2 ^ P.nb - P.K) = (c * (α + β)).val := fun c ↦ by
    rw [← ZMod.val_add, mul_add]
  have hs1 : ∀ c : ZMod (2 ^ P.nb - P.K),
      ((c * α).val + (2 ^ P.nb - P.K) - (c * β).val) % (2 ^ P.nb - P.K) =
        (c * (α - β)).val := fun c ↦ by rw [sub_val_eq, mul_sub]
  have hs2 : ∀ c : ZMod (2 ^ P.nb - P.K),
      ((c * β).val + (2 ^ P.nb - P.K) - (c * α).val) % (2 ^ P.nb - P.K) =
        (c * (β - α)).val := fun c ↦ by rw [sub_val_eq, mul_sub]
  have hz0 : ∀ c : ZMod (2 ^ P.nb - P.K), c ≠ 0 → ¬ ((c * α).val = 0 ∧ (c * β).val = 0) :=
    fun c hc h ↦ g0 ⟨val_eq_zero_of_mul hc h.1, val_eq_zero_of_mul hc h.2⟩
  have hN := F.hN
  cases z
  · refine (card_le_card (t := (univ.filter (fun c ↦ c ≠ 0 ∧ Bad9 P (c * (α + β)).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ OddLow P (c * (α + β)).val)) ∪
      (univ.filter (fun c ↦ c ≠ 0 ∧
        (fun s ↦ 2 ^ P.nb < s + 2 ^ (P.nb - P.del)) (c * β).val)))) fun c hc ↦ ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
      obtain ⟨hc0, hb⟩ := hc
      unfold DivBad at hb
      rw [hab c] at hb
      rcases hb with h | h | h | h | h | h | h | h
      · exact absurd h.2.1 (by simp)
      · exact Or.inl ⟨hc0, h.2⟩
      · exact absurd h.1 (by simp)
      · exact absurd h (hz0 c hc0)
      · exact Or.inr (Or.inl ⟨hc0, h.2⟩)
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inr ⟨hc0, h.2⟩)
      · exact absurd h.1 (by simp)
    · have e1 := (card_mul_val_le (α + β) (Bad9 P) (fun h ↦ absurd h (g1 rfl))).trans
        (card_bad9 F.kn)
      have e2 := (card_mul_val_le (α + β) (OddLow P) (fun _ h ↦ by
        unfold OddLow at h; omega)).trans (card_oddLow F)
      have e3 := (card_mul_val_le β (fun s ↦ 2 ^ P.nb < s + 2 ^ (P.nb - P.del))
        (fun _ h ↦ by omega)).trans (card_high F)
      beta_reduce at e1 e2 e3
      refine (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans ?_)
      beta_reduce
      unfold betaD
      exact le_trans (by omega) (le_max_left _ _)
  · refine (card_le_card (t := (univ.filter (fun c ↦ c ≠ 0 ∧
        (fun s ↦ s ≠ 0 ∧ topAll P.nb P.tau s = true) (c * β).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ Bad3 P (c * (α - β)).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ OddLow P (c * (β - α)).val)) ∪
      (univ.filter (fun c ↦ c ≠ 0 ∧ (fun s ↦ s + 1 < 2 ^ (P.nb - P.del) ∧ ¬ (fix ≠ 0 ∧ s = 0))
        (c * β).val))))) fun c hc ↦ ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
      obtain ⟨hc0, hb⟩ := hc
      unfold DivBad at hb
      rw [hs1 c, hs2 c] at hb
      rcases hb with h | h | h | h | h | h | h | h
      · exact Or.inl ⟨hc0, h.2.2⟩
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inl ⟨hc0, h.2⟩)
      · exact absurd h (hz0 c hc0)
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inr (Or.inl ⟨hc0, h.2⟩))
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inr (Or.inr ⟨hc0, h.2⟩))
    · have e1 := (card_mul_val_le β (fun s ↦ s ≠ 0 ∧ topAll P.nb P.tau s = true)
        (fun _ h ↦ h.1 rfl)).trans (card_topAll_nz F)
      have e2 := (card_mul_val_le (α - β) (Bad3 P) (fun _ h ↦ by
        unfold Bad3 at h; omega)).trans (card_bad3 F)
      have e3 := (card_mul_val_le (β - α) (OddLow P) (fun _ h ↦ by
        unfold OddLow at h; omega)).trans (card_oddLow F)
      have e4 := (card_mul_val_le β (fun s ↦ s + 1 < 2 ^ (P.nb - P.del) ∧ ¬ (fix ≠ 0 ∧ s = 0))
        (fun hβ h ↦ h.2 ⟨fun hf ↦ g2 hf rfl hβ, rfl⟩)).trans
        (card_low (P := P) (fun s ↦ ¬ (fix ≠ 0 ∧ s = 0)))
      beta_reduce at e1 e2 e3 e4
      refine (card_union_le _ _).trans ((Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _)) _).trans ?_)
      beta_reduce
      unfold betaD
      exact le_trans (by omega) (le_max_right _ _)

/-- The multiplication's failing multipliers per step. -/
def betaM (P : WinPar) : Nat :=
  max (betaA P + betaA P + (2 * 2 ^ (P.nb - P.tau) + P.K) + 2 ^ (P.nb - P.del))
    (betaA P + P.K * 2 ^ (P.nb - P.kap) + 2 ^ (P.nb - P.del))

/-- **A step of the multiplication fails on at most `betaM` nonzero multipliers** `c` of the
operand and the accumulator `(α, β)`, when they are not both zero, `β` is not zero under a
subtraction, and the step's value `α + 2·β` is not zero under an addition that does not swap zero
and the modulus. -/
theorem card_mulBad (F : GcdFacts P) {fix : Nat} {z : Bool} {α β : ZMod (2 ^ P.nb - P.K)}
    (g0 : ¬ (α = 0 ∧ β = 0)) (g1 : z = false → β ≠ 0)
    (g2 : fix = 0 → z = true → α + 2 * β ≠ 0) :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun c ↦ c ≠ 0 ∧
      MulBad P fix z (c * α).val (c * β).val)).card ≤ betaM P := by
  have hd : ∀ c : ZMod (2 ^ P.nb - P.K),
      2 * (c * β).val % (2 ^ P.nb - P.K) = (c * (2 * β)).val := fun c ↦
    mod_val_of_cast (by push_cast; rw [ZMod.natCast_zmod_val]; ring)
  have hsum : ∀ c : ZMod (2 ^ P.nb - P.K),
      ((c * α).val + (c * (2 * β)).val) % (2 ^ P.nb - P.K) = (c * (α + 2 * β)).val :=
    fun c ↦ by rw [← ZMod.val_add, mul_add]
  have hdif : ∀ c : ZMod (2 ^ P.nb - P.K),
      ((c * α).val + (2 ^ P.nb - P.K) - (c * (2 * β)).val) % (2 ^ P.nb - P.K) =
        (c * (α - 2 * β)).val := fun c ↦ by rw [sub_val_eq, mul_sub]
  have hz0 : ∀ c : ZMod (2 ^ P.nb - P.K), c ≠ 0 → ¬ ((c * α).val = 0 ∧ (c * β).val = 0) :=
    fun c hc h ↦ g0 ⟨val_eq_zero_of_mul hc h.1, val_eq_zero_of_mul hc h.2⟩
  have hp2 : (2 : ZMod (2 ^ P.nb - P.K)) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 (2 ^ P.nb - P.K)).mp (by exact_mod_cast h)
    have hpo := F.podd
    have := Nat.le_of_dvd (by norm_num) this
    have : (2 ^ P.nb - P.K) ≠ 2 := by omega
    have : 2 ^ P.nb - P.K ≠ 1 := (Fact.out : (2 ^ P.nb - P.K).Prime).one_lt.ne'
    omega
  have hN := F.hN
  have hKN := F.KN
  have := Nat.two_pow_pos (P.nb - P.del)
  have hdb := card_mul_val_le β (fun B ↦ ¬ DoubleExact P.nb P.kap P.K B)
    (fun _ h ↦ h (by unfold DoubleExact; rw [ite_eq_left (Nat.two_pow_pos _)]; omega))
  cases z
  · refine (card_le_card (t := (univ.filter (fun c ↦ c ≠ 0 ∧
        (fun B ↦ ¬ DoubleExact P.nb P.kap P.K B) (c * β).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ Bad3 P (c * (α - 2 * β)).val)) ∪
      (univ.filter (fun c ↦ c ≠ 0 ∧ (fun s ↦ s + 1 < 2 ^ (P.nb - P.del) ∧ True)
        (c * (2 * β)).val)))) fun c hc ↦ ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and, mem_union, and_true] at hc ⊢
      obtain ⟨hc0, hb⟩ := hc
      unfold MulBad at hb
      rw [hd c, hdif c] at hb
      rcases hb with h | h | h | h | h | h | h
      · exact Or.inl ⟨hc0, h⟩
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inl ⟨hc0, h.2⟩)
      · exact absurd h.1 (by simp)
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inr ⟨hc0, h.2⟩)
      · exact absurd h (hz0 c hc0)
    · have e2 := (card_mul_val_le (α - 2 * β) (Bad3 P) (fun _ h ↦ by
        unfold Bad3 at h; omega)).trans (card_bad3 F)
      have e3 := (card_mul_val_le (2 * β) (fun s ↦ s + 1 < 2 ^ (P.nb - P.del) ∧ True)
        (fun h2 _ ↦ g1 rfl ((mul_eq_zero.mp h2).resolve_left hp2))).trans
        (card_low (P := P) (fun _ ↦ True))
      have e1 := hdb.trans (card_not_double F)
      beta_reduce at e1 e2 e3
      refine (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans ?_)
      beta_reduce
      unfold betaM
      exact le_trans (by omega) (le_max_right _ _)
  · refine (card_le_card (t := (univ.filter (fun c ↦ c ≠ 0 ∧
        (fun B ↦ ¬ DoubleExact P.nb P.kap P.K B) (c * β).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ (fun s ↦ Bad9 P s ∧ ¬ (fix ≠ 0 ∧ s = 0))
        (c * (α + 2 * β)).val)) ∪
      ((univ.filter (fun c ↦ c ≠ 0 ∧ TopBad P (c * (α + 2 * β)).val)) ∪
      (univ.filter (fun c ↦ c ≠ 0 ∧ (fun s ↦ 2 ^ P.nb < s + 2 ^ (P.nb - P.del))
        (c * (2 * β)).val))))) fun c hc ↦ ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
      obtain ⟨hc0, hb⟩ := hc
      unfold MulBad at hb
      rw [hd c, hsum c] at hb
      rcases hb with h | h | h | h | h | h | h
      · exact Or.inl ⟨hc0, h⟩
      · exact Or.inr (Or.inl ⟨hc0, h.2⟩)
      · exact absurd h.1 (by simp)
      · exact Or.inr (Or.inr (Or.inl ⟨hc0, h.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hc0, h.2⟩))
      · exact absurd h.1 (by simp)
      · exact absurd h (hz0 c hc0)
    · have e2 := (card_mul_val_le (α + 2 * β) (fun s ↦ Bad9 P s ∧ ¬ (fix ≠ 0 ∧ s = 0))
        (fun hw h ↦ h.2 ⟨fun hf ↦ g2 hf rfl hw, rfl⟩)).trans
        ((card_filter_mono (Q := Bad9 P) fun s _ h ↦ h.1).trans (card_bad9 F.kn))
      have e3 := (card_mul_val_le (α + 2 * β) (TopBad P) (fun _ h ↦ by
        unfold TopBad at h; omega)).trans (card_topBad F)
      have e4 := (card_mul_val_le (2 * β) (fun s ↦ 2 ^ P.nb < s + 2 ^ (P.nb - P.del))
        (fun _ h ↦ by omega)).trans (card_high F)
      have e1 := hdb.trans (card_not_double F)
      beta_reduce at e1 e2 e3 e4
      refine (card_union_le _ _).trans ((Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _)) _).trans ?_)
      beta_reduce
      unfold betaM
      exact le_trans (by omega) (le_max_left _ _)

end Steps

/-! ## The replays' first failing step -/

/-- The record of `u`: its registers before step `k`. -/
abbrev rUW (P : WinPar) (u : Nat) : Nat → Nat × Nat :=
  recUW P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))

/-- The record of `u`: the first flag of step `k`. -/
abbrev rA (P : WinPar) (u : Nat) : Nat → Bool :=
  recA P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))

/-- The record of `u`: the second flag of step `k`. -/
abbrev rM (P : WinPar) (u : Nat) : Nat → Bool :=
  recM P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))

/-- The division of `v` by the record of `u`: its registers before step `k`. -/
abbrev dAB (P : WinPar) (u v : Nat) : Nat → Nat × Nat :=
  divAB P.nb P.kap P.tau P.gFix P.K (rA P u) (rM P u) v

/-- The multiplication of `v` by the record of `u`: its registers after undoing `d` steps. -/
abbrev mAB (P : WinPar) (u v : Nat) : Nat → Nat × Nat :=
  mulAB P.nb P.kap P.tau P.gFix P.K (rA P u) (rM P u) v (3 * P.gG)

/-- **The record of `u` is generic**: before each replayed step `k` its registers are not both
zero modulo `p`; under an addition (first flag clear) their sum is not zero; past the steps that
swap zero and the modulus, under a subtraction (first flag set), `w` is not zero. -/
def RecGen (P : WinPar) (u : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < 3 * P.gG →
    ¬ (((rUW P u k).1 : ZMod (2 ^ P.nb - P.K)) = 0 ∧
      ((rUW P u k).2 : ZMod (2 ^ P.nb - P.K)) = 0) ∧
    (rA P u k = false →
      ((rUW P u k).1 : ZMod (2 ^ P.nb - P.K)) +
        (rUW P u k).2 ≠ 0) ∧
    (P.gFix + 1 - k = 0 → rA P u k = true →
      ((rUW P u k).2 : ZMod (2 ^ P.nb - P.K)) ≠ 0)

section Replays

variable [Fact (2 ^ P.nb - P.K).Prime]

/-- **Before the division's first inexact step its registers are `c` times the record's**,
`c = v/u`. -/
theorem divAB_state (F : GcdFacts P) {u v : ZMod (2 ^ P.nb - P.K)} (hu : u ≠ 0)
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val) {k : Nat} (hk1 : 1 ≤ k)
    (hk : k ≤ 3 * P.gG)
    (hpre : DivExact P.nb P.kap P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val k) :
    dAB P u.val v.val k =
      ((v * u⁻¹ * ((rUW P u.val k).1 : ZMod (2 ^ P.nb - P.K))).val,
        (v * u⁻¹ * ((rUW P u.val k).2 : ZMod (2 ^ P.nb - P.K))).val) := by
  obtain ⟨hfit, hnw, -⟩ := hR
  have hp := F.podd
  have hKN := F.KN
  obtain ⟨e1, e2, l1, l2⟩ := divAB_zmod (nS := k) (c := v * u⁻¹) (x := u.val) F.n1 F.kn F.Ko
    (by omega) hp (by omega) (ZMod.natCast_self _)
    (by rw [Nat.cast_add, ZMod.natCast_self, add_zero]; push_cast; ring) (ZMod.val_lt v)
    (by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hu,
      mul_one])
    (fun j hj ↦ hfit j (by omega)) (fun i hi ↦ hnw i (by omega)) hpre k hk1 le_rfl
  exact Prod.ext (by rw [← e1, ZMod.val_cast_of_lt l1]) (by rw [← e2, ZMod.val_cast_of_lt l2])

/-- **The division fails at a first step**, whose registers are `v/u` times the record's and lie
in `DivBad`. -/
theorem div_first_bad (F : GcdFacts P) {u v : ZMod (2 ^ P.nb - P.K)} (hu : u ≠ 0)
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val)
    (hbad : ¬ (DivExact P.nb P.kap P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG) ∧
      DivSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG))) :
    ∃ k, 1 ≤ k ∧ k < 3 * P.gG ∧ DivBad P (P.gFix + 1 - k) (rA P u.val k)
      (v * u⁻¹ * ((rUW P u.val k).1 : ZMod (2 ^ P.nb - P.K))).val
      (v * u⁻¹ * ((rUW P u.val k).2 : ZMod (2 ^ P.nb - P.K))).val := by
  have hex : ∃ k, 1 ≤ k ∧ k < 3 * P.gG ∧ ¬ (DivStepExact P.nb P.kap P.tau (P.gFix + 1 - k) P.K
      (rA P u.val k)
      (dAB P u.val v.val k).1
      (dAB P u.val v.val k).2 ∧
      wrapOk P.nb P.kap P.del 0 P.K
        (dAB P u.val v.val k).1
        (xorLow (rA P u.val k) P.nb (fixLow P.nb P.tau (P.gFix + 1 - k) P.K (rA P u.val k)
          (dAB P u.val v.val k).2))) := by
    by_contra hno
    have hall := fun k h1 h2 ↦ Classical.byContradiction fun hc ↦ hno ⟨k, h1, h2, hc⟩
    exact hbad ⟨fun k h1 h2 ↦ (hall k h1 h2).1, fun k h1 h2 ↦ (hall k h1 h2).2⟩
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  have hmin : DivExact P.nb P.kap P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (Nat.find hex) :=
    fun j h1 h2 ↦ Classical.byContradiction fun hc ↦
      Nat.find_min hex h2 ⟨h1, by omega, fun h ↦ hc h.1⟩
  refine ⟨Nat.find hex, hk1, hk2, ?_⟩
  by_contra hb
  rw [divAB_state F hu hR hk1 hk2.le hmin] at hk3
  exact hk3 (divStep_ok F (ZMod.val_lt _) (ZMod.val_lt _) hb)

/-- **Before the multiplication's first inexact step its registers are `v` times the
record's.** -/
theorem mulAB_state (F : GcdFacts P) {u v : ZMod (2 ^ P.nb - P.K)}
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val) {d : Nat} (hd : d < 3 * P.gG)
    (hpre : ∀ d', d' < d → d' + 1 < 3 * P.gG →
      MulStepExact P.nb P.kap P.tau (P.gFix + 1 - (3 * P.gG - 1 - d')) P.K
        (rA P u.val (3 * P.gG - 1 - d'))
        (cswapA (rM P u.val (3 * P.gG - 1 - d'))
          (mAB P u.val v.val d').1
          (mAB P u.val v.val d').2)
        (if rM P u.val (3 * P.gG - 1 - d') = true then
          (mAB P u.val v.val d').1
          else (mAB P u.val v.val d').2)) :
    mAB P u.val v.val d =
      ((v * ((rUW P u.val (3 * P.gG - d)).1 : ZMod (2 ^ P.nb - P.K))).val,
        (v * ((rUW P u.val (3 * P.gG - d)).2 : ZMod (2 ^ P.nb - P.K))).val) := by
  obtain ⟨hfit, hnw, hend⟩ := hR
  have hp := F.podd
  have hKN := F.KN
  obtain ⟨e1, e2, l1, l2⟩ := mulAB_zmod_le (D := d) F.n1 F.kn F.Ko (by omega) hp (by omega)
    (ZMod.val_lt v) hfit hnw hend hpre d le_rfl hd
  rw [ZMod.natCast_zmod_val] at e1 e2
  exact Prod.ext (by rw [← e1, ZMod.val_cast_of_lt l1]) (by rw [← e2, ZMod.val_cast_of_lt l2])

omit [Fact (2 ^ P.nb - P.K).Prime] in
/-- The record's step `j` undone: the operand is the record's `u` before it, the accumulator its
`w` after the step's arithmetic, before its swap. -/
theorem rec_unswap (u j : Nat) :
    (if rM P u j = true then
        (rUW P u (j + 1)).2 else (rUW P u (j + 1)).1) = (rUW P u j).1 ∧
    (if rM P u j = true then
        (rUW P u (j + 1)).1 else (rUW P u (j + 1)).2) =
      gsW (gcdD P.nb P.gPad j) (rUW P u j).1 (rUW P u j).2 := by
  have e : rUW P u (j + 1) =
      recStep (gcdD P.nb P.gPad j) (gcdT P.nb P.gPad P.gTr j) (rUW P u j) := rfl
  rw [e]
  unfold recStep rM recM
  by_cases h : gsM (gcdD P.nb P.gPad j) (gcdT P.nb P.gPad P.gTr j) (rUW P u j).1
    (rUW P u j).2 = true
  · simp [h]
  · simp [h]

/-- **The multiplication fails at a first step**, whose operand and accumulator are `v` times
the record's `u` and `w` after the step's arithmetic and lie in `MulBad`. -/
theorem mul_first_bad (F : GcdFacts P) {u v : ZMod (2 ^ P.nb - P.K)}
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val)
    (hbad : ¬ (MulExact P.nb P.kap P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG) ∧
      MulSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG))) :
    ∃ d, d + 1 < 3 * P.gG ∧ MulBad P (P.gFix + 1 - (3 * P.gG - 1 - d))
      (rA P u.val (3 * P.gG - 1 - d))
      (v * ((rUW P u.val (3 * P.gG - 1 - d)).1 : ZMod (2 ^ P.nb - P.K))).val
      (v * ((gsW (gcdD P.nb P.gPad (3 * P.gG - 1 - d)) (rUW P u.val (3 * P.gG - 1 - d)).1
        (rUW P u.val (3 * P.gG - 1 - d)).2 : ℕ) : ZMod (2 ^ P.nb - P.K))).val := by
  have hex : ∃ d, d + 1 < 3 * P.gG ∧ ¬ (MulStepExact P.nb P.kap P.tau
      (P.gFix + 1 - (3 * P.gG - 1 - d)) P.K (rA P u.val (3 * P.gG - 1 - d))
      (cswapA (rM P u.val (3 * P.gG - 1 - d))
        (mAB P u.val v.val d).1
        (mAB P u.val v.val d).2)
      (if rM P u.val (3 * P.gG - 1 - d) = true then
        (mAB P u.val v.val d).1
        else (mAB P u.val v.val d).2) ∧
      wrapOk P.nb P.kap P.del 0 P.K
        (cswapA (rM P u.val (3 * P.gG - 1 - d))
          (mAB P u.val v.val d).1
          (mAB P u.val v.val d).2)
        (xorLow (!rA P u.val (3 * P.gG - 1 - d)) P.nb (doubleVal P.nb P.kap P.K
          (if rM P u.val (3 * P.gG - 1 - d) = true then
            (mAB P u.val v.val d).1
            else (mAB P u.val v.val d).2)))) := by
    by_contra hno
    have hall := fun d h ↦ Classical.byContradiction fun hc ↦ hno ⟨d, h, hc⟩
    exact hbad ⟨fun d h ↦ (hall d h).1, fun d h ↦ (hall d h).2⟩
  obtain ⟨hd, hk3⟩ := Nat.find_spec hex
  have hst := mulAB_state F hR (d := Nat.find hex) (by omega) fun d' h1 h2 ↦
    Classical.byContradiction fun hc ↦ Nat.find_min hex h1 ⟨h2, fun h ↦ hc h.1⟩
  refine ⟨Nat.find hex, hd, ?_⟩
  by_contra hb
  have hj : 3 * P.gG - Nat.find hex = (3 * P.gG - 1 - Nat.find hex) + 1 := by omega
  rw [hj] at hst
  obtain ⟨r1, r2⟩ := rec_unswap (P := P) u.val (3 * P.gG - 1 - Nat.find hex)
  generalize 3 * P.gG - 1 - Nat.find hex = j at hk3 hb hst r1 r2
  generalize mAB P u.val v.val (Nat.find hex) = s
    at hk3 hst
  subst hst
  apply hk3
  unfold cswapA
  have e1 : (if rM P u.val j = true then (v * ((rUW P u.val (j + 1)).2 : ZMod (2 ^ P.nb - P.K))).val
      else (v * ((rUW P u.val (j + 1)).1 : ZMod (2 ^ P.nb - P.K))).val) =
      (v * ((rUW P u.val j).1 : ZMod (2 ^ P.nb - P.K))).val := by
    rw [← r1]; split_ifs <;> rfl
  have e2 : (if rM P u.val j = true then (v * ((rUW P u.val (j + 1)).1 : ZMod (2 ^ P.nb - P.K))).val
      else (v * ((rUW P u.val (j + 1)).2 : ZMod (2 ^ P.nb - P.K))).val) =
      (v * ((gsW (gcdD P.nb P.gPad j) (rUW P u.val j).1 (rUW P u.val j).2 : ℕ) :
        ZMod (2 ^ P.nb - P.K))).val := by
    rw [← r2]; split_ifs <;> rfl
  simp only at e1 e2 ⊢
  rw [e1, e2]
  exact mulStep_ok F (ZMod.val_lt _) (ZMod.val_lt _) hb

/-- **The multiplication's step `j` on a generic record**: the operand `u` and the accumulator
`w'` (after the step's arithmetic) are not both zero, `w'` is not zero under a subtraction of the
multiplication, and the step's value `u + 2·w' = w` is not zero under an addition that does not
swap zero and the modulus. -/
theorem mulGen (F : GcdFacts P) {u : Nat} (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u)
    (hG : RecGen P u) {j : Nat} (hj1 : 1 ≤ j) (hj : j < 3 * P.gG) :
    ¬ (((rUW P u j).1 : ZMod (2 ^ P.nb - P.K)) = 0 ∧
      ((gsW (gcdD P.nb P.gPad j) (rUW P u j).1 (rUW P u j).2 : ℕ) : ZMod (2 ^ P.nb - P.K)) = 0) ∧
    (rA P u j = false →
      ((gsW (gcdD P.nb P.gPad j) (rUW P u j).1 (rUW P u j).2 : ℕ) : ZMod (2 ^ P.nb - P.K)) ≠ 0) ∧
    (P.gFix + 1 - j = 0 → rA P u j = true →
      ((rUW P u j).1 : ZMod (2 ^ P.nb - P.K)) +
        2 * ((gsW (gcdD P.nb P.gPad j) (rUW P u j).1 (rUW P u j).2 : ℕ) :
          ZMod (2 ^ P.nb - P.K)) ≠ 0) := by
  obtain ⟨hfit, hnw, -⟩ := hR
  have hp := F.podd
  have hodd := recUW_odd (n := P.nb) (pad := P.gPad) (tr := P.gTr) hp
    (show (2 * u + (2 ^ P.nb - P.K)) % 2 = 1 by omega) j (fun i hi ↦ hfit i (by omega))
    (fun i hi ↦ hnw i (by omega))
  have hr := recStep_zmod (N := 2 ^ P.nb - P.K) (hfit j (by omega)).1 (hfit j (by omega)).2
    hodd.1 hodd.2 (hnw j (by omega))
  obtain ⟨g0, g1, g2⟩ := hG j hj1 hj
  unfold rA recA at g1 g2 ⊢
  refine ⟨fun h ↦ g0 ⟨h.1, ?_⟩, fun ha h0 ↦ g1 ha ?_, fun hf ha h0 ↦ g2 hf ha ?_⟩
  · rw [h.1, h.2, zero_mul, neg_zero, ite_self, add_zero] at hr
    exact hr.symm
  · rw [ite_eq_right (by simp [ha]), h0, zero_mul] at hr
    linear_combination -hr
  · rw [ite_eq_left ha] at hr
    linear_combination h0 - hr

/-- **A division whose record is exact and generic fails on at most `1 + (nS − 1)·betaD` of the
inputs `v`.** -/
theorem card_div_fail (F : GcdFacts P) {u : ZMod (2 ^ P.nb - P.K)} (hu : u ≠ 0)
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val) (hG : RecGen P u.val) :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ ¬ (DivExact P.nb P.kap P.tau P.gFix P.K
      (rA P u.val) (rM P u.val)
      v.val (3 * P.gG) ∧
      DivSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG)))).card ≤
      1 + (3 * P.gG - 1) * betaD P := by
  refine (card_le_card (t := {0} ∪ (Ico 1 (3 * P.gG)).biUnion (fun k ↦
    (univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ v ≠ 0 ∧
      DivBad P (P.gFix + 1 - k) (rA P u.val k)
      (v * u⁻¹ * ((rUW P u.val k).1 : ZMod (2 ^ P.nb - P.K))).val
      (v * u⁻¹ * ((rUW P u.val k).2 : ZMod (2 ^ P.nb - P.K))).val))) fun v hv ↦ ?_).trans
    ((card_union_le _ _).trans ?_)
  · simp only [mem_filter, mem_univ, true_and] at hv
    by_cases hv0 : v = 0
    · exact mem_union_left _ (mem_singleton.mpr hv0)
    · obtain ⟨k, hk1, hk2, hb⟩ := div_first_bad F hu hR hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hk2⟩,
        mem_filter.mpr ⟨mem_univ _, hv0, hb⟩⟩)
  rw [card_singleton]
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) 1
  refine (sum_le_card_nsmul _ _ (betaD P) fun k hk ↦ ?_).trans
    (by rw [Nat.card_Ico, smul_eq_mul])
  obtain ⟨g0, g1, g2⟩ := hG k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  refine (card_le_card_of_injOn (fun v ↦ v * u⁻¹) (fun v hv ↦ ?_)
    (fun a _ b _ h ↦ mul_right_cancel₀ (inv_ne_zero hu) h)).trans
    (card_divBad F (fix := P.gFix + 1 - k) g0 g1 (fun hf hz ↦ g2 hf hz))
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
  exact ⟨mul_ne_zero hv.1 (inv_ne_zero hu), hv.2⟩

/-- **A multiplication whose record is exact and generic fails on at most `1 + (nS − 1)·betaM`
of the inputs `v`.** -/
theorem card_mul_fail (F : GcdFacts P) {u : ZMod (2 ^ P.nb - P.K)}
    (hR : RecExact P.nb P.gPad P.gTr P.K P.gG u.val) (hG : RecGen P u.val) :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ ¬ (MulExact P.nb P.kap P.tau P.gFix P.K
      (rA P u.val) (rM P u.val)
      v.val (3 * P.gG) ∧
      MulSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u.val) (rM P u.val) v.val (3 * P.gG)))).card ≤
      1 + (3 * P.gG - 1) * betaM P := by
  refine (card_le_card (t := {0} ∪ (range (3 * P.gG - 1)).biUnion (fun d ↦
    (univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ v ≠ 0 ∧
      MulBad P (P.gFix + 1 - (3 * P.gG - 1 - d))
      (rA P u.val (3 * P.gG - 1 - d))
      (v * ((rUW P u.val (3 * P.gG - 1 - d)).1 : ZMod (2 ^ P.nb - P.K))).val
      (v * ((gsW (gcdD P.nb P.gPad (3 * P.gG - 1 - d)) (rUW P u.val (3 * P.gG - 1 - d)).1
        (rUW P u.val (3 * P.gG - 1 - d)).2 : ℕ) : ZMod (2 ^ P.nb - P.K))).val)))
    fun v hv ↦ ?_).trans
    ((card_union_le _ _).trans ?_)
  · simp only [mem_filter, mem_univ, true_and] at hv
    by_cases hv0 : v = 0
    · exact mem_union_left _ (mem_singleton.mpr hv0)
    · obtain ⟨d, hd, hb⟩ := mul_first_bad F hR hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨d, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_univ _, hv0, hb⟩⟩)
  rw [card_singleton]
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) 1
  refine (sum_le_card_nsmul _ _ (betaM P) fun d hd ↦ ?_).trans
    (by rw [card_range, smul_eq_mul])
  have hd' := mem_range.mp hd
  obtain ⟨g0, g1, g2⟩ := mulGen F hR hG (j := 3 * P.gG - 1 - d) (by omega) (by omega)
  exact card_mulBad F g0 g1 g2

/-! ## The counts of the failing pairs -/

/-- **The inputs `u ≠ 0` whose record is not exact or not generic.** -/
noncomputable def RB (P : WinPar) [Fact (2 ^ P.nb - P.K).Prime] : Nat :=
  ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter
    (fun u ↦ u ≠ 0 ∧ ¬ (RecExact P.nb P.gPad P.gTr P.K P.gG u.val ∧ RecGen P u.val))).card

theorem card_ne_zero_zmod : ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun u ↦ u ≠ 0)).card =
    2 ^ P.nb - P.K - 1 := by
  rw [filter_ne' univ (0 : ZMod (2 ^ P.nb - P.K)), card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card]

/-- **A pair count through the records**: the pairs `(u, v)`, `u ≠ 0`, failing `Q` are at most
`p·RB` plus, for each of the `p − 1` inputs `u`, the inputs `v` failing `Q` on a good record. -/
theorem card_pairs_le (Q : Nat → Nat → Prop) (b : Nat)
    (hb : ∀ u : ZMod (2 ^ P.nb - P.K), u ≠ 0 → RecExact P.nb P.gPad P.gTr P.K P.gG u.val →
      RecGen P u.val →
      ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ ¬ Q u.val v.val)).card ≤ b)
    (hQ : ∀ u v, ¬ (RecExact P.nb P.gPad P.gTr P.K P.gG u ∧ Q u v) →
      RecExact P.nb P.gPad P.gTr P.K P.gG u → ¬ Q u v) :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))).filter
      (fun uv ↦ uv.1 ≠ 0 ∧ ¬ (RecExact P.nb P.gPad P.gTr P.K P.gG uv.1.val ∧
        Q uv.1.val uv.2.val))).card ≤
      RB P * (2 ^ P.nb - P.K) + (2 ^ P.nb - P.K - 1) * b := by
  set G := (univ : Finset (ZMod (2 ^ P.nb - P.K))).filter
    (fun u ↦ u ≠ 0 ∧ (RecExact P.nb P.gPad P.gTr P.K P.gG u.val ∧ RecGen P u.val)) with hGd
  set Bd := (univ : Finset (ZMod (2 ^ P.nb - P.K))).filter
    (fun u ↦ u ≠ 0 ∧ ¬ (RecExact P.nb P.gPad P.gTr P.K P.gG u.val ∧ RecGen P u.val)) with hBd
  refine (card_le_card (t := (Bd ×ˢ univ) ∪ G.biUnion (fun u ↦
    ({u} : Finset (ZMod (2 ^ P.nb - P.K))) ×ˢ
      (univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun v ↦ ¬ Q u.val v.val)))
    fun uv huv ↦ ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · simp only [mem_filter, mem_univ, true_and] at huv
    by_cases hg : RecExact P.nb P.gPad P.gTr P.K P.gG uv.1.val ∧ RecGen P uv.1.val
    · refine mem_union_right _ (mem_biUnion.mpr ⟨uv.1, mem_filter.mpr ⟨mem_univ _, huv.1, hg⟩,
        mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩)
      exact hQ _ _ huv.2 hg.1
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv.1, hg⟩,
        mem_univ _⟩)
  · rw [card_product, card_univ, ZMod.card]; rfl
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ b fun u hu ↦ ?_).trans ?_)
    · rw [hGd, mem_filter] at hu
      rw [card_product, card_singleton, one_mul]
      exact hb u hu.2.1 hu.2.2.1 hu.2.2.2
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card fun u hu ↦ ?_).trans
        (le_of_eq card_ne_zero_zmod))
      rw [hGd, mem_filter] at hu
      exact mem_filter.mpr ⟨mem_univ _, hu.2.1⟩

/-- **The division's failing pairs**: `QD ≤ RB·p + (p − 1)·(1 + (nS − 1)·betaD)`. -/
theorem card_QD_le (F : GcdFacts P) :
    QD P ≤ RB P * (2 ^ P.nb - P.K) + (2 ^ P.nb - P.K - 1) * (1 + (3 * P.gG - 1) * betaD P) := by
  unfold QD DivOk
  convert (card_pairs_le (fun u v ↦
      DivExact P.nb P.kap P.tau P.gFix P.K (rA P u) (rM P u) v (3 * P.gG) ∧
      DivSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u) (rM P u) v (3 * P.gG))
    (1 + (3 * P.gG - 1) * betaD P) (fun u hu hR hG ↦ by convert card_div_fail F hu hR hG using 3)
    (fun u v h hR hq ↦ h ⟨hR, hq⟩)) using 3

/-- **The multiplication's failing pairs**: `QM ≤ RB·p + (p − 1)·(1 + (nS − 1)·betaM)`. -/
theorem card_QM_le (F : GcdFacts P) :
    QM P ≤ RB P * (2 ^ P.nb - P.K) + (2 ^ P.nb - P.K - 1) * (1 + (3 * P.gG - 1) * betaM P) := by
  unfold QM MulOk
  convert (card_pairs_le (fun u v ↦
      MulExact P.nb P.kap P.tau P.gFix P.K (rA P u) (rM P u) v (3 * P.gG) ∧
      MulSign P.nb P.kap P.del P.tau P.gFix P.K (rA P u) (rM P u) v (3 * P.gG))
    (1 + (3 * P.gG - 1) * betaM P) (fun u _ hR hG ↦ by convert card_mul_fail F hR hG using 3)
    (fun u v h hR hq ↦ h ⟨hR, hq⟩)) using 3

end Replays

#verify_clean card_QD_le
#verify_clean card_QM_le

end FormalRV.Audit.IonQ.Failure
