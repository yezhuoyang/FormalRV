import FormalRV.Audit.AliceBob.Semantic.Clean.Adder

/-!
# Clean targets in `AliceBob.prog`: the lookup gadgets

The contracts of `CleanJ` for the gadgets of the table lookups and their companions.

* `cxCascade_clean`, `accYSwapG_clean`: copies and swaps along strided lanes (stride `1` or `3`);
* `mxDescending_clean`, `mzDescending_clean`, `ventCorrectAt_clean`, `scatterBand_clean`;
* `powerProduct_core`: the power product on the band `[B, B + 2^k)` from a band at `|0⟩`; it ends
  with entry `B` at `1`, the other entries forgotten, and entry `B + 2^j` known to agree with
  address wire `A + j` (`powPars`): those entries are written by a `CNOT` and are returned to `|0⟩`
  only by the matching `CNOT` of the release;
* `release_clean`: `powerProductRelease` from that state, with the records at `0`, returns the whole
  band to `|0⟩`: the entries that are not powers of two by measured resets (`relSt`, one level at a
  time, `relSt_succ`), the entries `B + 2^j` by undoing their copies (`relSt2`), entry `B` by `X`;
* `lookupPP_clean`: the two around the table's `CNOT`s;
* the split lookups: `halfPair_open` runs the power products on two bands side by side,
  `halfPair_close` their releases (the facts each release needs survive the other power product:
  `two_bits_B`, `two_pars_1`, `two_bits_B'`, `two_pars_2`), and `pair_loop` closes the controlled
  phases between them.

The loop gadgets (`Clean/Loop1`, `Clean/Loop3`, `Clean/Loop4`, `Clean/Unloop3`, `Clean/Tail`) build
on these.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

/-- `cxCascade n`, with target stride `1` or `3`, ends with its `n` target lanes forgotten. -/
theorem cxCascade_clean (env : VarEnv) (o n tS tB : Nat) (e₁ e₂ e₃ e₄ e₅ : GExpr)
    (he₁ : e₁.eval env ae = n) (he₄ : e₄.eval env ae = tS) (he₅ : e₅.eval env ae = tB)
    (htS : tS = 1 ∨ tS = 3) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "cxCascade" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + tB ≤ w ∧ w < o + tB + tS * n ∧ (w - (o + tB)) % tS = 0))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  rcases htS with rfl | rfl
  · refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
      (o + tB ≤ w ∧ w < o + tB + 1 * k ∧ (w - (o + tB)) % 1 = 0))) (fun k hk ↦ ?_) ?_ ?_
    all_goals ev_simp [he₁, he₄, he₅]
    all_goals first
      | le_tac
      | exact CleanJ.CX (by ev_simp [he₄, he₅]; know_tac) (by ev_simp [he₄, he₅]; know_tac)
  refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
    (o + tB ≤ w ∧ w < o + tB + 3 * k ∧ (w - (o + tB)) % 3 = 0))) (fun k hk ↦ ?_) ?_ ?_
  all_goals ev_simp [he₁, he₄, he₅]
  all_goals first
    | le_tac
    | exact CleanJ.CX (by ev_simp [he₄, he₅]; know_tac) (by ev_simp [he₄, he₅]; know_tac)

/-- `accYSwapG bits` (three cascades) ends with the lanes of both registers forgotten. -/
theorem accYSwapG_clean (env : VarEnv) (o bits aB yB : Nat) (e₁ e₂ e₃ e₄ e₅ : GExpr)
    (he₁ : e₁.eval env ae = bits) (he₂ : e₂.eval env ae = aB) (he₃ : e₃.eval env ae = 3)
    (he₄ : e₄.eval env ae = yB) (he₅ : e₅.eval env ae = 3) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "accYSwapG" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.forget (fun w ↦ decide ((o + aB ≤ w ∧ w < o + aB + 3 * bits ∧ (w - (o + aB)) % 3 = 0) ∨
        (o + yB ≤ w ∧ w < o + yB + 3 * bits ∧ (w - (o + yB)) % 3 = 0)))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (cxCascade_clean _ o bits 3 yB _ _ _ _ _ ?_ ?_ ?_ (Or.inr rfl) K)
    (CleanJ.seq (cxCascade_clean _ o bits 3 aB _ _ _ _ _ ?_ ?_ ?_ (Or.inr rfl) _)
      (CleanJ.weaken (cxCascade_clean _ o bits 3 yB _ _ _ _ _ ?_ ?_ ?_ (Or.inr rfl) _)
        (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₂, he₃, he₄, he₅]
  le_tac

/-- `mxDescending W` measures `W` lanes of stride `3` in the `X` basis into `W` records and resets
them; the lanes and the records are forgotten. -/
theorem mxDescending_clean (env : VarEnv) (o W base cb : Nat) (e₁ e₂ e₃ e₄ : GExpr)
    (he₁ : e₁.eval env ae = W) (he₂ : e₂.eval env ae = base) (he₃ : e₃.eval env ae = 3)
    (he₄ : e₄.eval env ae = cb) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "mxDescending" [e₁, e₂, e₃, e₄] MapExpr.idM)
      (K.forget (fun w ↦ decide ((o + base ≤ w ∧ w < o + base + 3 * W ∧ (w - (o + base)) % 3 = 0) ∨
        (cb ≤ w ∧ w < cb + W)))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
      ((o + base ≤ w ∧ w < o + base + 3 * k ∧ (w - (o + base)) % 3 = 0) ∨ (cb ≤ w ∧ w < cb + k))))
    (fun k hk ↦ ?_) ?_ ?_
  all_goals ev_simp [he₁, he₂, he₃, he₄]
  all_goals first
    | le_tac
    | exact CleanJ.weaken CleanJ.hmx (Know.Le.refl _) (by ev_simp [he₂, he₃, he₄]; le_tac)

/-- `mzDescending W` measures `W` lanes of stride `3` into `W` records and resets them; the lanes
and the records are forgotten. -/
theorem mzDescending_clean (env : VarEnv) (o W base cb : Nat) (e₁ e₂ e₃ e₄ : GExpr)
    (he₁ : e₁.eval env ae = W) (he₂ : e₂.eval env ae = base) (he₃ : e₃.eval env ae = 3)
    (he₄ : e₄.eval env ae = cb) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "mzDescending" [e₁, e₂, e₃, e₄] MapExpr.idM)
      (K.forget (fun w ↦ decide ((o + base ≤ w ∧ w < o + base + 3 * W ∧ (w - (o + base)) % 3 = 0) ∨
        (cb ≤ w ∧ w < cb + W)))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
      ((o + base ≤ w ∧ w < o + base + 3 * k ∧ (w - (o + base)) % 3 = 0) ∨ (cb ≤ w ∧ w < cb + k))))
    (fun k hk ↦ ?_) ?_ ?_
  all_goals ev_simp [he₁, he₂, he₃, he₄]
  all_goals first
    | le_tac
    | exact CleanJ.weaken CleanJ.mx (Know.Le.refl _) (by ev_simp [he₂, he₃, he₄]; le_tac)

/-- `ventCorrectAt`, phase corrections under records, keeps every state. -/
theorem ventCorrectAt_clean (env : VarEnv) (o : Nat) (e₁ e₂ e₃ e₄ e₅ : GExpr) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "ventCorrectAt" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      K := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  exact CleanJ.forRange_le (fun _ ↦ K)
    (fun _ _ ↦ CleanJ.cifK (CleanJ.Rz (Know.Le.refl _)) (Know.Le.refl _) (Know.Le.refl _))
    (Know.Le.refl _) (Know.Le.refl _)

/-- `scatterBand` ends with the accumulator's `maskBits` data lanes forgotten. -/
theorem scatterBand_clean (env : VarEnv) (o A M : Nat)
    (hA : (GExpr.var "accBase").eval env ae = A) (hM : (GExpr.var "maskBits").eval env ae = M)
    (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "scatterBand" [] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + A ≤ w ∧ w < o + A + 3 * M ∧ (w - (o + A)) % 3 = 1))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
      (o + A ≤ w ∧ w < o + A + 3 * k ∧ (w - (o + A)) % 3 = 1))) (fun k hk ↦ ?_) ?_ ?_
  all_goals ev_simp at hA hM ⊢
  all_goals (try simp only [List.nil_append] at *)
  all_goals first
    | le_tac
    | (simp only [hM]; first | done | exact Know.Le.refl _)
    | (refine CleanJ.H ?_ ?_ <;> ev_simp <;> rw [hA] <;> know_tac)

/-- The agreements a power product leaves: entry `B + 2^j` agrees with address wire `A + j` for
`j < m`; elsewhere those of `P`. -/
def powPars (A B : Nat) (P : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0 => P
  | m + 1 => fun x ↦ if x = B + 2 ^ m then some (A + m) else powPars A B P m x

/-- An agreement of `powPars` is that of a power-of-two entry or one of `P`. -/
theorem powPars_mem {A B : Nat} {P : Nat → Option Nat} {x y : Nat} :
    ∀ {m : Nat}, powPars A B P m x = some y → (∃ j < m, x = B + 2 ^ j ∧ y = A + j) ∨ P x = some y
  | 0, h => Or.inr h
  | m + 1, h => by
    simp only [powPars] at h
    split_ifs at h with hx
    · cases h; exact Or.inl ⟨m, by omega, hx, rfl⟩
    · rcases powPars_mem h with ⟨j, hj, h1, h2⟩ | h
      · exact Or.inl ⟨j, by omega, h1, h2⟩
      · exact Or.inr h

/-- An agreement of `powPars` avoids a wire that no entry `B + 2^j`, no address wire `A + j` and
no agreement of `P` touches. -/
theorem powPars_ne {A B t m : Nat} {P : Nat → Option Nat} {x y : Nat}
    (h : powPars A B P m x = some y) (hP : P x = some y → x ≠ t ∧ y ≠ t)
    (hB : ∀ j < m, B + 2 ^ j ≠ t) (hA : ∀ j < m, A + j ≠ t) : x ≠ t ∧ y ≠ t := by
  rcases powPars_mem h with ⟨j, hj, rfl, rfl⟩ | hp
  · exact ⟨hB j hj, hA j hj⟩
  · exact hP hp

/-- The power-product state: the first `m` entries of the band at `B` forgotten, entry `B` at `1`,
the agreements `P`. -/
def ppSt (K : Know) (B m : Nat) (P : Nat → Option Nat) : Know :=
  ⟨((K.forget (fun w ↦ decide (B ≤ w ∧ w < B + m))).setBit B true).bits, P⟩

/-- The bits of the power-product state. -/
theorem ppSt_bits {K : Know} {B m : Nat} {P : Nat → Option Nat} {w : Nat} {c : Bool} :
    (ppSt K B m P).bits w = some c ↔ (w = B ∧ c = true) ∨ (w ≠ B ∧ ¬(B ≤ w ∧ w < B + m) ∧
      K.bits w = some c) := by
  simp only [ppSt, Know.setBit_bits, Know.forget_bits, decide_eq_false_iff_not]

/-- The agreements of the power-product state are `P`. -/
theorem ppSt_pars {K : Know} {B m : Nat} {P : Nat → Option Nat} : (ppSt K B m P).pars = P := rfl

/-- **`powerProduct k`** from a band at `0`: every Toffoli is clean; the band's first entry ends at
`1`, entry `B + 2^j` agrees with address wire `A + j`, and the other entries are forgotten (`ppSt`). -/
theorem powerProduct_core (env : VarEnv) (o k A B : Nat) (e₁ e₂ e₃ : GExpr)
    (he₁ : e₁.eval env ae = k) (he₂ : e₂.eval env ae = A) (he₃ : e₃.eval env ae = B)
    (hk : 1 ≤ k) (hAB : A + k ≤ B) (K : Know) (P₀ : Nat → Option Nat)
    (hK : ZeroOn K (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ k)))
    (hP₀ : ∀ x y, P₀ x = some y → K.pars x = some y ∧ ¬(o + B ≤ x ∧ x < o + B + 2 ^ k) ∧
      ¬(o + B ≤ y ∧ y < o + B + 2 ^ k)) :
    CleanJ abSourceGadgets ae dim env o K (.call "powerProduct" [e₁, e₂, e₃] MapExpr.idM)
      (ppSt K (o + B) (2 ^ k) (powPars (o + A) (o + B) P₀ k)) := by
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hz : ∀ w, o + B ≤ w → w < o + B + 2 ^ k → K.bits w = some false := fun w h1 h2 ↦
    hK w (by simp only [decide_eq_true_eq]; omega)
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := ppSt K (o + B) 1 P₀) (CleanJ.X ?_ ?_)
    (CleanJ.seq (K₁ := ppSt K (o + B) 2 (powPars (o + A) (o + B) P₀ 1)) (CleanJ.CX ?_ ?_)
      (CleanJ.forRange_le (fun j ↦ ppSt K (o + B) (2 ^ (1 + j)) (powPars (o + A) (o + B) P₀ (1 + j)))
        (fun j hj ↦ ?_) ?_ ?_))
  -- X on entry 0
  · ev_simp [he₃]
    intro w c hw
    rcases ppSt_bits.mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨rfl, hz _ le_rfl (by omega)⟩
    · exact Or.inr ⟨h1, h3⟩
  · ev_simp [he₃]
    intro x y hx
    obtain ⟨h1, h2, h3⟩ := hP₀ x y hx
    exact ⟨by omega, by omega, h1⟩
  -- the copy of address wire 0 onto entry 1
  · ev_simp [he₂, he₃]
    intro w b hw
    rcases ppSt_bits.mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨by omega, ppSt_bits.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨by omega, ppSt_bits.mpr (Or.inr ⟨h1, by omega, h3⟩)⟩
  · ev_simp [he₂, he₃]
    intro x y hx
    rw [ppSt_pars] at hx
    simp only [powPars, pow_zero, add_zero] at hx
    split_ifs at hx with hx1
    · cases hx
      exact Or.inl ⟨hx1, rfl, by omega, ppSt_bits.mpr (Or.inr ⟨by omega, by omega, hz _ (by omega)
        (by omega)⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := hP₀ x y hx
      exact Or.inr ⟨hx1, by omega, hx⟩
  -- the loop over address wires `1 ≤ i < k`
  · ev_simp [he₁, he₂, he₃] at hj ⊢
    have hpk : 2 * 2 ^ (1 + j) ≤ 2 ^ k := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 : 2 ≤ 2 ^ (1 + j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (1 + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlow : ∀ j' < 1 + j + 1, 2 ^ j' ≤ 2 ^ (1 + j) := fun j' hj' ↦
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlow' : ∀ j' < 1 + j, 2 ^ j' < 2 ^ (1 + j) := fun j' hj' ↦
      Nat.pow_lt_pow_right (by norm_num) hj'
    refine CleanJ.seq (K₁ := ppSt K (o + B) (2 ^ (1 + j) + 1) (powPars (o + A) (o + B) P₀ (1 + j + 1)))
      (CleanJ.CX ?_ ?_)
      (CleanJ.forRange_le (fun s ↦ ppSt K (o + B) (2 ^ (1 + j) + 1 + s)
          (powPars (o + A) (o + B) P₀ (1 + j + 1))) (fun s hs ↦ ?_) ?_ ?_)
    -- the copy of address wire `i` onto entry `2^i`
    · ev_simp
      intro w b hw
      rcases ppSt_bits.mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr ⟨by omega, ppSt_bits.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inr ⟨by omega, ppSt_bits.mpr (Or.inr ⟨h1, by omega, h3⟩)⟩
    · ev_simp
      intro x y hx
      rw [ppSt_pars] at hx
      simp only [powPars] at hx
      split_ifs at hx with hx1
      · cases hx
        exact Or.inl ⟨by omega, by omega, by omega, ppSt_bits.mpr (Or.inr ⟨by omega, by omega,
          hz _ (by omega) (by omega)⟩)⟩
      · refine Or.inr ⟨by omega, ?_, by rw [ppSt_pars]; exact hx⟩
        refine (powPars_ne hx (fun hp ↦ ?_) (fun j' hj' ↦ ?_) (fun j' hj' ↦ ?_)).2
        · obtain ⟨-, h2, h3⟩ := hP₀ x y hp; exact ⟨by omega, by omega⟩
        · have := hlow' j' hj'; omega
        · omega
    -- the Toffolis onto the entries `S + 2^i`, `1 ≤ S < 2^i`
    · ev_simp at hs ⊢
      refine CleanJ.CCX ?_ ?_ ?_ ?_ ?_ ?_
      all_goals ev_simp
      · omega
      · omega
      · omega
      · exact ppSt_bits.mpr (Or.inr ⟨by omega, by omega, hz _ (by omega) (by omega)⟩)
      · intro w c hw
        rcases ppSt_bits.mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact ⟨by omega, ppSt_bits.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨by omega, ppSt_bits.mpr (Or.inr ⟨h1, by omega, h3⟩)⟩
      · intro x y hx
        rw [ppSt_pars] at hx
        have hne := powPars_ne (t := o + (B + (1 + s) + 2 ^ (1 + j))) hx (fun hp ↦ ?_)
          (fun j' hj' ↦ ?_) (fun j' hj' ↦ ?_)
        · exact ⟨hne.1, hne.2, by rw [ppSt_pars]; exact hx⟩
        all_goals first
          | (obtain ⟨-, h2, h3⟩ := hP₀ x y hp; exact ⟨by omega, by omega⟩)
          | (have := hlow j' hj'; omega)
    · exact Know.Le.refl _
    · ev_simp
      rw [show 2 ^ (1 + j) + 1 + (2 ^ (1 + j) - 1) = 2 ^ (1 + (j + 1)) by
        rw [show 1 + (j + 1) = (1 + j) + 1 by omega, pow_succ]; omega,
        show 1 + j + 1 = 1 + (j + 1) by omega]
      exact Know.Le.refl _
  · simp only [Nat.add_zero, pow_one]
    exact Know.Le.refl _
  · ev_simp [he₁]
    rw [show 1 + (k - 1) = k by omega]
    exact Know.Le.refl _

/-- The entries `B + 2^j`, `j < m`, of a band at `B`. -/
def powBelow (B : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, w => powBelow B m w || decide (w = B + 2 ^ m)

/-- `powBelow B (m + 1)` adds entry `B + 2^m`. -/
theorem powBelow_succ (B m w : Nat) :
    powBelow B (m + 1) w = (powBelow B m w || decide (w = B + 2 ^ m)) := rfl

/-- `powBelow B m w` holds exactly at the entries `B + 2^j`, `j < m`. -/
theorem powBelow_iff {B m w : Nat} : powBelow B m w = true ↔ ∃ j < m, w = B + 2 ^ j := by
  induction m with
  | zero => simp [powBelow]
  | succ m ih =>
    rw [powBelow_succ, Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨m, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j = m
      · exact Or.inr (by rw [h])
      · exact Or.inl ⟨j, by omega, rfl⟩

/-- `powBelow B m` holds at `B + 2^j` for `j < m`. -/
theorem powBelow_pow {B m j : Nat} (hj : j < m) : powBelow B m (B + 2 ^ j) = true :=
  powBelow_iff.mpr ⟨j, hj, rfl⟩

/-- `powBelow B m` does not hold at `B + 2^m`. -/
theorem powBelow_pow_self (B m : Nat) : powBelow B m (B + 2 ^ m) = false := by
  rw [← Bool.not_eq_true, powBelow_iff]
  rintro ⟨j, hj, h⟩
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hj
  omega

/-- `powBelow B m` does not hold at `B`. -/
theorem powBelow_base (B m : Nat) : powBelow B m B = false := by
  rw [← Bool.not_eq_true, powBelow_iff]
  rintro ⟨j, hj, h⟩
  have := Nat.one_le_two_pow (n := j)
  omega

/-- `powBelow B m` does not hold strictly between two consecutive power-of-two entries. -/
theorem powBelow_between {B m n w : Nat} (h1 : B + 2 ^ n < w) (h2 : w < B + 2 ^ (n + 1)) :
    powBelow B m w = false := by
  rw [← Bool.not_eq_true, powBelow_iff]
  rintro ⟨j, hj, rfl⟩
  have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (show 2 ^ n < 2 ^ j by omega)
  have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (show 2 ^ j < 2 ^ (n + 1) by omega)
  omega

/-- Every entry where `powBelow B m` holds lies strictly inside `[B, B + 2^m)`. -/
theorem powBelow_lt {B m w : Nat} (h : powBelow B m w = true) : B < w ∧ w < B + 2 ^ m := by
  obtain ⟨j, hj, rfl⟩ := powBelow_iff.mp h
  have := Nat.one_le_two_pow (n := j)
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hj
  omega

/-- The records of the first `i` levels of a power-product release. -/
theorem release_rec (k i : Nat) (hi : i ≤ k) : (2 ^ i - 1) * 2 ^ (k - i) = 2 ^ k - 2 ^ (k - i) := by
  rw [Nat.sub_mul, one_mul, ← pow_add, show i + (k - i) = k by omega]

/-- `2^(k - i) + i ≤ 2^k` for `i ≤ k`. -/
theorem rel_c_bound (k i : Nat) (hi : i ≤ k) : 2 ^ (k - i) + i ≤ 2 ^ k := by
  have h1 := release_rec k i hi
  have h2 : i ≤ 2 ^ i - 1 := by have := Nat.lt_two_pow_self (n := i); omega
  have h3 : 1 ≤ 2 ^ (k - i) := Nat.one_le_two_pow
  have h4 : i * 1 ≤ (2 ^ i - 1) * 2 ^ (k - i) := Nat.mul_le_mul h2 h3
  have h5 : 2 ^ (k - i) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The state of a release's first phase after `i` levels and `s` entries of level `k - 1 - i`:
the entries reset so far and the records used so far are forgotten, the entries known at `0`. -/
def relSt (K : Know) (B k cb i s : Nat) : Know :=
  (K.forget (fun w ↦ decide ((B + 2 ^ (k - i) < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨
      (B + 2 ^ (k - 1 - i) + 1 ≤ w ∧ w < B + 2 ^ (k - 1 - i) + 1 + s) ∨
      (cb ≤ w ∧ w < cb + (2 ^ k - 2 ^ (k - i) - i) + s)))).zeroOn
    (fun w ↦ decide ((B + 2 ^ (k - i) < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨
      (B + 2 ^ (k - 1 - i) + 1 ≤ w ∧ w < B + 2 ^ (k - 1 - i) + 1 + s)))

/-- A level of a release ends where the next begins. -/
theorem relSt_succ (K : Know) (B k cb i : Nat) (hi : i < k) :
    relSt K B k cb (i + 1) 0 = relSt K B k cb i (2 ^ (k - 1 - i) - 1) := by
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
    rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
  have hm : k - (i + 1) = k - 1 - i := by omega
  have hc := rel_c_bound k i (by omega)
  have hle : 2 ^ (k - i) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm1 : 1 ≤ 2 ^ (k - 1 - i) := Nat.one_le_two_pow
  have hL : ∀ w, ((B + 2 ^ (k - (i + 1)) < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨
      (B + 2 ^ (k - 1 - (i + 1)) + 1 ≤ w ∧ w < B + 2 ^ (k - 1 - (i + 1)) + 1 + 0)) ↔
      ((B + 2 ^ (k - i) < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨
      (B + 2 ^ (k - 1 - i) + 1 ≤ w ∧ w < B + 2 ^ (k - 1 - i) + 1 + (2 ^ (k - 1 - i) - 1))) := by
    intro w
    rw [hm]
    constructor
    · rintro (⟨h1, h3, h4⟩ | h)
      · by_cases hw : B + 2 ^ (k - i) < w
        · exact Or.inl ⟨hw, h3, h4⟩
        · by_cases hw' : w = B + 2 ^ (k - i)
          · subst hw'
            exfalso
            by_cases hik : 0 < i
            · rw [powBelow_pow (by omega)] at h4; exact absurd h4 (by decide)
            · rw [show k - i = k by omega] at h3; omega
          · exact Or.inr ⟨by omega, by omega⟩
      · omega
    · rintro (⟨h1, h3, h4⟩ | ⟨h1, h3⟩)
      · exact Or.inl ⟨by omega, h3, h4⟩
      · refine Or.inl ⟨by omega, by omega, powBelow_between (n := k - 1 - i) (by omega) ?_⟩
        rw [show k - 1 - i + 1 = k - i by omega]; omega
  have hR : ∀ w, (cb ≤ w ∧ w < cb + (2 ^ k - 2 ^ (k - (i + 1)) - (i + 1)) + 0) ↔
      (cb ≤ w ∧ w < cb + (2 ^ k - 2 ^ (k - i) - i) + (2 ^ (k - 1 - i) - 1)) := by
    intro w; simp only [hm]; omega
  unfold relSt
  congr 2
  · funext w
    simp only [decide_eq_decide]
    exact hL w
  · funext w
    simp only [decide_eq_decide]
    rw [← or_assoc, ← or_assoc, hL w, hR w]

/-- The state of a release's second phase after `i` address wires. -/
def relSt2 (K : Know) (B k cb i : Nat) : Know :=
  (K.forget (fun w ↦ decide ((B + 1 < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨
      (cb ≤ w ∧ w < cb + (2 ^ k - 1 - k)) ∨ powBelow B i w = true))).zeroOn
    (fun w ↦ decide ((B + 1 < w ∧ w < B + 2 ^ k ∧ powBelow B k w = false) ∨ powBelow B i w = true))

/-- The record of entry `s` of level `k - 1 - i` is still at `0`. -/
theorem relSt_rec (K : Know) (B k cb i s : Nat) (hi : i < k) (hs : s < 2 ^ (k - 1 - i) - 1)
    (hcb : B + 2 ^ k ≤ cb) (hrec : ZeroOn K (fun w ↦ decide (cb ≤ w ∧ w < cb + (2 ^ k - k - 1)))) :
    (relSt K B k cb i s).bits (cb + (2 ^ k - 2 ^ (k - i) - i) + s) = some false := by
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
    rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
  have hmlt : k - 1 - i < 2 ^ (k - 1 - i) := Nat.lt_two_pow_self
  have hc := rel_c_bound k i (by omega)
  simp only [relSt, Know.zeroOn_bits, Know.forget_bits, decide_eq_false_iff_not,
    decide_eq_true_eq]
  refine Or.inr ⟨by omega, by omega, hrec _ (by simp only [decide_eq_true_eq]; omega)⟩

/-- One entry of a release's first phase: entry `B + 2^(k-1-i) + 1 + s` is reset into its record. -/
theorem relSt_le (K : Know) (B k cb i s : Nat) (hi : i < k) (hs : s < 2 ^ (k - 1 - i) - 1)
    (hcb : B + 2 ^ k ≤ cb) :
    (relSt K B k cb i (s + 1)).Le (((relSt K B k cb i s).forget (fun w ↦
      decide (w = B + 2 ^ (k - 1 - i) + 1 + s ∨ w = cb + (2 ^ k - 2 ^ (k - i) - i) + s))).setBit
        (B + 2 ^ (k - 1 - i) + 1 + s) false) := by
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
    rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
  have hle : 2 ^ (k - i) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc := rel_c_bound k i (by omega)
  simp only [relSt]
  le_tac

/-- **`powerProductRelease k`** from a band with first entry `1` and entry `B + 2^j` agreeing with
address wire `A + j`, with its records at `0`: every Toffoli is clean, and the band returns to `0`,
band and records forgotten otherwise. -/
theorem release_clean (env : VarEnv) (o k A B cb : Nat) (e₁ e₂ e₃ e₄ : GExpr)
    (he₁ : e₁.eval env ae = k) (he₂ : e₂.eval env ae = A) (he₃ : e₃.eval env ae = B)
    (he₄ : e₄.eval env ae = cb) (hk : 1 ≤ k) (hAB : A + k ≤ B) (hcb : o + B + 2 ^ k ≤ cb)
    (K : Know) (hB : K.bits (o + B) = some true)
    (hpow : ∀ j < k, K.pars (o + B + 2 ^ j) = some (o + A + j))
    (hrec : ZeroOn K (fun w ↦ decide (cb ≤ w ∧ w < cb + (2 ^ k - k - 1)))) :
    CleanJ abSourceGadgets ae dim env o K
      (.call "powerProductRelease" [e₁, e₂, e₃, e₄] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o + B ≤ w ∧ w < o + B + 2 ^ k) ∨
        (cb ≤ w ∧ w < cb + (2 ^ k - k - 1))))).zeroOn
        (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ k))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := relSt K (o + B) k cb k 0)
    (CleanJ.forRange_le (fun i ↦ relSt K (o + B) k cb i 0) (fun i hi ↦ ?_) ?_ ?_)
    (CleanJ.seq (K₁ := relSt2 K (o + B) k cb k)
      (CleanJ.forRange_le (fun i ↦ relSt2 K (o + B) k cb i) (fun i hi ↦ ?_) ?_ ?_)
      (CleanJ.X ?_ ?_))
  -- phase one: level `k - 1 - i`
  · ev_simp [he₁] at hi ⊢
    refine CleanJ.forRange_le (fun s ↦ relSt K (o + B) k cb i s) (fun s hs ↦ ?_) (Know.Le.refl _)
      ?_
    · ev_simp [he₁] at hs
      have hc := rel_c_bound k i (by omega)
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
        rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
      have hle : 2 ^ (k - i) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact CleanJ.weaken (CleanJ.hmrz (e := o + B + 2 ^ (k - 1 - i) + 1 + s)
          (rr := cb + (2 ^ k - 2 ^ (k - i) - i) + s)
          (by ev_simp [he₁, he₃]; omega)
          (by ev_simp [he₁, he₄]; rw [release_rec k i (by omega)]; omega)
          (by ev_simp [he₁, he₂, he₃]; omega)
          (relSt_rec K (o + B) k cb i s hi hs hcb hrec) (by omega))
        (Know.Le.refl _) (relSt_le K (o + B) k cb i s hi hs hcb)
    · ev_simp [he₁]
      rw [relSt_succ K (o + B) k cb i hi]
      exact Know.Le.refl _
  -- the ends of phase one
  · simp only [relSt, Nat.sub_zero]
    le_tac
  · ev_simp [he₁]
    exact Know.Le.refl _
  -- phase two: the copy of address wire `i` is undone, entry `2^i` returns to `0`
  · ev_simp [he₁] at hi ⊢
    have h1 : powBelow (o + B) k (o + (B + 2 ^ i)) = true := by
      rw [show o + (B + 2 ^ i) = o + B + 2 ^ i by omega]; exact powBelow_pow hi
    have h2 : powBelow (o + B) i (o + (B + 2 ^ i)) = false := by
      rw [show o + (B + 2 ^ i) = o + B + 2 ^ i by omega]; exact powBelow_pow_self _ _
    have h3 : K.pars (o + (B + 2 ^ i)) = some (o + (A + i)) := by
      rw [show o + (B + 2 ^ i) = o + B + 2 ^ i by omega, show o + (A + i) = o + A + i by omega]
      exact hpow i hi
    have h4 : powBelow (o + B) i (o + (A + i)) = false := by
      rw [← Bool.not_eq_true]; intro h; have := (powBelow_lt h).1; omega
    have hpk : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi
    have hi1 := Nat.one_le_two_pow (n := i)
    refine CleanJ.CX ?_ ?_
    · ev_simp [he₂, he₃]
      intro w b hw
      by_cases hwt : w = o + (B + 2 ^ i)
      · subst hwt
        simp only [relSt2, powBelow_succ, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_true,
          decide_eq_true_eq, decide_eq_false_iff_not] at hw
        refine Or.inl ⟨rfl, ?_, by omega, ?_⟩
        · rcases hw with ⟨-, rfl⟩ | ⟨h, -⟩
          · rfl
          · exact absurd (Or.inr (Or.inr (by omega))) h
        · simp only [relSt2, Know.zeroOn_pars, Know.forget_pars, decide_eq_false_iff_not, h1, h2,
            h4]
          have hk1 := Nat.one_le_two_pow (n := k)
          refine ⟨?_, ?_, h3⟩ <;> simp only [h1, h2, h4, not_or, not_and, Bool.true_eq_false,
            Bool.false_eq_true, false_and, and_false, or_false, false_or, not_false_eq_true,
            true_and, and_true, not_lt, not_le] <;> omega
      · refine Or.inr ⟨hwt, ?_⟩
        revert hw
        simp only [relSt2, powBelow_succ, Bool.or_eq_true]
        revert w b
        know_tac
    · ev_simp [he₂, he₃]
      simp only [relSt2, powBelow_succ, Bool.or_eq_true]
      intro x y hx
      refine Or.inr ?_
      revert hx
      revert x y
      know_tac
  · simp only [relSt, relSt2, Nat.sub_self, pow_zero, powBelow]
    le_tac
  · ev_simp [he₁]
    exact Know.Le.refl _
  -- the last `X` returns entry `0` to `0`
  · ev_simp [he₃]
    have hk1 := Nat.one_le_two_pow (n := k)
    have hb1 : powBelow (o + B) k (o + B + 1) = true := by
      have := powBelow_pow (B := o + B) (m := k) (j := 0) (by omega); simpa using! this
    intro w c hw
    simp only [Know.zeroOn_bits, Know.forget_bits, decide_eq_true_eq, decide_eq_false_iff_not]
      at hw
    by_cases hwB : w = o + B
    · subst hwB
      refine Or.inl ⟨rfl, ?_⟩
      rcases hw with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp only [relSt2, Know.zeroOn_bits, Know.forget_bits, decide_eq_true_eq,
          decide_eq_false_iff_not, powBelow_base, Bool.not_true, Bool.false_eq_true]
        refine Or.inr ⟨?_, ?_, hB⟩ <;> simp only [powBelow_base, not_or, not_and, not_lt, not_le,
          Bool.false_eq_true, and_false, false_and, or_false, false_or, not_false_eq_true,
          and_true, true_and] <;> omega
      · exact absurd ⟨le_rfl, by have := Nat.one_le_two_pow (n := k); omega⟩ h
    · refine Or.inr ⟨hwB, ?_⟩
      simp only [relSt2, Know.zeroOn_bits, Know.forget_bits, decide_eq_true_eq,
        decide_eq_false_iff_not]
      rcases hw with ⟨hb, rfl⟩ | ⟨hn, hv⟩
      · cases hp : powBelow (o + B) k w
        · refine Or.inl ⟨Or.inl ⟨?_, by omega, rfl⟩, rfl⟩
          by_contra hlt
          have : w = o + B + 1 := by omega
          rw [this, hb1] at hp; exact absurd hp (by decide)
        · exact Or.inl ⟨Or.inr rfl, rfl⟩
      · have hp : powBelow (o + B) k w = false := by
          rw [← Bool.not_eq_true]; intro h; have := powBelow_lt h; omega
        refine Or.inr ⟨?_, ?_, hv.2⟩ <;> simp only [hp, not_or, not_and, not_lt, not_le,
          Bool.false_eq_true, and_false, false_and, or_false, false_or, not_false_eq_true,
          and_true, true_and] <;> omega
  · ev_simp [he₃]
    have hk1 := Nat.one_le_two_pow (n := k)
    intro x y hx
    simp only [Know.zeroOn_pars, Know.forget_pars, decide_eq_false_iff_not] at hx
    obtain ⟨hx1, hy1, hv⟩ := hx
    have hpx : powBelow (o + B) k x = false := by
      rw [← Bool.not_eq_true]; intro h; have := powBelow_lt h; omega
    have hpy : powBelow (o + B) k y = false := by
      rw [← Bool.not_eq_true]; intro h; have := powBelow_lt h; omega
    refine ⟨by omega, by omega, ?_⟩
    simp only [relSt2, Know.zeroOn_pars, Know.forget_pars, decide_eq_false_iff_not]
    refine ⟨?_, ?_, hv⟩ <;> simp only [hpx, hpy, not_or, not_and, not_lt, not_le,
      Bool.false_eq_true, and_false, false_and, or_false, false_or, not_false_eq_true,
      and_true, true_and] <;> omega


/-- Entry `B + 2^j` (`j < m`) agrees with `A + j`. -/
theorem powPars_at {A B : Nat} {P : Nat → Option Nat} {j : Nat} :
    ∀ {m : Nat}, j < m → powPars A B P m (B + 2 ^ j) = some (A + j)
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    simp only [powPars]
    by_cases hj : j = m
    · subst hj; simp
    · have hne : B + 2 ^ j ≠ B + 2 ^ m := by
        intro e
        have := Nat.pow_right_injective (le_refl 2) (show 2 ^ j = 2 ^ m by omega)
        exact hj this
      rw [ite_eq_right hne]
      exact powPars_at (by omega)

/-- Away from the power-of-two entries, `powPars` is `P`. -/
theorem powPars_of_ne {A B : Nat} {P : Nat → Option Nat} {x : Nat} :
    ∀ {m : Nat}, (∀ j < m, x ≠ B + 2 ^ j) → powPars A B P m x = P x
  | 0, _ => rfl
  | m + 1, h => by
    simp only [powPars]
    rw [ite_eq_right (h m (by omega))]
    exact powPars_of_ne (fun j hj ↦ h j (by omega))

/-- From `B + 2^m` on, `powPars` is `P`. -/
theorem powPars_of_ge {A B : Nat} {P : Nat → Option Nat} {x : Nat} :
    ∀ {m : Nat}, B + 2 ^ m ≤ x → powPars A B P m x = P x
  | 0, _ => rfl
  | m + 1, h => by
    simp only [powPars]
    have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [ite_eq_right (by omega)]
    exact powPars_of_ge (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ m); omega)

/-- A power product keeps the wires outside its band at `0`. -/
theorem zeroOn_ppSt {S : Know} {Z : Nat → Bool} {B m : Nat} {P : Nat → Option Nat}
    (h : ZeroOn S Z) (hm : 1 ≤ m) (hB : ∀ w, Z w = true → ¬(B ≤ w ∧ w < B + m)) :
    ZeroOn (ppSt S B m P) Z :=
  fun w hw ↦ ppSt_bits.mpr (Or.inr ⟨fun e ↦ hB w hw ⟨by omega, by omega⟩, hB w hw, h w hw⟩)

/-- After a power product, the band's first entry is at `1`. -/
theorem ppSt_bits_base {S : Know} {B m : Nat} {P : Nat → Option Nat} :
    (ppSt S B m P).bits B = some true :=
  ppSt_bits.mpr (Or.inl ⟨rfl, rfl⟩)

/-- A power product agrees with its start above the band. -/
theorem Agree.ppSt {T : Nat} {R : Nat → Bool} {K S : Know} {A B k : Nat} (h : Agree T R K S)
    (hBT : B + 2 ^ k ≤ T) :
    Agree T R K (ppSt S B (2 ^ k) (powPars A B
      (S.forget (fun w ↦ decide (B ≤ w ∧ w < B + 2 ^ k))).pars k)) := by
  have := Nat.one_le_two_pow (n := k)
  refine ⟨fun w c h1 h2 h3 ↦ ppSt_bits.mpr (Or.inr ⟨by omega, by omega, h.1 w c h1 h2 h3⟩),
    fun x y h1 h2 h3 h4 h5 ↦ ?_⟩
  rw [ppSt_pars, powPars_of_ge (by omega)]
  exact Know.pars_forget (h.2 x y h1 h2 h3 h4 h5) (by simp; omega) (by simp; omega)

/-! ### Two power products side by side

The split lookups run a power product on `[B, B + 2^h)` from address wires `A`, then one on
`[B', B' + 2^m)`, `B' = B + 2^h`, from address wires `A₂`, a loop of controlled phases, and the two
releases.  The facts each release needs survive the other power product (`two_bits_B`, `two_pars_1`,
`two_bits_B'`, `two_pars_2`); `halfPair_open` runs the two power products, `halfPair_close` the two
releases, after which the state has the lanes it had at `0` and agrees with the start above the
bands and outside the two record sets. -/

/-- Two bands side by side cover no more than one band twice as wide. -/
theorem half_pow_le (w : Nat) (hw : 2 ≤ w) : 2 ^ (w / 2) + 2 ^ (w - w / 2) ≤ 2 ^ w := by
  have a : 2 ^ (w / 2) ≤ 2 ^ (w - w / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 2 ^ (w - w / 2) * 2 ≤ 2 ^ w := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

section Two

variable {C : Know} {A B A₂ B' h m : Nat}

/-- The state after the first power product. -/
abbrev twoSt₁ (C : Know) (A B h : Nat) : Know :=
  ppSt C B (2 ^ h) (powPars A B (C.forget (fun w ↦ decide (B ≤ w ∧ w < B + 2 ^ h))).pars h)

/-- The state after the second power product. -/
abbrev twoSt₂ (C : Know) (A B A₂ B' h m : Nat) : Know :=
  ppSt (twoSt₁ C A B h) B' (2 ^ m) (powPars A₂ B'
    ((twoSt₁ C A B h).forget (fun w ↦ decide (B' ≤ w ∧ w < B' + 2 ^ m))).pars m)

/-- After both power products, the first band's first entry is at `1`. -/
theorem two_bits_B (hB' : B' = B + 2 ^ h) : (twoSt₂ C A B A₂ B' h m).bits B = some true := by
  have := Nat.one_le_two_pow (n := h)
  exact ppSt_bits.mpr (Or.inr ⟨by omega, by omega, ppSt_bits_base⟩)

/-- After both power products, the second band's first entry is at `1`. -/
theorem two_bits_B' : (twoSt₂ C A B A₂ B' h m).bits B' = some true := ppSt_bits_base

/-- After both power products, entry `B + 2^j` of the first band still agrees with address wire `A +
j`. -/
theorem two_pars_1 (hB' : B' = B + 2 ^ h) (hAB : A + h ≤ B) :
    ∀ j < h, (twoSt₂ C A B A₂ B' h m).pars (B + 2 ^ j) = some (A + j) := by
  intro j hj
  have h1 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj
  have h2 := Nat.one_le_two_pow (n := j)
  rw [ppSt_pars, powPars_of_ne (fun j' hj' ↦ by
    have := Nat.one_le_two_pow (n := j'); omega)]
  refine Know.pars_forget ?_ (by simp; omega) (by simp; omega)
  rw [ppSt_pars]
  exact powPars_at hj

/-- After both power products, entry `B' + 2^j` of the second band agrees with address wire `A₂ +
j`. -/
theorem two_pars_2 : ∀ j < m, (twoSt₂ C A B A₂ B' h m).pars (B' + 2 ^ j) = some (A₂ + j) := by
  intro j hj
  rw [ppSt_pars]
  exact powPars_at hj

/-- Both power products keep the wires outside the two bands at `0`. -/
theorem zeroOn_twoSt₂ {Z : Nat → Bool} (hC : ZeroOn C Z) (hB' : B' = B + 2 ^ h)
    (hZ : ∀ w, Z w = true → ¬(B ≤ w ∧ w < B' + 2 ^ m)) : ZeroOn (twoSt₂ C A B A₂ B' h m) Z := by
  have h1 := Nat.one_le_two_pow (n := h)
  have h2 := Nat.one_le_two_pow (n := m)
  exact zeroOn_ppSt (zeroOn_ppSt hC h1 (fun w hw ↦ by have := hZ w hw; omega)) h2
    (fun w hw ↦ by have := hZ w hw; omega)

/-- Both power products keep an agreement with the start above the two bands. -/
theorem Agree.twoSt₂ {T : Nat} {R : Nat → Bool} {K : Know} (hA : Agree T R K C)
    (hB' : B' = B + 2 ^ h) (hT : B' + 2 ^ m ≤ T) : Agree T R K (twoSt₂ C A B A₂ B' h m) := by
  have := Nat.one_le_two_pow (n := m)
  exact Agree.ppSt (Agree.ppSt hA (by omega)) hT

end Two

/-- The controlled phases between the two bands of a split lookup keep every state: each is a
branch on a record over a controlled `Rz` from the low band onto the high band. -/
macro "pair_loop" : tactic => `(tactic| (
  refine CleanJ.loop_const (fun _ hmL ↦ CleanJ.loop_const (fun _ hmH ↦ CleanJ.cifPar
    (CleanJ.loop_const (fun _ _ ↦ CleanJ.ite ?_))))
  split
  · refine CleanJ.cifK (CleanJ.cRz ?_ (Know.Le.refl _)) (Know.Le.refl _) (Know.Le.refl _)
    ev_simp at hmL hmH ⊢
    omega
  · exact CleanJ.skip (Know.Le.refl _)))

/-- **The two power products of a split lookup**: from a start `K` with both bands at `0`, the
power products on `[o + B, o + B + 2^h)` and on `[o + B', o + B' + 2^m)` end in `twoSt₂`. -/
theorem halfPair_open (env : VarEnv) (o h m A B A₂ B' : Nat) (e₁ e₂ e₃ e₄ e₅ e₆ : GExpr)
    (he₁ : e₁.eval env ae = h) (he₂ : e₂.eval env ae = A) (he₃ : e₃.eval env ae = B)
    (he₄ : e₄.eval env ae = m) (he₅ : e₅.eval env ae = A₂) (he₆ : e₆.eval env ae = B')
    (hh : 1 ≤ h) (hm : 1 ≤ m) (hB' : B' = B + 2 ^ h) (hAB : A + h ≤ B) (hA₂ : A₂ + m ≤ B)
    (K K' : Know) (c : Circ) (hK : ZeroOn K (fun w ↦ decide (o + B ≤ w ∧ w < o + B' + 2 ^ m)))
    (hc : CleanJ abSourceGadgets ae dim env o (twoSt₂ K (o + A) (o + B) (o + A₂) (o + B') h m)
      c K') :
    CleanJ abSourceGadgets ae dim env o K
      (.seq (.call "powerProduct" [e₁, e₂, e₃] MapExpr.idM)
        (.seq (.call "powerProduct" [e₄, e₅, e₆] MapExpr.idM) c)) K' := by
  have p1 := Nat.one_le_two_pow (n := h)
  have p2 := Nat.one_le_two_pow (n := m)
  refine CleanJ.seq (powerProduct_core env o h A B e₁ e₂ e₃ he₁ he₂ he₃ hh hAB K _
    (zeroOn_mono hK (fun w hw ↦ by simp only [decide_eq_true_eq] at hw ⊢; omega))
    (fun x y hx ↦ by
      obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
      simp only [decide_eq_false_iff_not] at h1 h2
      exact ⟨h3, h1, h2⟩))
    (CleanJ.seq (powerProduct_core env o m A₂ B' e₄ e₅ e₆ he₄ he₅ he₆ hm (by omega) _ _
      (zeroOn_ppSt (zeroOn_mono hK (fun w hw ↦ by simp only [decide_eq_true_eq] at hw ⊢; omega))
        (Nat.one_le_two_pow) (fun w hw ↦ by simp only [decide_eq_true_eq] at hw; omega))
      (fun x y hx ↦ by
        obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
        simp only [decide_eq_false_iff_not] at h1 h2
        exact ⟨h3, h1, h2⟩)) hc)

/-- **The two releases of a split lookup**: from `twoSt₂` of a start `C` with the records at `0`,
the two releases (records from `c₁` and from `c₂`) end in a state that has every lane of `Z` at `0`
(`Z` holds no record) and agrees with `C` above `T` outside `R` (the records are in `R`); the rest
`c` of the gadget runs from there. -/
theorem halfPair_close (env : VarEnv) (o h m A B A₂ B' c₁ c₂ : Nat)
    (e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : GExpr) (he₁ : e₁.eval env ae = h) (he₂ : e₂.eval env ae = A)
    (he₃ : e₃.eval env ae = B) (he₄ : e₄.eval env ae = c₁) (hf₁ : f₁.eval env ae = m)
    (hf₂ : f₂.eval env ae = A₂) (hf₃ : f₃.eval env ae = B') (hf₄ : f₄.eval env ae = c₂)
    (hh : 1 ≤ h) (hm : 1 ≤ m) (hB' : B' = B + 2 ^ h) (hAB : A + h ≤ B) (hA₂ : A₂ + m ≤ B)
    (hc₁ : o + B' + 2 ^ m ≤ c₁) (hc₂ : c₁ + (2 ^ h - h - 1) ≤ c₂)
    (T : Nat) (Z R : Nat → Bool) (C K' : Know) (c : Circ) (hT : o + B' + 2 ^ m ≤ T)
    (hR : ∀ w, (c₁ ≤ w ∧ w < c₁ + (2 ^ h - h - 1)) ∨ (c₂ ≤ w ∧ w < c₂ + (2 ^ m - m - 1)) →
      R w = true)
    (hZ : ZeroOn C Z) (hZr : ∀ w, Z w = true → w < c₁)
    (hrec : ZeroOn C (fun w ↦ decide ((c₁ ≤ w ∧ w < c₁ + (2 ^ h - h - 1)) ∨
      (c₂ ≤ w ∧ w < c₂ + (2 ^ m - m - 1)))))
    (hc : ∀ S, ZeroOn S Z → Agree T R C S → CleanJ abSourceGadgets ae dim env o S c K') :
    CleanJ abSourceGadgets ae dim env o (twoSt₂ C (o + A) (o + B) (o + A₂) (o + B') h m)
      (.seq (.call "powerProductRelease" [e₁, e₂, e₃, e₄] MapExpr.idM)
        (.seq (.call "powerProductRelease" [f₁, f₂, f₃, f₄] MapExpr.idM) c)) K' := by
  have p1 := Nat.one_le_two_pow (n := h)
  have p2 := Nat.one_le_two_pow (n := m)
  have hrec' : ZeroOn (twoSt₂ C (o + A) (o + B) (o + A₂) (o + B') h m)
      (fun w ↦ decide ((c₁ ≤ w ∧ w < c₁ + (2 ^ h - h - 1)) ∨
        (c₂ ≤ w ∧ w < c₂ + (2 ^ m - m - 1)))) :=
    zeroOn_twoSt₂ hrec (by omega) (fun w hw ↦ by simp only [decide_eq_true_eq] at hw; omega)
  refine CleanJ.seq (release_clean env o h A B c₁ e₁ e₂ e₃ e₄ he₁ he₂ he₃ he₄ hh hAB (by omega) _
    (two_bits_B (by omega)) (two_pars_1 (by omega) (by omega))
    (zeroOn_mono hrec' (fun w hw ↦ by simp only [decide_eq_true_eq] at hw ⊢; omega)))
    (CleanJ.seq (release_clean env o m A₂ B' c₂ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hm (by omega) (by omega) _
      ?_ ?_ ?_) (hc _ ?_ ?_))
  · refine Know.bits_zeroOn (Know.bits_forget two_bits_B' ?_) ?_ <;>
      simp only [decide_eq_false_iff_not, not_or, not_and, not_lt] <;> omega
  · intro j hj
    have := Nat.one_le_two_pow (n := j)
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj
    rw [Know.zeroOn_pars]
    refine Know.pars_forget ?_ ?_ ?_
    · exact two_pars_2 j hj
    all_goals (simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
  · refine zeroOn_zeroOn (zeroOn_forget (zeroOn_mono hrec' ?_) ?_) (fun w hw ↦ Or.inr hw)
    all_goals (intro w hw; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hw ⊢; omega)
  · -- the lanes of `Z`: in a band they were returned to `0`, elsewhere they kept their `0`
    intro w hw
    have hw₁ := hZr w hw
    by_cases hb₂ : o + B' ≤ w ∧ w < o + B' + 2 ^ m
    · exact Know.zeroOn_bits.mpr (Or.inl ⟨by simp [hb₂], rfl⟩)
    refine Know.bits_zeroOn (Know.bits_forget ?_ (by simp only [decide_eq_false_iff_not]; omega))
      (by simp only [decide_eq_false_iff_not]; omega)
    by_cases hb₁ : o + B ≤ w ∧ w < o + B + 2 ^ h
    · exact Know.zeroOn_bits.mpr (Or.inl ⟨by simp [hb₁], rfl⟩)
    refine Know.bits_zeroOn (Know.bits_forget ?_ (by simp only [decide_eq_false_iff_not]; omega))
      (by simp only [decide_eq_false_iff_not]; omega)
    exact ppSt_bits.mpr (Or.inr ⟨by omega, by omega, ppSt_bits.mpr (Or.inr ⟨by omega, by omega,
      hZ w hw⟩)⟩)
  · refine Agree.zeroOn (Agree.forget (Agree.zeroOn (Agree.forget
      (Agree.twoSt₂ (Agree.refl T R C) (by omega) (by omega)) ?_) ?_) ?_) ?_
    all_goals (intro w hw; simp only [decide_eq_true_eq] at hw)
    all_goals first
      | omega
      | (rcases hw with hw | hw <;> first
          | exact Or.inl (by omega)
          | exact Or.inr (hR w (by omega)))

/-- **`lookupPP a W`**: the power product, the table's `CNOT`s onto `W` lanes from `pB`, and the
release: every Toffoli is clean; the band returns to `0`, and band, records and target lanes are
forgotten otherwise. -/
theorem lookupPP_clean (env : VarEnv) (o a W A B pB cb : Nat) (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ : GExpr)
    (he₁ : e₁.eval env ae = a) (he₂ : e₂.eval env ae = W) (he₃ : e₃.eval env ae = A)
    (he₄ : e₄.eval env ae = B) (he₅ : e₅.eval env ae = pB) (he₆ : e₆.eval env ae = 3)
    (he₈ : e₈.eval env ae = cb) (ha : 1 ≤ a) (hAB : A + a ≤ B) (hpA : pB + 3 * W ≤ A)
    (hcb : o + B + 2 ^ a ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o + B ≤ w ∧ w < o + B + 2 ^ a) ∨
      (cb ≤ w ∧ w < cb + (2 ^ a - a - 1))))) :
    CleanJ abSourceGadgets ae dim env o K
      (.call "lookupPP" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o + B ≤ w ∧ w < o + B + 2 ^ a) ∨
        (cb ≤ w ∧ w < cb + (2 ^ a - a - 1)) ∨
        (o + pB ≤ w ∧ w < o + pB + 3 * W ∧ (w - (o + pB)) % 3 = 0)))).zeroOn
        (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ a))) := by
  have hpow : ∀ j < a, 2 ^ j < 2 ^ a := fun j hj ↦ Nat.pow_lt_pow_right (by norm_num) hj
  have hk1 := Nat.one_le_two_pow (n := a)
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  have hF : ∀ w, (o + pB ≤ w ∧ w < o + pB + 3 * W ∧ (w - (o + pB)) % 3 = 0) → w < o + A := by
    intro w hw; omega
  refine CleanJ.seq (powerProduct_core _ o a A B _ _ _ ?_ ?_ ?_ ha hAB K
      (K.forget (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ a))).pars ?_ ?_)
    (CleanJ.seq (K₁ := (ppSt K (o + B) (2 ^ a) (powPars (o + A) (o + B)
        (K.forget (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ a))).pars a)).forget
        (fun w ↦ decide (o + pB ≤ w ∧ w < o + pB + 3 * W ∧ (w - (o + pB)) % 3 = 0)))
      (CleanJ.forRange_le (fun _ ↦ (ppSt K (o + B) (2 ^ a) (powPars (o + A) (o + B)
        (K.forget (fun w ↦ decide (o + B ≤ w ∧ w < o + B + 2 ^ a))).pars a)).forget
        (fun w ↦ decide (o + pB ≤ w ∧ w < o + pB + 3 * W ∧ (w - (o + pB)) % 3 = 0)))
        (fun S hS ↦ ?_) (Know.forget_le _ _) (Know.Le.refl _))
      (CleanJ.weaken (release_clean _ o a A B cb _ _ _ _ ?_ ?_ ?_ ?_ ha hAB hcb _ ?_ ?_ ?_)
        (Know.Le.refl _) ?_))
  -- the arguments of the power product
  · ev_simp [he₁]
  · ev_simp [he₃]
  · ev_simp [he₄]
  · intro w hw; apply hK; simp only [decide_eq_true_eq] at hw ⊢; omega
  · intro x y hx
    obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
    simp only [decide_eq_false_iff_not] at h1 h2
    exact ⟨h3, h1, h2⟩
  -- the table: `CNOT`s onto the output lanes
  · refine CleanJ.forRange_le (fun _ ↦ _) (fun j hj ↦ ?_) (Know.Le.refl _) (Know.Le.refl _)
    refine CleanJ.ite ?_
    split
    · refine CleanJ.CX_forget ?_
      ev_simp [he₂, he₅, he₆] at hj ⊢
      simp only [decide_eq_true_eq]
      omega
    · exact CleanJ.skip (Know.Le.refl _)
  -- the arguments of the release
  · ev_simp [he₁]
  · ev_simp [he₃]
  · ev_simp [he₄]
  · ev_simp [he₈]
  · simp only [Know.forget_bits, decide_eq_false_iff_not]
    exact ⟨by omega, ppSt_bits.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · intro j hj
    have := hpow j hj
    have := Nat.one_le_two_pow (n := j)
    simp only [Know.forget_pars, decide_eq_false_iff_not, ppSt_pars]
    exact ⟨by omega, by omega, powPars_at hj⟩
  · intro w hw
    simp only [decide_eq_true_eq] at hw
    simp only [Know.forget_bits, decide_eq_false_iff_not]
    refine ⟨by omega, ppSt_bits.mpr (Or.inr ⟨by omega, by omega, hK _ ?_⟩)⟩
    simp only [decide_eq_true_eq]; omega
  -- the end
  · refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
    · simp only [Know.zeroOn_bits, Know.forget_bits, decide_eq_true_eq, decide_eq_false_iff_not]
        at hw ⊢
      rcases hw with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, rfl⟩
      · refine Or.inr ⟨h1, by omega, by omega, ppSt_bits.mpr (Or.inr ⟨by omega, by omega, h3⟩)⟩
    · simp only [Know.zeroOn_pars, Know.forget_pars, decide_eq_false_iff_not, ppSt_pars] at hx ⊢
      obtain ⟨h1, h2, h3⟩ := hx
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [powPars_of_ne (fun j hj ↦ by
        have := hpow j hj; have := Nat.one_le_two_pow (n := j); omega)]
      exact Know.forget_pars.mpr ⟨by simp only [decide_eq_false_iff_not]; omega,
        by simp only [decide_eq_false_iff_not]; omega, h3⟩

#verify_clean cxCascade_clean
#verify_clean accYSwapG_clean
#verify_clean mxDescending_clean
#verify_clean mzDescending_clean
#verify_clean ventCorrectAt_clean
#verify_clean scatterBand_clean
#verify_clean powerProduct_core
#verify_clean release_clean
#verify_clean lookupPP_clean
#verify_clean halfPair_open
#verify_clean halfPair_close

end FormalRV.Audit.AliceBob.Semantic.Clean
