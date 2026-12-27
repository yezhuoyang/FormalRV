import FormalRV.QParamSpec.Hoare.KrausForm

/-!
# The Kraus operators of a command on basis words

A measuring gadget computes on basis words: each of its Kraus operators sends a word to a
multiple of a word.  `Computes C P O c F` states it branch by branch: every Kraus operator of `C`
is zero on every word of `P`, or sends every word `f` of `P` to the multiple `c o f` of the word
`F o f`, for one outcome `o : O` of the operator.  The outcome is fixed before the word: the
records a branch writes and the phases it leaves are the same function of the input on all of
`P`.

* Membership in `krausList` (`mem_krausList_useq`, `mem_krausList_meas`, …).
* The rules: `skip`, a gate layer that sends words to multiples of words (`embedU`), a sequence
  (`useq`: outcomes pair, coefficients multiply, words compose), a measurement of a wire (`meas`:
  the branch of the outcome the word does not have is zero), a change of the outcomes' names and
  of the precondition (`relabel`), and commands with the same Kraus operators (`of_kraus`).
* The gates: a flip, a `CNOT`, a Toffoli (`Computes.X`, `CNOT`, `CCX`), a controlled `Z`
  (`Computes.CZ`).  A Hadamard alone sends a word to a sum of two; followed by the measurement of
  its wire into a record it is a branch again (`Computes.hmeas`): outcome `o` leaves the wire in
  `o`, the record flipped by `o`, and the coefficient `(√2/2)·(−1)^(o ∧ f q)`.  The two branches
  on a word are `hmeas_true` and `hmeas_false`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open Matrix

variable {dim : Nat}

/-- A basis word: the value of each wire. -/
abbrev Word := Nat → Bool

/-! ## Membership in the Kraus list -/

theorem mem_krausList_skip {K : Square dim} :
    K ∈ krausList (Com.cskip : BaseCom dim) ↔ K = 1 := by
  simp [krausList]

theorem mem_krausList_embedU {u : BaseUCom dim} {K : Square dim} :
    K ∈ krausList (Com.embedU u) ↔ K = uc_eval u := by
  simp [krausList]

theorem mem_krausList_useq {A B : BaseCom dim} {K : Square dim} :
    K ∈ krausList (Com.useq A B) ↔ ∃ K₂ ∈ krausList B, ∃ K₁ ∈ krausList A, K = K₂ * K₁ := by
  simp only [krausList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨K₂, h₂, K₁, h₁, rfl⟩
    exact ⟨K₂, h₂, K₁, h₁, rfl⟩
  · rintro ⟨K₂, h₂, K₁, h₁, rfl⟩
    exact ⟨K₂, h₂, K₁, h₁, rfl⟩

theorem mem_krausList_meas {n : Nat} {A B : BaseCom dim} {K : Square dim} :
    K ∈ krausList (Com.meas n A B) ↔
      (∃ K' ∈ krausList A, K = K' * BaseUCom.proj n dim true) ∨
        (∃ K' ∈ krausList B, K = K' * BaseUCom.proj n dim false) := by
  simp only [krausList, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨K', h, rfl⟩ | ⟨K', h, rfl⟩)
    · exact Or.inl ⟨K', h, rfl⟩
    · exact Or.inr ⟨K', h, rfl⟩
  · rintro (⟨K', h, rfl⟩ | ⟨K', h, rfl⟩)
    · exact Or.inl ⟨K', h, rfl⟩
    · exact Or.inr ⟨K', h, rfl⟩

/-! ## A Hadamard, then the measurement of its wire -/

/-- The branch of outcome `1`, with the flip of the record `k`: the wire is left set, the record
flipped, with the sign of the wire's value. -/
theorem hmeas_true {q k : Nat} (hq : q < dim) (hk : k < dim) (hqk : q ≠ k) (f : Word) :
    uc_eval (BaseUCom.X k : BaseUCom dim) * (BaseUCom.proj q dim true *
        (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f)) =
      ((Real.sqrt 2 / 2 : ℂ) * (if f q = true then -1 else 1)) •
        f_to_vec dim (update (update f q true) k (!f k)) := by
  have hkq : k ≠ q := fun e ↦ hqk e.symm
  have pt0 : BaseUCom.proj q dim true * f_to_vec dim (update f q false) = 0 := by
    rw [f_to_vec_proj dim q hq true, update_eq]; simp
  have pt1 : BaseUCom.proj q dim true * f_to_vec dim (update f q true) =
      f_to_vec dim (update f q true) := by
    rw [f_to_vec_proj dim q hq true, update_eq]; simp
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, pt0, pt1,
    smul_zero, zero_add, Matrix.mul_smul, f_to_vec_X_uc_eval dim k hk, update_neq _ _ _ _ hkq]
  congr 1
  by_cases hf : f q = true <;> simp [hf, mul_comm]

/-- The branch of outcome `0`: the wire is left clear, with no sign. -/
theorem hmeas_false {q : Nat} (hq : q < dim) (f : Word) :
    BaseUCom.proj q dim false * (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f) =
      (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f q false) := by
  have pf0 : BaseUCom.proj q dim false * f_to_vec dim (update f q false) =
      f_to_vec dim (update f q false) := by
    rw [f_to_vec_proj dim q hq false, update_eq]; simp
  have pf1 : BaseUCom.proj q dim false * f_to_vec dim (update f q true) = 0 := by
    rw [f_to_vec_proj dim q hq false, update_eq]; simp
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, pf0, pf1,
    smul_zero, add_zero]

/-! ## Commands that compute on basis words -/

/-- **A command computes on basis words, branch by branch**: each of its Kraus operators is zero
on every word of `P`, or sends every word `f` of `P` to the multiple `c o f` of the word `F o f`,
for one outcome `o` of the operator. -/
def Computes (C : BaseCom dim) (P : Word → Prop) (O : Type) (c : O → Word → ℂ)
    (F : O → Word → Word) : Prop :=
  ∀ K ∈ krausList C, (∀ f, P f → K * f_to_vec dim f = 0) ∨
    ∃ o : O, ∀ f, P f → K * f_to_vec dim f = c o f • f_to_vec dim (F o f)

namespace Computes

variable {P : Word → Prop}

/-- The property is of the Kraus operators. -/
theorem of_kraus {A B : BaseCom dim} {O : Type} {c : O → Word → ℂ} {F : O → Word → Word}
    (h : krausList A = krausList B) (hB : Computes B P O c F) : Computes A P O c F :=
  fun K hK ↦ hB K (h ▸ hK)

/-- A stronger precondition. -/
theorem mono {C : BaseCom dim} {P' : Word → Prop} {O : Type} {c : O → Word → ℂ}
    {F : O → Word → Word} (h : Computes C P O c F) (hP : ∀ f, P' f → P f) :
    Computes C P' O c F :=
  fun K hK ↦ (h K hK).imp (fun hz f hf ↦ hz f (hP f hf))
    (fun ⟨o, ho⟩ ↦ ⟨o, fun f hf ↦ ho f (hP f hf)⟩)

theorem skip : Computes (Com.cskip : BaseCom dim) P Unit (fun _ _ ↦ 1) (fun _ f ↦ f) :=
  fun K hK ↦ Or.inr ⟨(), fun f _ ↦ by rw [mem_krausList_skip.mp hK, Matrix.one_mul, one_smul]⟩

/-- A gate layer that sends the words of `P` to multiples of words. -/
theorem embedU {u : BaseUCom dim} {c : Word → ℂ} {F : Word → Word}
    (h : ∀ f, P f → uc_eval u * f_to_vec dim f = c f • f_to_vec dim (F f)) :
    Computes (Com.embedU u) P Unit (fun _ ↦ c) (fun _ ↦ F) :=
  fun K hK ↦ Or.inr ⟨(), fun f hf ↦ by rw [mem_krausList_embedU.mp hK]; exact h f hf⟩

/-- **A sequence**: the outcomes pair, the coefficients multiply, the words compose.  The second
command's precondition is asked of the words the first leaves with a coefficient not zero. -/
theorem useq {A B : BaseCom dim} {Q : Word → Prop} {O₁ O₂ : Type} {c₁ : O₁ → Word → ℂ}
    {F₁ : O₁ → Word → Word} {c₂ : O₂ → Word → ℂ} {F₂ : O₂ → Word → Word}
    (hA : Computes A P O₁ c₁ F₁) (hB : Computes B Q O₂ c₂ F₂)
    (hPQ : ∀ o f, P f → c₁ o f ≠ 0 → Q (F₁ o f)) :
    Computes (Com.useq A B) P (O₁ × O₂) (fun o f ↦ c₁ o.1 f * c₂ o.2 (F₁ o.1 f))
      (fun o f ↦ F₂ o.2 (F₁ o.1 f)) := by
  intro K hK
  obtain ⟨K₂, h₂, K₁, h₁, rfl⟩ := mem_krausList_useq.mp hK
  rcases hA K₁ h₁ with hz | ⟨o₁, ho₁⟩
  · exact Or.inl fun f hf ↦ by rw [Matrix.mul_assoc, hz f hf, Matrix.mul_zero]
  · rcases hB K₂ h₂ with hz | ⟨o₂, ho₂⟩
    · refine Or.inl fun f hf ↦ ?_
      rw [Matrix.mul_assoc, ho₁ f hf, Matrix.mul_smul]
      by_cases hc : c₁ o₁ f = 0
      · rw [hc, zero_smul]
      · rw [hz _ (hPQ o₁ f hf hc), smul_zero]
    · refine Or.inr ⟨(o₁, o₂), fun f hf ↦ ?_⟩
      rw [Matrix.mul_assoc, ho₁ f hf, Matrix.mul_smul]
      by_cases hc : c₁ o₁ f = 0
      · simp only [hc, zero_smul, zero_mul]
      · rw [ho₂ _ (hPQ o₁ f hf hc), smul_smul]

/-- **A measurement of a wire**: the first branch runs on the words with the wire set, the second
on the others; the branch a word does not take is zero on it. -/
theorem meas {n : Nat} (hn : n < dim) {A B : BaseCom dim} {O₁ O₂ : Type} {c₁ : O₁ → Word → ℂ}
    {F₁ : O₁ → Word → Word} {c₂ : O₂ → Word → ℂ} {F₂ : O₂ → Word → Word}
    (hA : Computes A (fun f ↦ P f ∧ f n = true) O₁ c₁ F₁)
    (hB : Computes B (fun f ↦ P f ∧ f n = false) O₂ c₂ F₂) :
    Computes (Com.meas n A B) P (O₁ ⊕ O₂)
      (fun o f ↦ match o with
        | .inl o => if f n = true then c₁ o f else 0
        | .inr o => if f n = true then 0 else c₂ o f)
      (fun o f ↦ match o with
        | .inl o => F₁ o f
        | .inr o => F₂ o f) := by
  intro K hK
  rcases mem_krausList_meas.mp hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
  · rcases hA K' hK' with hz | ⟨o, ho⟩
    · refine Or.inl fun f hf ↦ ?_
      rw [Matrix.mul_assoc, f_to_vec_proj dim n hn true f, Matrix.mul_smul]
      by_cases hb : f n = true
      · rw [hz f ⟨hf, hb⟩, smul_zero]
      · rw [ite_eq_right hb, zero_smul]
    · refine Or.inr ⟨.inl o, fun f hf ↦ ?_⟩
      rw [Matrix.mul_assoc, f_to_vec_proj dim n hn true f, Matrix.mul_smul]
      by_cases hb : f n = true
      · simp only [hb, ite_true, one_smul]
        exact ho f ⟨hf, hb⟩
      · simp [hb]
  · rcases hB K' hK' with hz | ⟨o, ho⟩
    · refine Or.inl fun f hf ↦ ?_
      rw [Matrix.mul_assoc, f_to_vec_proj dim n hn false f, Matrix.mul_smul]
      by_cases hb : f n = false
      · rw [hz f ⟨hf, hb⟩, smul_zero]
      · rw [ite_eq_right hb, zero_smul]
    · refine Or.inr ⟨.inr o, fun f hf ↦ ?_⟩
      rw [Matrix.mul_assoc, f_to_vec_proj dim n hn false f, Matrix.mul_smul]
      by_cases hb : f n = false
      · simp only [hb, ite_true, one_smul]
        simpa using! ho f ⟨hf, hb⟩
      · have hb' : f n = true := by simpa using! hb
        simp [hb']

/-- **The outcomes renamed, the precondition strengthened**: each outcome is zero on `P'` or is
an outcome of the new family, with the same coefficient and the same word on the device. -/
theorem relabel {C : BaseCom dim} {P' : Word → Prop} {O O' : Type} {c : O → Word → ℂ}
    {F : O → Word → Word} {c' : O' → Word → ℂ} {F' : O' → Word → Word}
    (h : Computes C P O c F) (hP : ∀ f, P' f → P f)
    (hr : ∀ o, (∀ f, P' f → c o f = 0) ∨
      ∃ o', ∀ f, P' f → c o f = c' o' f ∧ ∀ w < dim, F o f w = F' o' f w) :
    Computes C P' O' c' F' := by
  intro K hK
  rcases h K hK with hz | ⟨o, ho⟩
  · exact Or.inl fun f hf ↦ hz f (hP f hf)
  · rcases hr o with hz | ⟨o', ho'⟩
    · exact Or.inl fun f hf ↦ by rw [ho f (hP f hf), hz f hf, zero_smul]
    · refine Or.inr ⟨o', fun f hf ↦ ?_⟩
      rw [ho f (hP f hf), (ho' f hf).1, f_to_vec_congr dim _ _ (ho' f hf).2]

/-! ## Gates -/

/-- A flip. -/
theorem X {w : Nat} (hw : w < dim) :
    Computes (Com.embedU (BaseUCom.X w) : BaseCom dim) P Unit (fun _ _ ↦ 1)
      (fun _ f ↦ update f w (!f w)) :=
  embedU fun f _ ↦ by rw [one_smul]; exact f_to_vec_X_uc_eval dim w hw f

/-- A `CNOT`. -/
theorem CNOT {a t : Nat} (ha : a < dim) (ht : t < dim) (hat : a ≠ t) :
    Computes (Com.embedU (BaseUCom.CNOT a t) : BaseCom dim) P Unit (fun _ _ ↦ 1)
      (fun _ f ↦ update f t (xor (f t) (f a))) :=
  embedU fun f _ ↦ by rw [one_smul]; exact f_to_vec_CNOT_proved dim a t f ha ht hat

/-- A `CNOT` a classical bit selects: the target flipped by the control when the bit is set. -/
theorem condCNOT (t : Bool) {a b : Nat} (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    Computes (if t = true then Com.embedU (BaseUCom.CNOT a b) else Com.cskip : BaseCom dim) P Unit
      (fun _ _ ↦ 1) (fun _ f ↦ update f b (xor (f b) (f a && t))) := by
  cases t
  · refine skip.relabel (fun _ h ↦ h) fun _ ↦ Or.inr ⟨(), fun f _ ↦ ⟨rfl, fun w _ ↦ ?_⟩⟩
    by_cases hw : w = b
    · subst hw
      simp
    · simp [update_neq _ _ _ _ hw]
  · refine (CNOT ha hb hab).relabel (fun _ h ↦ h) fun _ ↦ Or.inr ⟨(), fun f _ ↦ ⟨rfl, fun w _ ↦ ?_⟩⟩
    simp

/-- A Toffoli. -/
theorem CCX {a b t : Nat} (ha : a < dim) (hb : b < dim) (ht : t < dim) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    Computes (Com.embedU (BaseUCom.CCX a b t) : BaseCom dim) P Unit (fun _ _ ↦ 1)
      (fun _ f ↦ update f t (xor (f t) (f a && f b))) :=
  embedU fun f _ ↦ by rw [one_smul]; exact f_to_vec_CCX dim a b t f ha hb ht hab hat hbt

/-- A controlled `Z`: the sign of the words with both wires set. -/
theorem CZ {a t : Nat} (ha : a < dim) (ht : t < dim) (hat : a ≠ t) :
    Computes (Com.embedU (BaseUCom.controlled_Rz a t (-Real.pi)) : BaseCom dim) P Unit
      (fun _ f ↦ if f a = true ∧ f t = true then -1 else 1) (fun _ f ↦ f) :=
  embedU fun f _ ↦ by
    refine (FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim a t ha ht hat
      (-Real.pi) f).trans ?_
    congr 1
    split_ifs
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    · rfl

/-- **A Hadamard on a wire, then the measurement of the wire into a record.**  Outcome `o` leaves
the wire in `o` and the record flipped by `o`, with the coefficient `(√2/2)·(−1)^(o ∧ f q)`. -/
theorem hmeas {q k : Nat} (hq : q < dim) (hk : k < dim) (hqk : q ≠ k) :
    Computes (Com.useq (Com.embedU (BaseUCom.H q))
        (Com.meas q (Com.embedU (BaseUCom.X k)) Com.cskip) : BaseCom dim) P Bool
      (fun o f ↦ (Real.sqrt 2 / 2 : ℂ) * (if o = true ∧ f q = true then -1 else 1))
      (fun o f ↦ update (update f q o) k (xor (f k) o)) := by
  intro K hK
  obtain ⟨K₂, h₂, K₁, h₁, rfl⟩ := mem_krausList_useq.mp hK
  rw [mem_krausList_embedU.mp h₁]
  have hkq : k ≠ q := fun e ↦ hqk e.symm
  rcases mem_krausList_meas.mp h₂ with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
  · rw [mem_krausList_embedU.mp hK']
    refine Or.inr ⟨true, fun f _ ↦ ?_⟩
    show uc_eval (BaseUCom.X k) * BaseUCom.proj q dim true * uc_eval (BaseUCom.H q) *
        f_to_vec dim f =
      ((Real.sqrt 2 / 2 : ℂ) * (if true = true ∧ f q = true then -1 else 1)) •
        f_to_vec dim (update (update f q true) k (xor (f k) true))
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hmeas_true hq hk hqk f, Bool.xor_true]
    congr 1
    simp
  · rw [mem_krausList_skip.mp hK']
    refine Or.inr ⟨false, fun f _ ↦ ?_⟩
    show 1 * BaseUCom.proj q dim false * uc_eval (BaseUCom.H q) * f_to_vec dim f =
      ((Real.sqrt 2 / 2 : ℂ) * (if false = true ∧ f q = true then -1 else 1)) •
        f_to_vec dim (update (update f q false) k (xor (f k) false))
    rw [Matrix.one_mul, Matrix.mul_assoc, hmeas_false hq f, Bool.xor_false]
    congr 1
    · simp
    · refine f_to_vec_congr dim _ _ fun w _ ↦ ?_
      by_cases hw : w = k
      · subst hw
        rw [update_eq, update_neq _ _ _ _ hkq]
      · rw [update_neq _ _ _ _ hw]

/-- **Uncomputation by measurement.**  A Hadamard on `q`, its measurement into the record `k`,
and when the record is set a controlled `Z` on `a`, `t` and a flip of `q`.  On the words with the
record clear, outcome `o` leaves `q` clear and the record `o`, with the coefficient
`(√2/2)·(−1)^(o ∧ f q)·(−1)^(o ∧ f a ∧ f t)`: one when `q` holds the AND of `a` and `t`. -/
theorem mbu {q k a t : Nat} (hq : q < dim) (hk : k < dim) (ha : a < dim) (ht : t < dim)
    (hqk : q ≠ k) (hat : a ≠ t) (haq : a ≠ q) (htq : t ≠ q) (hak : a ≠ k) (htk : t ≠ k) :
    Computes (Com.useq
        (Com.useq (Com.embedU (BaseUCom.H q)) (Com.meas q (Com.embedU (BaseUCom.X k)) Com.cskip))
        (Com.meas k (Com.useq (Com.embedU (BaseUCom.controlled_Rz a t (-Real.pi)))
          (Com.embedU (BaseUCom.X q))) Com.cskip) : BaseCom dim)
      (fun f ↦ f k = false) Bool
      (fun o f ↦ (Real.sqrt 2 / 2 : ℂ) * ((if o = true ∧ f q = true then -1 else 1) *
        (if o = true ∧ f a = true ∧ f t = true then -1 else 1)))
      (fun o f ↦ update (update f q false) k o) := by
  have hkq : k ≠ q := fun e ↦ hqk e.symm
  have h1 := hmeas (P := fun f ↦ f k = false) hq hk hqk
  have hfix := meas (P := fun _ ↦ True) hk
    (useq (CZ ha ht hat) (X hq) (fun _ _ _ _ ↦ trivial)) skip
  refine (useq h1 hfix (fun _ _ _ _ ↦ trivial)).relabel (fun _ h ↦ h) fun o ↦ ?_
  obtain ⟨b, s⟩ := o
  cases b <;> rcases s with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟩
  · refine Or.inl fun f hf ↦ ?_
    simp [hf]
  · refine Or.inr ⟨false, fun f hf ↦ ⟨?_, fun w _ ↦ ?_⟩⟩
    · simp [hf]
    · simp [hf]
  · refine Or.inr ⟨true, fun f hf ↦ ⟨?_, fun w _ ↦ ?_⟩⟩
    · simp [hf, update_neq _ _ _ _ hak, update_neq _ _ _ _ haq, update_neq _ _ _ _ htk,
        update_neq _ _ _ _ htq]
    · by_cases hwq : w = q
      · subst hwq
        simp [update_neq _ _ _ _ hqk]
      · by_cases hwk : w = k
        · subst hwk
          simp [update_neq _ _ _ _ hwq, hf]
        · simp [update_neq _ _ _ _ hwq, update_neq _ _ _ _ hwk]
  · refine Or.inl fun f hf ↦ ?_
    simp [hf]

end Computes

#verify_clean mem_krausList_useq
#verify_clean mem_krausList_meas
#verify_clean hmeas_true
#verify_clean hmeas_false
#verify_clean Computes.useq
#verify_clean Computes.meas
#verify_clean Computes.relabel
#verify_clean Computes.condCNOT
#verify_clean Computes.CZ
#verify_clean Computes.hmeas
#verify_clean Computes.mbu

end FormalRV.QParamSpec.Hoare
