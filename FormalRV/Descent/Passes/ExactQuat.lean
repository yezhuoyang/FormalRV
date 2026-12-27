import FormalRV.Descent.Passes.PauliQuat

/-!
# Clifford+T words, computed exactly and bounded by intervals

The rotations by `π/2`, `π/4` and `π/8` have cosines and sines in `ℤ[1/2][γ]`, `γ = √(2+√2)`
(`γ⁴ = 4γ² − 2`).  A word of such rotations about the three Paulis of a pair therefore has an
exactly computable quaternion (`wordQ`), which the kernel evaluates.  Its matrix is the word's
product of rotations (`qm_wordQ`).

The target rotation by `φ = π/2^e` has `cos φ = s_{e−1}/2` and `sin φ = √(2 − s_{e−2})/2`, with
`s` the nested radicals `sqrtTwoAddSeries 0`.  Rational brackets for `γ`, for the radicals and
for the word's coordinates give a lower bound on `⟨word, target⟩`; `WordCert.check` verifies them
all by computation, and `WordCert.bound` turns a passing check into `conj_bound`'s hypothesis.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.ExactQuat

open FormalRV.Framework
open FormalRV.Descent.Passes (Obs)
open FormalRV.Descent.Passes.PauliQuat
open FormalRV.PauliRotation (rotOf)
open Matrix
open scoped ComplexOrder

/-! ## `γ = √(2+√2)` -/

noncomputable def γ : ℝ := Real.sqrt (2 + Real.sqrt 2)

theorem γ_nonneg : 0 ≤ γ := Real.sqrt_nonneg _

theorem γ_sq : γ ^ 2 = 2 + Real.sqrt 2 :=
  Real.sq_sqrt (by positivity)

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem γ_four : γ ^ 4 = 4 * γ ^ 2 - 2 := by
  have h : γ ^ 4 = (γ ^ 2) ^ 2 := by ring
  rw [h, γ_sq]; nlinarith [sqrt2_sq]

/-! ## Dyadic elements of `ℤ[1/2][γ]` -/

/-- `(n0 + n1·γ + n2·γ² + n3·γ³) / 2^k`. -/
structure Dy where
  n0 : ℤ
  n1 : ℤ
  n2 : ℤ
  n3 : ℤ
  k : ℕ
  deriving DecidableEq, Repr

namespace Dy

noncomputable def eval (x : Dy) : ℝ :=
  (x.n0 + x.n1 * γ + x.n2 * γ ^ 2 + x.n3 * γ ^ 3) / 2 ^ x.k

def zero : Dy := ⟨0, 0, 0, 0, 0⟩
def one : Dy := ⟨1, 0, 0, 0, 0⟩

def shift (x : Dy) (j : ℕ) : Dy :=
  ⟨x.n0 * 2 ^ j, x.n1 * 2 ^ j, x.n2 * 2 ^ j, x.n3 * 2 ^ j, x.k + j⟩

def add (x y : Dy) : Dy :=
  let a := x.shift (y.k - x.k)
  let b := y.shift (x.k - y.k)
  ⟨a.n0 + b.n0, a.n1 + b.n1, a.n2 + b.n2, a.n3 + b.n3, a.k⟩

def neg (x : Dy) : Dy := ⟨-x.n0, -x.n1, -x.n2, -x.n3, x.k⟩

def sub (x y : Dy) : Dy := add x (neg y)

/-- The product, reduced by `γ⁴ = 4γ² − 2`, `γ⁵ = 4γ³ − 2γ`, `γ⁶ = 14γ² − 8`. -/
def mul (x y : Dy) : Dy :=
  let c0 := x.n0 * y.n0
  let c1 := x.n0 * y.n1 + x.n1 * y.n0
  let c2 := x.n0 * y.n2 + x.n1 * y.n1 + x.n2 * y.n0
  let c3 := x.n0 * y.n3 + x.n1 * y.n2 + x.n2 * y.n1 + x.n3 * y.n0
  let c4 := x.n1 * y.n3 + x.n2 * y.n2 + x.n3 * y.n1
  let c5 := x.n2 * y.n3 + x.n3 * y.n2
  let c6 := x.n3 * y.n3
  ⟨c0 - 2 * c4 - 8 * c6, c1 - 2 * c5, c2 + 4 * c4 + 14 * c6, c3 + 4 * c5, x.k + y.k⟩

theorem eval_shift (x : Dy) (j : ℕ) : (x.shift j).eval = x.eval := by
  simp only [eval, shift]
  push_cast
  rw [pow_add]
  field_simp

theorem eval_add (x y : Dy) : (add x y).eval = x.eval + y.eval := by
  have ha := eval_shift x (y.k - x.k)
  have hb := eval_shift y (x.k - y.k)
  have hk : x.k + (y.k - x.k) = y.k + (x.k - y.k) := by omega
  simp only [add, eval, shift] at ha hb ⊢
  rw [← ha, ← hb]
  rw [hk]
  push_cast
  ring

theorem eval_neg (x : Dy) : (neg x).eval = -x.eval := by
  simp only [eval, neg]; push_cast; ring

theorem eval_sub (x y : Dy) : (sub x y).eval = x.eval - y.eval := by
  rw [sub, eval_add, eval_neg]; ring

theorem eval_mul (x y : Dy) : (mul x y).eval = x.eval * y.eval := by
  have h4 := γ_four
  have h5 : γ ^ 5 = 4 * γ ^ 3 - 2 * γ := by
    have : γ ^ 5 = γ * γ ^ 4 := by ring
    rw [this, h4]; ring
  have h6 : γ ^ 6 = 14 * γ ^ 2 - 8 := by
    have : γ ^ 6 = γ ^ 2 * γ ^ 4 := by ring
    rw [this, h4]; nlinarith [h4]
  simp only [mul, eval]
  push_cast
  rw [pow_add]
  field_simp
  linear_combination
    (-(x.n1 : ℝ) * y.n3 - x.n2 * y.n2 - x.n3 * y.n1) * h4 +
    (-(x.n2 : ℝ) * y.n3 - x.n3 * y.n2) * h5 + (-(x.n3 : ℝ) * y.n3) * h6

theorem eval_zero : zero.eval = 0 := by simp [eval, zero]
theorem eval_one : one.eval = 1 := by simp [eval, one]

end Dy

/-! ## Quaternions over `Dy` -/

structure QD where
  a : Dy
  b : Dy
  c : Dy
  d : Dy
  deriving DecidableEq, Repr

namespace QD

noncomputable def eval (q : QD) : Quat := ⟨q.a.eval, q.b.eval, q.c.eval, q.d.eval⟩

def mul (u v : QD) : QD :=
  open Dy in
  ⟨sub (sub (sub (Dy.mul u.a v.a) (Dy.mul u.b v.b)) (Dy.mul u.c v.c)) (Dy.mul u.d v.d),
   sub (add (add (Dy.mul u.a v.b) (Dy.mul u.b v.a)) (Dy.mul u.c v.d)) (Dy.mul u.d v.c),
   add (add (sub (Dy.mul u.a v.c) (Dy.mul u.b v.d)) (Dy.mul u.c v.a)) (Dy.mul u.d v.b),
   add (sub (add (Dy.mul u.a v.d) (Dy.mul u.b v.c)) (Dy.mul u.c v.b)) (Dy.mul u.d v.a)⟩

def one : QD := ⟨Dy.one, Dy.zero, Dy.zero, Dy.zero⟩

theorem eval_mul (u v : QD) : (mul u v).eval = Quat.mul u.eval v.eval := by
  simp only [mul, eval, Quat.mul, Dy.eval_add, Dy.eval_sub, Dy.eval_mul]

theorem eval_one : one.eval = ⟨1, 0, 0, 0⟩ := by
  simp [one, eval, Dy.eval_one, Dy.eval_zero]

end QD

/-! ## Rotations by `π/2`, `π/4`, `π/8` -/

/-- `cos (π/2^k)` for `k = 1, 2, 3`. -/
def cosD : ℕ → Dy
  | 1 => Dy.zero
  | 2 => ⟨-2, 0, 1, 0, 1⟩
  | _ => ⟨0, 1, 0, 0, 1⟩

/-- `sin (π/2^k)` for `k = 1, 2, 3`. -/
def sinD : ℕ → Dy
  | 1 => Dy.one
  | 2 => ⟨-2, 0, 1, 0, 1⟩
  | _ => ⟨0, -3, 0, 1, 1⟩

theorem sqrt2_eq : Real.sqrt 2 = γ ^ 2 - 2 := by rw [γ_sq]; ring

theorem cosD_eval (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (cosD k).eval = Real.cos (Real.pi / 2 ^ k) := by
  rcases hk with rfl | rfl | rfl
  · simp [cosD, Dy.eval_zero]
  · simp only [cosD, Dy.eval]; push_cast
    rw [show Real.pi / 2 ^ 2 = Real.pi / 4 by norm_num, Real.cos_pi_div_four, sqrt2_eq]; ring
  · simp only [cosD, Dy.eval]; push_cast
    rw [show Real.pi / 2 ^ 3 = Real.pi / 8 by norm_num, Real.cos_pi_div_eight]
    simp only [γ]; ring

theorem sin_pi_eight_eq : Real.sqrt (2 - Real.sqrt 2) = γ ^ 3 - 3 * γ := by
  have hs := sqrt2_sq
  have hγ := γ_sq
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnn : 0 ≤ γ ^ 3 - 3 * γ := by
    have : γ ^ 3 - 3 * γ = γ * (γ ^ 2 - 3) := by ring
    rw [this, hγ]; exact mul_nonneg γ_nonneg (by linarith)
  rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) hnn]
  have : (γ ^ 3 - 3 * γ) * (γ ^ 3 - 3 * γ) = γ ^ 2 * (γ ^ 2 - 3) ^ 2 := by ring
  rw [this, hγ]; nlinarith

theorem sinD_eval (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (sinD k).eval = Real.sin (Real.pi / 2 ^ k) := by
  rcases hk with rfl | rfl | rfl
  · simp [sinD, Dy.eval_one]
  · simp only [sinD, Dy.eval]; push_cast
    rw [show Real.pi / 2 ^ 2 = Real.pi / 4 by norm_num, Real.sin_pi_div_four, sqrt2_eq]; ring
  · simp only [sinD, Dy.eval]; push_cast
    rw [show Real.pi / 2 ^ 3 = Real.pi / 8 by norm_num, Real.sin_pi_div_eight, sin_pi_eight_eq]
    ring

/-! ## Words -/

/-- An axis of the pair. -/
inductive Ax
  | p
  | q
  | y
  deriving DecidableEq, Repr

/-- The rotation `rotOf (±π/2^k) A`. -/
structure Item where
  ax : Ax
  k : ℕ
  neg : Bool
  deriving DecidableEq, Repr

/-- A word item from its code `8·ax + 2·k + neg`. -/
def Item.decode (n : ℕ) : Item :=
  ⟨match n / 8 with
    | 0 => .p
    | 1 => .q
    | _ => .y, (n % 8) / 2, n % 2 == 1⟩

def Item.ok (it : Item) : Bool := it.k == 1 || it.k == 2 || it.k == 3

noncomputable def Item.theta (it : Item) : ℝ :=
  if it.neg then -(Real.pi / 2 ^ it.k) else Real.pi / 2 ^ it.k

def Item.quat (it : Item) : QD :=
  let c := cosD it.k
  let s := if it.neg then Dy.neg (sinD it.k) else sinD it.k
  match it.ax with
  | .p => ⟨c, s, Dy.zero, Dy.zero⟩
  | .q => ⟨c, Dy.zero, s, Dy.zero⟩
  | .y => ⟨c, Dy.zero, Dy.zero, s⟩

variable {dim : Nat}

noncomputable def Item.axis (X : Pair dim) : Ax → Square dim
  | .p => X.P
  | .q => X.Q
  | .y => X.Y

noncomputable def Item.mat (X : Pair dim) (it : Item) : Square dim :=
  rotOf it.theta (Item.axis X it.ax)

/-- The word's matrix, the first item acting first. -/
noncomputable def wordMat (X : Pair dim) (items : List Item) : Square dim :=
  items.foldl (fun acc it ↦ Item.mat X it * acc) 1

/-- The word's quaternion. -/
def wordQ (items : List Item) : QD :=
  items.foldl (fun acc it ↦ QD.mul it.quat acc) QD.one

theorem Item.mat_eq (X : Pair dim) (it : Item) (h : it.ok = true) :
    Item.mat X it = X.qm it.quat.eval := by
  have hk : it.k = 1 ∨ it.k = 2 ∨ it.k = 3 := by
    simp only [Item.ok, Bool.or_eq_true, beq_iff_eq] at h; tauto
  have hc : (cosD it.k).eval = Real.cos it.theta := by
    rw [cosD_eval _ hk, Item.theta]; split_ifs <;> simp [Real.cos_neg]
  have hs : (if it.neg then Dy.neg (sinD it.k) else sinD it.k).eval = Real.sin it.theta := by
    rw [Item.theta]
    split_ifs <;> simp [Dy.eval_neg, sinD_eval _ hk, Real.sin_neg]
  simp only [Item.mat, Item.quat]
  cases it.ax <;> simp only [Item.axis, QD.eval, X.rot_P, X.rot_Q, X.rot_Y, hc, hs,
    Dy.eval_zero]

theorem wordMat_eq (X : Pair dim) :
    ∀ (items : List Item) (acc : QD), (∀ it ∈ items, it.ok = true) →
      items.foldl (fun m it ↦ Item.mat X it * m) (X.qm acc.eval) =
        X.qm (items.foldl (fun q it ↦ QD.mul it.quat q) acc).eval
  | [], _, _ => rfl
  | it :: items, acc, h => by
    simp only [List.foldl_cons]
    rw [Item.mat_eq X it (h it (by simp)), X.qm_mul, ← QD.eval_mul]
    exact wordMat_eq X items _ (fun j hj ↦ h j (by simp [hj]))

/-- **The word's matrix is its quaternion's.** -/
theorem qm_wordQ (X : Pair dim) (items : List Item) (h : ∀ it ∈ items, it.ok = true) :
    wordMat X items = X.qm (wordQ items).eval := by
  have := wordMat_eq X items QD.one h
  rw [QD.eval_one, X.qm_one_eq] at this
  exact this

/-! ## Rational brackets -/

/-- Brackets for `√2` and `γ`. -/
structure GammaCert where
  sl : ℚ
  sh : ℚ
  gl : ℚ
  gh : ℚ
  deriving Repr

def GammaCert.check (g : GammaCert) : Bool :=
  decide (0 ≤ g.sl) && decide (g.sl * g.sl ≤ 2) && decide (2 ≤ g.sh * g.sh) &&
    decide (0 ≤ g.sh) && decide (0 ≤ g.gl) && decide (g.gl * g.gl ≤ 2 + g.sl) &&
    decide (2 + g.sh ≤ g.gh * g.gh) && decide (0 ≤ g.gh)

theorem sqrt_bracket {x : ℝ} {l h : ℚ} (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hl : (l : ℝ) * l ≤ x)
    (hh0 : 0 ≤ h) (hh : x ≤ (h : ℝ) * h) : (l : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x ≤ h := by
  constructor
  · rw [Real.le_sqrt (by exact_mod_cast hl0) hx]; nlinarith
  · rw [Real.sqrt_le_left (by exact_mod_cast hh0)]; nlinarith

theorem GammaCert.bounds (g : GammaCert) (hg : g.check = true) :
    (g.gl : ℝ) ≤ γ ∧ γ ≤ g.gh ∧ (2 + g.sl : ℝ) ≤ γ ^ 2 ∧ γ ^ 2 ≤ 2 + g.sh ∧
      (g.gl * (2 + g.sl) : ℝ) ≤ γ ^ 3 ∧ γ ^ 3 ≤ g.gh * (2 + g.sh) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hg
  have hs := sqrt_bracket (x := 2) (by norm_num) h1 (by exact_mod_cast h2) h4
    (by exact_mod_cast h3)
  have hγ := sqrt_bracket (x := 2 + Real.sqrt 2) (by positivity) h5
    (by have : ((g.gl * g.gl : ℚ) : ℝ) ≤ ((2 + g.sl : ℚ) : ℝ) := by exact_mod_cast h6
        push_cast at this; linarith [hs.1])
    h8 (by have : ((2 + g.sh : ℚ) : ℝ) ≤ ((g.gh * g.gh : ℚ) : ℝ) := by exact_mod_cast h7
           push_cast at this; linarith [hs.2])
  have hsq := γ_sq
  have hγ0 := γ_nonneg
  refine ⟨hγ.1, hγ.2, by rw [hsq]; linarith [hs.1], by rw [hsq]; linarith [hs.2], ?_, ?_⟩
  · have e : γ ^ 3 = γ * γ ^ 2 := by ring
    rw [e]
    have hgl : (0 : ℝ) ≤ g.gl := by exact_mod_cast h5
    exact mul_le_mul hγ.1 (by rw [hsq]; linarith [hs.1]) (by positivity) hγ0
  · have e : γ ^ 3 = γ * γ ^ 2 := by ring
    rw [e]
    have hgh : (0 : ℝ) ≤ g.gh := by exact_mod_cast h8
    exact mul_le_mul hγ.2 (by rw [hsq]; linarith [hs.2]) (by positivity) hgh

/-- A lower bound for `n·x` with `x ∈ [l, h]`. -/
def termLo (n : ℤ) (l h : ℚ) : ℚ := if 0 ≤ n then n * l else n * h
def termHi (n : ℤ) (l h : ℚ) : ℚ := if 0 ≤ n then n * h else n * l

theorem termLo_le {n : ℤ} {l h : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hh : x ≤ h) :
    ((termLo n l h : ℚ) : ℝ) ≤ n * x := by
  unfold termLo
  split_ifs with hn
  · push_cast; exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast hn)
  · push_cast; exact mul_le_mul_of_nonpos_left hh (by push_neg at hn; exact_mod_cast hn.le)

theorem le_termHi {n : ℤ} {l h : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hh : x ≤ h) :
    (n : ℝ) * x ≤ ((termHi n l h : ℚ) : ℝ) := by
  unfold termHi
  split_ifs with hn
  · push_cast; exact mul_le_mul_of_nonneg_left hh (by exact_mod_cast hn)
  · push_cast; exact mul_le_mul_of_nonpos_left hl (by push_neg at hn; exact_mod_cast hn.le)

def Dy.lo (g : GammaCert) (x : Dy) : ℚ :=
  (x.n0 + termLo x.n1 g.gl g.gh + termLo x.n2 (2 + g.sl) (2 + g.sh) +
    termLo x.n3 (g.gl * (2 + g.sl)) (g.gh * (2 + g.sh))) / 2 ^ x.k

def Dy.hi (g : GammaCert) (x : Dy) : ℚ :=
  (x.n0 + termHi x.n1 g.gl g.gh + termHi x.n2 (2 + g.sl) (2 + g.sh) +
    termHi x.n3 (g.gl * (2 + g.sl)) (g.gh * (2 + g.sh))) / 2 ^ x.k

theorem Dy.lo_le (g : GammaCert) (hg : g.check = true) (x : Dy) :
    ((x.lo g : ℚ) : ℝ) ≤ x.eval := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g.bounds hg
  have t1 := termLo_le (n := x.n1) b1 b2
  have t2 := termLo_le (n := x.n2) (l := 2 + g.sl) (h := 2 + g.sh) (by push_cast; exact b3)
    (by push_cast; exact b4)
  have t3 := termLo_le (n := x.n3) (l := g.gl * (2 + g.sl)) (h := g.gh * (2 + g.sh))
    (by push_cast; exact b5) (by push_cast; exact b6)
  simp only [Dy.lo, Dy.eval]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem Dy.le_hi (g : GammaCert) (hg : g.check = true) (x : Dy) :
    x.eval ≤ ((x.hi g : ℚ) : ℝ) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g.bounds hg
  have t1 := le_termHi (n := x.n1) b1 b2
  have t2 := le_termHi (n := x.n2) (l := 2 + g.sl) (h := 2 + g.sh) (by push_cast; exact b3)
    (by push_cast; exact b4)
  have t3 := le_termHi (n := x.n3) (l := g.gl * (2 + g.sl)) (h := g.gh * (2 + g.sh))
    (by push_cast; exact b5) (by push_cast; exact b6)
  simp only [Dy.hi, Dy.eval]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-! ## The nested radicals -/

/-- Brackets `(lⱼ, hⱼ)` for `sqrtTwoAddSeries 0 j`, `j = 0, 1, …`. -/
def chainOK : List (ℚ × ℚ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
      decide (0 ≤ q.1) && decide (q.1 * q.1 ≤ 2 + p.1) && decide (2 + p.2 ≤ q.2 * q.2) &&
        decide (0 ≤ q.2) && chainOK (q :: rest)

theorem chain_bounds : ∀ (L : List (ℚ × ℚ)) (j : ℕ), chainOK L = true →
    ((L.head?.map Prod.fst).getD 0 : ℝ) ≤ Real.sqrtTwoAddSeries 0 j →
    Real.sqrtTwoAddSeries 0 j ≤ ((L.head?.map Prod.snd).getD 0 : ℝ) →
    ∀ i < L.length, ((L[i]!).1 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (j + i) ∧
      Real.sqrtTwoAddSeries 0 (j + i) ≤ (L[i]!).2
  | [], _, _, _, _, i, hi => by simp at hi
  | [p], j, _, hl, hh, i, hi => by
      have : i = 0 := by simpa using! hi
      subst this; simpa using! ⟨hl, hh⟩
  | p :: q :: rest, j, hc, hl, hh, i, hi => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      simp only [List.head?_cons, Option.map_some, Option.getD_some] at hl hh
      cases i with
      | zero => simpa using! ⟨hl, hh⟩
      | succ i =>
        have hnn := Real.sqrtTwoAddSeries_zero_nonneg j
        have hq := sqrt_bracket (x := 2 + Real.sqrtTwoAddSeries 0 j) (by positivity) h1
          (by have : ((q.1 * q.1 : ℚ) : ℝ) ≤ ((2 + p.1 : ℚ) : ℝ) := by exact_mod_cast h2
              push_cast at this; linarith)
          h4 (by have : ((2 + p.2 : ℚ) : ℝ) ≤ ((q.2 * q.2 : ℚ) : ℝ) := by exact_mod_cast h3
                 push_cast at this; linarith)
        have := chain_bounds (q :: rest) (j + 1) h5 (by simpa [Real.sqrtTwoAddSeries] using! hq.1)
          (by simpa [Real.sqrtTwoAddSeries] using! hq.2) i (by simpa using! hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using! this

/-! ## The certificate of a word -/

/-- A word for the rotation by `(−1)^neg · π/2^e` about `P`, with its error certificate. -/
structure WordCert where
  e : ℕ
  neg : Bool
  codes : List ℕ
  chain : List (ℚ × ℚ)
  sinL : ℚ
  sinH : ℚ
  eta : ℚ
  t : ℚ
  deriving Repr

namespace WordCert

def items (w : WordCert) : List Item := w.codes.map Item.decode

/-- Interval product bounds. -/
def mulLo (a b c d : ℚ) : ℚ := min (min (a * c) (a * d)) (min (b * c) (b * d))
def mulHi (a b c d : ℚ) : ℚ := max (max (a * c) (a * d)) (max (b * c) (b * d))

theorem mulLo_le {a b c d : ℚ} {x y : ℝ} (hx1 : (a : ℝ) ≤ x) (hx2 : x ≤ b) (hy1 : (c : ℝ) ≤ y)
    (hy2 : y ≤ d) : ((mulLo a b c d : ℚ) : ℝ) ≤ x * y := by
  simp only [mulLo]
  push_cast
  rcases le_total 0 y with hy | hy
  · have h1 : (a : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 (a : ℝ) with ha | ha
    · have : (a : ℝ) * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
    · have : (a : ℝ) * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 ha
      exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
  · have h1 : (b : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 (b : ℝ) with hb | hb
    · have : (b : ℝ) * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
    · have : (b : ℝ) * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 hb
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))

theorem le_mulHi {a b c d : ℚ} {x y : ℝ} (hx1 : (a : ℝ) ≤ x) (hx2 : x ≤ b) (hy1 : (c : ℝ) ≤ y)
    (hy2 : y ≤ d) : x * y ≤ ((mulHi a b c d : ℚ) : ℝ) := by
  simp only [mulHi]
  push_cast
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ (b : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 (b : ℝ) with hb | hb
    · have : (b : ℝ) * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have : (b : ℝ) * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 hb
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h1 : x * y ≤ (a : ℝ) * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 (a : ℝ) with ha | ha
    · have : (a : ℝ) * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · have : (a : ℝ) * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 ha
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- The target's coordinates: `cos φ`, and `sin φ` with its sign. -/
def cosL (w : WordCert) : ℚ := ((w.chain[w.e - 1]!).1) / 2
def cosH (w : WordCert) : ℚ := ((w.chain[w.e - 1]!).2) / 2
def sinLo (w : WordCert) : ℚ := if w.neg then -(w.sinH / 2) else w.sinL / 2
def sinHi (w : WordCert) : ℚ := if w.neg then -(w.sinL / 2) else w.sinH / 2

def dotLo (g : GammaCert) (w : WordCert) : ℚ :=
  let q := wordQ w.items
  mulLo (q.a.lo g) (q.a.hi g) w.cosL w.cosH + mulLo (q.b.lo g) (q.b.hi g) w.sinLo w.sinHi

def dotHi (g : GammaCert) (w : WordCert) : ℚ :=
  let q := wordQ w.items
  mulHi (q.a.lo g) (q.a.hi g) w.cosL w.cosH + mulHi (q.b.lo g) (q.b.hi g) w.sinLo w.sinHi

/-- **The certificate check**, by computation. -/
def check (g : GammaCert) (w : WordCert) : Bool :=
  g.check && w.items.all Item.ok && chainOK w.chain && decide (2 ≤ w.e) &&
    decide (w.e ≤ w.chain.length) &&
    decide ((w.chain.head?.map Prod.fst).getD 0 ≤ 0) &&
    decide (0 ≤ (w.chain.head?.map Prod.snd).getD 0) &&
    decide (0 ≤ w.sinL) && decide (w.sinL * w.sinL ≤ 2 - (w.chain[w.e - 2]!).2) &&
    decide (2 - (w.chain[w.e - 2]!).1 ≤ w.sinH * w.sinH) && decide (0 ≤ w.sinH) &&
    decide (0 < w.t) && decide (0 ≤ w.eta) &&
    ((decide (0 < w.dotLo g) && decide (1 - w.dotLo g * w.dotLo g ≤ w.eta)) ||
      (decide (w.dotHi g < 0) && decide (1 - w.dotHi g * w.dotHi g ≤ w.eta)))

/-- The error a passing certificate proves. -/
def eps (w : WordCert) : ℚ := 2 * w.eta + w.t * w.eta + 1 / w.t

/-- The target angle. -/
noncomputable def theta (w : WordCert) : ℝ :=
  if w.neg then -(Real.pi / 2 ^ w.e) else Real.pi / 2 ^ w.e

end WordCert

theorem normSq_item (it : Item) (h : it.ok = true) : Quat.normSq it.quat.eval = 1 := by
  have hk : it.k = 1 ∨ it.k = 2 ∨ it.k = 3 := by
    simp only [Item.ok, Bool.or_eq_true, beq_iff_eq] at h; tauto
  have hc := cosD_eval _ hk
  have hs := sinD_eval _ hk
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 2 ^ it.k)
  simp only [Item.quat]
  cases it.neg <;> cases it.ax <;>
    simp [QD.eval, Quat.normSq, Dy.eval_zero, Dy.eval_neg, hc, hs, hcs]

theorem normSq_wordQ : ∀ (items : List Item) (acc : QD), (∀ it ∈ items, it.ok = true) →
    Quat.normSq acc.eval = 1 →
    Quat.normSq (items.foldl (fun q it ↦ QD.mul it.quat q) acc).eval = 1
  | [], _, _, h => h
  | it :: items, acc, h, ha => by
    simp only [List.foldl_cons]
    refine normSq_wordQ items _ (fun j hj ↦ h j (by simp [hj])) ?_
    rw [QD.eval_mul, Quat.normSq_mul, normSq_item it (h it (by simp)), ha, one_mul]

namespace WordCert

variable {dim : Nat}

/-- **A passing certificate bounds the word's error**, for every observable. -/
theorem bound (g : GammaCert) (w : WordCert) (hc : w.check g = true) (X : Pair dim)
    {O ρ : Square dim} (hO : Obs O) (hρ : ρ.PosSemidef) :
    ‖(O * (wordMat X w.items * ρ * (wordMat X w.items)ᴴ -
      rotOf w.theta X.P * ρ * (rotOf w.theta X.P)ᴴ)).trace‖ ≤ (w.eps : ℝ) * ρ.trace.re := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc] at hc
  obtain ⟨hg, hok, hch, he2, helen, hl0, hh0, hsl0, hsl, hsh, hsh0, ht, heta, hdot⟩ := hc
  set u := (wordQ w.items).eval with hu
  have hun : Quat.normSq u = 1 := by
    have := normSq_wordQ w.items QD.one hok (by rw [QD.eval_one]; simp [Quat.normSq])
    simpa [wordQ] using! this
  set v : Quat := ⟨Real.cos w.theta, Real.sin w.theta, 0, 0⟩ with hv
  have hvn : Quat.normSq v = 1 := by
    simp only [hv, Quat.normSq]; nlinarith [Real.cos_sq_add_sin_sq w.theta]
  have hU := qm_wordQ X w.items hok
  have hV := X.rot_P w.theta
  -- brackets for `cos φ` and `sin φ`
  have hl0' : (((w.chain.head?.map Prod.fst).getD 0 : ℚ) : ℝ) ≤ Real.sqrtTwoAddSeries 0 0 := by
    rw [Real.sqrtTwoAddSeries_zero]; exact_mod_cast hl0
  have hh0' : Real.sqrtTwoAddSeries 0 0 ≤ (((w.chain.head?.map Prod.snd).getD 0 : ℚ) : ℝ) := by
    rw [Real.sqrtTwoAddSeries_zero]; exact_mod_cast hh0
  have hcb := chain_bounds w.chain 0 hch hl0' hh0' (w.e - 1) (by omega)
  have hsb := chain_bounds w.chain 0 hch hl0' hh0' (w.e - 2) (by omega)
  simp only [Nat.zero_add] at hcb hsb
  have hcos : Real.cos (Real.pi / 2 ^ w.e) = Real.sqrtTwoAddSeries 0 (w.e - 1) / 2 := by
    have := Real.cos_pi_over_two_pow (w.e - 1)
    rwa [show w.e - 1 + 1 = w.e by omega] at this
  have hsin : Real.sin (Real.pi / 2 ^ w.e) = Real.sqrt (2 - Real.sqrtTwoAddSeries 0 (w.e - 2)) / 2 := by
    have := Real.sin_pi_over_two_pow_succ (w.e - 2)
    rwa [show w.e - 2 + 2 = w.e by omega] at this
  have hlt2 := Real.sqrtTwoAddSeries_lt_two (w.e - 2)
  have hsl' : ((w.sinL * w.sinL : ℚ) : ℝ) ≤ ((2 - (w.chain[w.e - 2]!).2 : ℚ) : ℝ) := by
    exact_mod_cast hsl
  have hsh' : ((2 - (w.chain[w.e - 2]!).1 : ℚ) : ℝ) ≤ ((w.sinH * w.sinH : ℚ) : ℝ) := by
    exact_mod_cast hsh
  push_cast at hsl' hsh'
  have hsq := sqrt_bracket (x := 2 - Real.sqrtTwoAddSeries 0 (w.e - 2)) (by linarith) hsl0
    (by linarith [hsb.2]) hsh0 (by linarith [hsb.1])
  have hcosL : ((w.cosL : ℚ) : ℝ) ≤ Real.cos w.theta := by
    simp only [theta, cosL]; split_ifs <;> simp only [Real.cos_neg, hcos] <;> push_cast <;>
      linarith [hcb.1]
  have hcosH : Real.cos w.theta ≤ ((w.cosH : ℚ) : ℝ) := by
    simp only [theta, cosH]; split_ifs <;> simp only [Real.cos_neg, hcos] <;> push_cast <;>
      linarith [hcb.2]
  have hsinL : ((w.sinLo : ℚ) : ℝ) ≤ Real.sin w.theta := by
    simp only [theta, sinLo]; split_ifs <;> simp only [Real.sin_neg, hsin] <;> push_cast <;>
      linarith [hsq.1, hsq.2]
  have hsinH : Real.sin w.theta ≤ ((w.sinHi : ℚ) : ℝ) := by
    simp only [theta, sinHi]; split_ifs <;> simp only [Real.sin_neg, hsin] <;> push_cast <;>
      linarith [hsq.1, hsq.2]
  -- brackets for the inner product
  have hq := (wordQ w.items)
  have ha1 := Dy.lo_le g hg (wordQ w.items).a
  have ha2 := Dy.le_hi g hg (wordQ w.items).a
  have hb1 := Dy.lo_le g hg (wordQ w.items).b
  have hb2 := Dy.le_hi g hg (wordQ w.items).b
  have hdoteq : Quat.dot u v = u.a * Real.cos w.theta + u.b * Real.sin w.theta := by
    simp [Quat.dot, hv]
  have hlo : ((w.dotLo g : ℚ) : ℝ) ≤ Quat.dot u v := by
    rw [hdoteq]; simp only [dotLo]; push_cast
    exact add_le_add (mulLo_le ha1 ha2 hcosL hcosH) (mulLo_le hb1 hb2 hsinL hsinH)
  have hhi : Quat.dot u v ≤ ((w.dotHi g : ℚ) : ℝ) := by
    rw [hdoteq]; simp only [dotHi]; push_cast
    exact add_le_add (le_mulHi ha1 ha2 hcosL hcosH) (le_mulHi hb1 hb2 hsinL hsinH)
  have hη : 1 - Quat.dot u v ^ 2 ≤ (w.eta : ℝ) := by
    rcases hdot with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (0 : ℝ) < w.dotLo g := by exact_mod_cast h1
      have h2' : ((1 - w.dotLo g * w.dotLo g : ℚ) : ℝ) ≤ w.eta := by exact_mod_cast h2
      push_cast at h2'
      nlinarith
    · have h1' : ((w.dotHi g : ℚ) : ℝ) < 0 := by exact_mod_cast h1
      have h2' : ((1 - w.dotHi g * w.dotHi g : ℚ) : ℝ) ≤ w.eta := by exact_mod_cast h2
      push_cast at h2'
      nlinarith
  have ht' : (0 : ℝ) < w.t := by exact_mod_cast ht
  rw [hU, hV]
  have := conj_bound X hun hvn hO hρ hη ht'
  simpa [eps] using! this

end WordCert

end FormalRV.Descent.Passes.ExactQuat
