import FormalRV.Compile.Passes.Fuse.FusionAlgebra
import FormalRV.PPM.Rules.EightTToCCZScheme

/-!
# The `CCZ` algebra (`fuse-ccz`, docs §8.12)

Three commuting involutions `A B C` (the data's `Z_a`, `Z_b`, `Z_c`) have eight joint
eigenprojectors `E3 a b c = Π_a(A) Π_b(B) Π_c(C)` (`Π_false = Π₊`, `Π_true = Π₋`): orthogonal
idempotents summing to one.  An operator `diag3 f = Σ f a b c • E3 a b c` is diagonal in them,
and such operators multiply pointwise (`diag3_mul`).  Every operator the `CCZ` fusion applies to
the data is one: ppmc's seven `T`-rotations, `CCZ` itself, the `CZ` and `Z` fix-ups.  So each
identity between them is an identity between functions on eight points.

* `diag3_mul`, `diag3_one`, `diag3_add`, `diag3_smul`: the diagonal operators form an algebra.
* `diag3_a`, `diag3_b`, `diag3_c`: an operator that reads one sign is a combination of that
  involution's two eigenprojectors; so `A = diag3 (sign a)` and so on (`A_diag3`).
* `rot_diag3`: `Π₊(P) + φ Π₋(P)` for a diagonal involution `P`.
* `tRots_ccz`: ppmc's seven `T`-rotations on `A`, `B`, `C`, `AB`, `AC`, `BC` (inverse) and
  `ABC` compose to `CCZ` exactly (`EightTToCCZ.eightT_ccz_phase`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Framework.EightTToCCZ (ω ω_pow_four ω_pow_eight ω_pow_mod_eight cczPhase)

section diag3

variable {n : Nat}

/-- The eigenprojector of an involution at a sign: `Π₋` when `b`, else `Π₊`. -/
noncomputable def eproj (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if b then eigM P else eigP P

variable {P Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem eproj_mul_eproj (hP : P * P = 1) (b b' : Bool) :
    eproj P b * eproj P b' = if b = b' then eproj P b else 0 := by
  cases b <;> cases b' <;> simp [eproj, eigP_idem hP, eigM_idem hP, eigP_eigM hP, eigM_eigP hP]

theorem eproj_sum (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    eproj P true + eproj P false = 1 := by
  simp only [eproj, ite_true, Bool.false_eq_true, ite_false]
  rw [add_comm]; exact eigP_add_eigM

theorem eproj_comm (h : Q * P = P * Q) (b b' : Bool) :
    eproj Q b' * eproj P b = eproj P b * eproj Q b' := by
  cases b <;> cases b' <;>
    simp only [eproj, eigP, eigM, Bool.false_eq_true, ite_false, ite_true, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, h] <;> module

/-- Three commuting involutions. -/
structure Tri (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop where
  sqA : A * A = 1
  sqB : B * B = 1
  sqC : C * C = 1
  ab : B * A = A * B
  ac : C * A = A * C
  bc : C * B = B * C

variable {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- The joint eigenprojector at signs `a b c`. -/
noncomputable def E3 (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b c : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  eproj A a * eproj B b * eproj C c

theorem E3_mul (h : Tri A B C) (a b c a' b' c' : Bool) :
    E3 A B C a b c * E3 A B C a' b' c' =
      if a = a' ∧ b = b' ∧ c = c' then E3 A B C a b c else 0 := by
  have key : E3 A B C a b c * E3 A B C a' b' c' =
      (eproj A a * eproj A a') * ((eproj B b * eproj B b') * (eproj C c * eproj C c')) := by
    simp only [E3, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eproj C c) (eproj A a'), eproj_comm h.ac,
      Matrix.mul_assoc (eproj A a') (eproj C c),
      ← Matrix.mul_assoc (eproj B b) (eproj A a'), eproj_comm h.ab,
      Matrix.mul_assoc (eproj A a') (eproj B b),
      ← Matrix.mul_assoc (eproj C c) (eproj B b'), eproj_comm h.bc,
      Matrix.mul_assoc (eproj B b') (eproj C c)]
  rw [key, eproj_mul_eproj h.sqA, eproj_mul_eproj h.sqB, eproj_mul_eproj h.sqC]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc, E3, Matrix.mul_assoc]

/-- An operator diagonal in the joint eigenprojectors. -/
noncomputable def diag3 (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (f : Bool → Bool → Bool → ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f a b c • E3 A B C a b c

theorem diag3_expand (f : Bool → Bool → Bool → ℂ) :
    diag3 A B C f =
      f true true true • E3 A B C true true true + f true true false • E3 A B C true true false +
      (f true false true • E3 A B C true false true +
        f true false false • E3 A B C true false false) +
      ((f false true true • E3 A B C false true true +
          f false true false • E3 A B C false true false) +
        (f false false true • E3 A B C false false true +
          f false false false • E3 A B C false false false)) := by
  simp only [diag3, Fintype.sum_bool]

theorem diag3_mul (h : Tri A B C) (f g : Bool → Bool → Bool → ℂ) :
    diag3 A B C f * diag3 A B C g = diag3 A B C (fun a b c ↦ f a b c * g a b c) := by
  simp only [diag3, Fintype.sum_bool, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, E3_mul h, smul_smul]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, false_and, and_true,
    true_and, ite_true, ite_false, smul_zero, add_zero, zero_add]
  module

theorem diag3_add (f g : Bool → Bool → Bool → ℂ) :
    diag3 A B C f + diag3 A B C g = diag3 A B C (fun a b c ↦ f a b c + g a b c) := by
  simp only [diag3, Fintype.sum_bool, add_smul]
  abel

theorem diag3_smul (k : ℂ) (f : Bool → Bool → Bool → ℂ) :
    k • diag3 A B C f = diag3 A B C (fun a b c ↦ k * f a b c) := by
  simp only [diag3, Fintype.sum_bool, smul_add, smul_smul]

theorem diag3_congr {f g : Bool → Bool → Bool → ℂ} (h : ∀ a b c, f a b c = g a b c) :
    diag3 A B C f = diag3 A B C g := by
  have : f = g := funext fun a ↦ funext fun b ↦ funext fun c ↦ h a b c
  rw [this]

/-- An operator that reads the first sign only. -/
theorem diag3_a (φ : Bool → ℂ) :
    diag3 A B C (fun a _ _ ↦ φ a) = φ true • eproj A true + φ false • eproj A false := by
  have hB := eproj_sum B
  have hC := eproj_sum C
  calc diag3 A B C (fun a _ _ ↦ φ a)
      = φ true • (eproj A true * ((eproj B true + eproj B false) *
            (eproj C true + eproj C false))) +
          φ false • (eproj A false * ((eproj B true + eproj B false) *
            (eproj C true + eproj C false))) := by
        simp only [diag3, Fintype.sum_bool, E3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        module
    _ = _ := by simp only [hB, hC, Matrix.mul_one]

/-- An operator that reads the second sign only. -/
theorem diag3_b (h : Tri A B C) (φ : Bool → ℂ) :
    diag3 A B C (fun _ b _ ↦ φ b) = φ true • eproj B true + φ false • eproj B false := by
  have hA := eproj_sum A
  have hC := eproj_sum C
  have hcomm : ∀ a b, eproj A a * eproj B b = eproj B b * eproj A a :=
    fun a b ↦ (eproj_comm h.ab a b).symm
  calc diag3 A B C (fun _ b _ ↦ φ b)
      = φ true • (eproj B true * ((eproj A true + eproj A false) *
            (eproj C true + eproj C false))) +
          φ false • (eproj B false * ((eproj A true + eproj A false) *
            (eproj C true + eproj C false))) := by
        simp only [diag3, Fintype.sum_bool, E3, hcomm, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_assoc]
        module
    _ = _ := by simp only [hA, hC, Matrix.mul_one]

/-- An operator that reads the third sign only. -/
theorem diag3_c (h : Tri A B C) (φ : Bool → ℂ) :
    diag3 A B C (fun _ _ c ↦ φ c) = φ true • eproj C true + φ false • eproj C false := by
  have hA := eproj_sum A
  have hB := eproj_sum B
  have hcommA : ∀ a c, eproj A a * eproj C c = eproj C c * eproj A a :=
    fun a c ↦ (eproj_comm h.ac a c).symm
  have hcommB : ∀ b c, eproj B b * eproj C c = eproj C c * eproj B b :=
    fun b c ↦ (eproj_comm h.bc b c).symm
  calc diag3 A B C (fun _ _ c ↦ φ c)
      = φ true • (eproj C true * ((eproj A true + eproj A false) *
            (eproj B true + eproj B false))) +
          φ false • (eproj C false * ((eproj A true + eproj A false) *
            (eproj B true + eproj B false))) := by
        simp only [diag3, Fintype.sum_bool, E3, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc, hcommB]
        simp only [← Matrix.mul_assoc, hcommA]
        module
    _ = _ := by simp only [hA, hB, Matrix.mul_one]

theorem diag3_one (h : Tri A B C) : diag3 A B C (fun _ _ _ ↦ 1) = 1 := by
  rw [diag3_a (φ := fun _ ↦ 1), one_smul, one_smul, eproj_sum]

theorem eproj_true_eq : eproj P true = eigM P := by simp [eproj]

theorem eproj_false_eq : eproj P false = eigP P := by simp [eproj]

/-- The sign of an involution at its eigenprojector. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem A_diag3 : A = diag3 A B C (fun a _ _ ↦ sgn a) := by
  conv_lhs => rw [← eigP_sub_eigM (P := A)]
  rw [diag3_a, eproj_true_eq, eproj_false_eq]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
  abel

theorem B_diag3 (h : Tri A B C) : B = diag3 A B C (fun _ b _ ↦ sgn b) := by
  conv_lhs => rw [← eigP_sub_eigM (P := B)]
  rw [diag3_b h, eproj_true_eq, eproj_false_eq]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
  abel

theorem C_diag3 (h : Tri A B C) : C = diag3 A B C (fun _ _ c ↦ sgn c) := by
  conv_lhs => rw [← eigP_sub_eigM (P := C)]
  rw [diag3_c h, eproj_true_eq, eproj_false_eq]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
  abel

theorem diag3_sub (f g : Bool → Bool → Bool → ℂ) :
    diag3 A B C f - diag3 A B C g = diag3 A B C (fun a b c ↦ f a b c - g a b c) := by
  simp only [diag3, Fintype.sum_bool, sub_smul]
  abel

theorem eigP_diag3 (h : Tri A B C) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : Bool → Bool → Bool → Bool} (hP : P = diag3 A B C (fun a b c ↦ sgn (p a b c))) :
    eigP P = diag3 A B C (fun a b c ↦ if p a b c then 0 else 1) := by
  show (1 / 2 : ℂ) • (1 + P) = _
  rw [hP, ← diag3_one h, diag3_add, diag3_smul]
  exact diag3_congr fun a b c ↦ by cases p a b c <;> simp [sgn] <;> norm_num

theorem eigM_diag3 (h : Tri A B C) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : Bool → Bool → Bool → Bool} (hP : P = diag3 A B C (fun a b c ↦ sgn (p a b c))) :
    eigM P = diag3 A B C (fun a b c ↦ if p a b c then 1 else 0) := by
  show (1 / 2 : ℂ) • (1 - P) = _
  rw [hP, ← diag3_one h, diag3_sub, diag3_smul]
  exact diag3_congr fun a b c ↦ by cases p a b c <;> simp [sgn] <;> norm_num

/-- A rotation `Π₊(P) + φ Π₋(P)` of a diagonal involution with sign `(-1)^p`. -/
theorem rot_diag3 (h : Tri A B C) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : Bool → Bool → Bool → Bool} (hP : P = diag3 A B C (fun a b c ↦ sgn (p a b c))) (φ : ℂ) :
    eigP P + φ • eigM P = diag3 A B C (fun a b c ↦ if p a b c then φ else 1) := by
  rw [eigP_diag3 h hP, eigM_diag3 h hP, diag3_smul, diag3_add]
  exact diag3_congr fun a b c ↦ by cases p a b c <;> simp

end diag3

/-! ## ppmc's seven `T`-rotations are `CCZ` -/

section tccz

variable {n : Nat} {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem star_ω : star ω = ω ^ 7 := by
  have h8 := ω_pow_eight
  have hne : ω ≠ 0 := by unfold ω; exact Complex.exp_ne_zero _
  have hnorm : ω * star ω = 1 := by
    unfold ω
    rw [← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
      map_div₀, Complex.conj_ofReal, map_ofNat]
    rw [show Complex.I * (↑Real.pi / 4) + -Complex.I * (↑Real.pi / 4) = 0 by ring,
      Complex.exp_zero]
  have : ω * ω ^ 7 = 1 := by rw [← pow_succ']; exact h8
  calc star ω = (ω * ω ^ 7) * star ω := by rw [this, one_mul]
    _ = ω ^ 7 * (ω * star ω) := by ring
    _ = ω ^ 7 := by rw [hnorm, mul_one]

/-- `CCZ` on the three signs. -/
noncomputable def ccz3 (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diag3 A B C cczPhase

/-- **ppmc's seven `T`-rotations are `CCZ`**, exactly: `T` on `A`, `B`, `C`, `ABC` and `T†` on
`AB`, `AC`, `BC`, in any order since they commute. -/
theorem tRots_ccz (h : Tri A B C) :
    (eigP (A * B * C) + ω • eigM (A * B * C)) *
      ((eigP (B * C) + star ω • eigM (B * C)) *
        ((eigP (A * C) + star ω • eigM (A * C)) *
          ((eigP (A * B) + star ω • eigM (A * B)) *
            ((eigP C + ω • eigM C) * ((eigP B + ω • eigM B) * (eigP A + ω • eigM A)))))) =
      ccz3 A B C := by
  have hA : A = diag3 A B C (fun a _ _ ↦ sgn a) := A_diag3
  have hB : B = diag3 A B C (fun _ b _ ↦ sgn b) := B_diag3 h
  have hC : C = diag3 A B C (fun _ _ c ↦ sgn c) := C_diag3 h
  have sx : ∀ x y : Bool, sgn x * sgn y = sgn (xor x y) := by
    intro x y; cases x <;> cases y <;> simp [sgn]
  have prod : ∀ {X Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {f g : Bool → Bool → Bool → ℂ},
      X = diag3 A B C f → Y = diag3 A B C g → X * Y = diag3 A B C (fun a b c ↦ f a b c * g a b c) :=
    fun {X Y f g} hX hY ↦ by
      calc X * Y = diag3 A B C f * diag3 A B C g := by rw [← hX, ← hY]
        _ = _ := diag3_mul h f g
  have hAB : A * B = diag3 A B C (fun a b _ ↦ sgn (xor a b)) :=
    (prod hA hB).trans (diag3_congr fun a b c ↦ sx a b)
  have hAC : A * C = diag3 A B C (fun a _ c ↦ sgn (xor a c)) :=
    (prod hA hC).trans (diag3_congr fun a b c ↦ sx a c)
  have hBC : B * C = diag3 A B C (fun _ b c ↦ sgn (xor b c)) :=
    (prod hB hC).trans (diag3_congr fun a b c ↦ sx b c)
  have hABC : A * B * C = diag3 A B C (fun a b c ↦ sgn (xor (xor a b) c)) :=
    (prod hAB hC).trans (diag3_congr fun a b c ↦ sx _ c)
  rw [rot_diag3 h hABC, rot_diag3 h hBC, rot_diag3 h hAC, rot_diag3 h hAB, rot_diag3 h hC,
    rot_diag3 h hB, rot_diag3 h hA]
  simp only [diag3_mul h]
  refine diag3_congr fun a b c ↦ ?_
  rw [star_ω]
  cases a <;> cases b <;> cases c <;> simp [cczPhase] <;> ring_nf <;>
    rw [ω_pow_mod_eight] <;> norm_num [ω_pow_four]

end tccz

/-! ## One `|T⟩` injection -/

section tinject

open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.PreparationExecution (ket)
open FormalRV.Compile.Passes.WireView

variable {n : Nat} (y : Fin n) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- The amplitude of a `|T⟩`-injection branch. -/
noncomputable def tAmp (a b : Bool) : ℂ :=
  if a then (if b then -1 else 1) * ω / 2 else 1 / 2

/-- The phase a `|T⟩` injection leaves on `P`'s `-1` eigenspace: `ω` (a `T`), or `ω̄` (a `T†`,
which ppmc corrects by a quarter) when the first outcome is `1`. -/
noncomputable def tPhase (a : Bool) : ℂ := if a then star ω else ω

theorem tz_colA (a b : Bool) :
    1 * (projHalf (FormalRV.BQCode.Pauli.X).toMatrix b *
      (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix a * col 1 ω)) =
    (if a then (if b then -1 else 1) * ω / 2 else 1 / 2) • col 1 (if b then -1 else 1) := by
  rw [pauliZ_eq, pauliX_eq]
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

theorem tz_colB (a b : Bool) :
    (if b then -1 else 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (projHalf (FormalRV.BQCode.Pauli.X).toMatrix b *
        (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix (!a) * col 1 ω)) =
    (if a then (if b then -1 else 1) / 2 else ω / 2) • col 1 (if b then -1 else 1) := by
  rw [pauliZ_eq, pauliX_eq]
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

/-- **One `|T⟩` injection on the axis `P`**: prepare `|T⟩` on the port `y`, measure `P Z_y`
(outcome `a`) and `X_y` (outcome `b`), apply `P` when `b`.  On the data this is
`tAmp a b · (Π₊ + tPhase a · Π₋)`: a `T` when `a` is `0`, a `T†` up to phase when it is `1`; the
port is left in `|±⟩`. -/
theorem tinject_op (hP : P * P = 1) (hPy : OffWire n y P) (a b : Bool) :
    (if b then P else 1) *
      (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
        (projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a * wireOp n y (col 1 ω))) =
    (tAmp a b • (eigP P + tPhase a • eigM P)) * wireOp n y (col 1 (if b then -1 else 1)) := by
  have hF : (if b then P else 1) = J y P 1 (if b then -1 else 1) := by
    split
    · exact P_eq_J y
    · exact one_eq_J y
  rw [hF, mul_wireOp_eq_J y _ hP hPy, projHalf_J y, projHalf_wireOp, projHalf_neg]
  simp only [J_mul_wireOp y hP hPy, wireOp_mul_J y hP hPy, J_mul y hP hPy]
  rw [tz_colA a b, tz_colB a b, J_smul_col]
  congr 1
  have hω : ω * star ω = 1 := by
    rw [star_ω, ← pow_succ']; exact ω_pow_eight
  cases a <;> cases b <;>
    simp only [tAmp, tPhase, ite_true, ite_false, Bool.false_eq_true, smul_add, smul_smul] <;>
    congr 2 <;> ring_nf <;> simp [hω, show ω * (starRingEnd ℂ) ω = 1 from hω]

theorem ket_tState (c : Fin 2) :
    ket .tState ((bits (n := 1)).symm fun _ ↦ c) =
      if c = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else ω * ((Real.sqrt 2 : ℂ))⁻¹ := by
  show FormalRV.Framework.MagicStateTeleport.tKet (bits.symm fun _ : Fin 1 ↦ c) 0 = _
  rw [bits_symm_one]
  fin_cases c <;> simp [FormalRV.Framework.MagicStateTeleport.tKet, div_eq_mul_inv]

/-- The prepared column of `|T⟩`. -/
theorem ket_tState_col :
    col (ket .tState ((bits (n := 1)).symm fun _ ↦ 0))
        (ket .tState ((bits (n := 1)).symm fun _ ↦ 1)) =
      ((Real.sqrt 2 : ℂ)⁻¹) • col 1 ω := by
  rw [ket_tState, ket_tState]
  ext i j; fin_cases i <;> fin_cases j <;> simp [col, mul_comm]

theorem tAmp_norm (a b : Bool) : tAmp a b * star (tAmp a b) = 1 / 4 := by
  have hω : ω * star ω = 1 := by
    rw [star_ω, ← pow_succ']; exact ω_pow_eight
  cases a <;> cases b <;> simp [tAmp] <;> ring_nf
  all_goals first
    | (rw [show ω * (starRingEnd ℂ) ω = 1 from hω]; norm_num)
    | (rw [mul_comm, show ω * (starRingEnd ℂ) ω = 1 from hω]; norm_num)
    | (simp [show ω * (starRingEnd ℂ) ω = 1 from hω]; norm_num)
    | norm_num

/-- **The `|T⟩` injection on densities**: preparing `|T⟩` on the port `y`, the two measurements
and the frame, then resetting the dead port, is `¼ · Q (reset ρ) Q†` with
`Q = Π₊ + tPhase a · Π₋`, on every branch. -/
theorem tinject_density (hP : P * P = 1) (hPy : OffWire n y P) (W : Fin 1 → Fin n)
    (hW : W 0 = y) (a b : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y (((if b then P else 1) *
        (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
          projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a)) *
        prepW n W (fun p ↦ ket .tState (bits.symm p)) ρ *
      ((if b then P else 1) *
        (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
          projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a))ᴴ) =
    (1 / 4 : ℂ) • ((eigP P + tPhase a • eigM P) * reset0 n y ρ *
      (eigP P + tPhase a • eigM P)ᴴ) := by
  set K := (if b then P else 1) *
    (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
      projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a)
  set Q := eigP P + tPhase a • eigM P
  have hKC : K * wireOp n y (col 1 ω) =
      tAmp a b • (Q * wireOp n y (col 1 (if b then -1 else 1))) := by
    rw [← Matrix.smul_mul, ← tinject_op y hP hPy a b]
    simp only [K, Matrix.mul_assoc]
  have hprep : prepW n W (fun p ↦ ket .tState (bits.symm p)) ρ =
      ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) •
        (wireOp n y (col 1 ω) * reset0 n y ρ * (wireOp n y (col 1 ω))ᴴ) := by
    rw [prepW, insertOp_one, resets_one, hW]
    erw [ket_tState_col]
    rw [wireOp_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  have hQ := offWire_Q y hPy (tAmp a b * 0 + tPhase a)
  simp only [mul_zero, zero_add] at hQ
  set σ := reset0 n y ρ
  set CX := col 1 (if b then -1 else 1 : ℂ)
  have hKW : K * prepW n W (fun p ↦ ket .tState (bits.symm p)) ρ * Kᴴ =
      ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) •
        ((K * wireOp n y (col 1 ω)) * σ * (K * wireOp n y (col 1 ω))ᴴ) := by
    rw [hprep]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc reset0 n y (K * prepW n W (fun p ↦ ket .tState (bits.symm p)) ρ * Kᴴ)
      = reset0 n y ((((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          (tAmp a b * star (tAmp a b))) •
          (Q * (wireOp n y CX * σ * (wireOp n y CX)ᴴ) * Qᴴ)) := by
        rw [hKW, hKC]
        refine congrArg (reset0 n y) ?_
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
        refine congrArg₂ _ ?_ rfl
        ring
    _ = (1 / 4 : ℂ) • (Q * σ * Qᴴ) := by
        rw [reset0_smul, reset0_conj hQ (OffWire.conjTranspose hQ), reset0_col, tAmp_norm]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        refine congrArg₂ _ ?_ rfl
        have h2 : ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) = 1 / 2 := by
          rw [show star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ by simp]
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [h2]
        split <;> simp <;> ring

end tinject

/-! ## A `T` unit: the injection and its corrections -/

section tunit

variable {n : Nat} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- Rotations about one involution compose by their phases. -/
theorem rot_mul (hP : P * P = 1) (α β : ℂ) :
    (eigP P + α • eigM P) * (eigP P + β • eigM P) = eigP P + (α * β) • eigM P := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, eigP_idem hP,
    eigM_idem hP, eigP_eigM hP, eigM_eigP hP, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm β α]


/-- ppmc's correction: the quarter `Π₊ + i Π₋` after the `T†` branch is a `T`. -/
theorem quarter_tdag : Complex.I * star ω = ω := by
  rw [star_ω, ← FormalRV.Framework.MagicStateTeleport.ω_sq, ← pow_add]
  rw [ω_pow_mod_eight]
  norm_num

/-- A negative rotation's trailing quarter `Π₊ - i Π₋` after a `T` is a `T†`. -/
theorem negquarter_t : -Complex.I * ω = star ω := by
  rw [star_ω, ← FormalRV.Framework.MagicStateTeleport.ω_sq,
    show -(ω ^ 2) * ω = ω ^ 4 * ω ^ 3 by rw [ω_pow_four]; ring, ← pow_add]

/-- The phase of `injQ` with `u = false` is `i`. -/
theorem injPhase_false : injPhase false = Complex.I := by simp [injPhase]

theorem injPhase_true : injPhase true = -Complex.I := by simp [injPhase]

end tunit

/-! ## One ancilla of the `CCZ` state: the copy and its `X` readout -/

section copy

open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView

variable {n : Nat} (y : Fin n) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem copy_colA (m s : Bool) :
    projHalf (FormalRV.BQCode.Pauli.X).toMatrix s *
      (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix m * col 1 1) =
    (if s && m then -1 / 2 else 1 / 2 : ℂ) • col 1 (if s then -1 else 1) := by
  rw [pauliZ_eq, pauliX_eq]
  cases m <;> cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem copy_colB (m s : Bool) :
    projHalf (FormalRV.BQCode.Pauli.X).toMatrix s *
      (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix (!m) * col 1 1) =
    (if s && !m then -1 / 2 else 1 / 2 : ℂ) • col 1 (if s then -1 else 1) := by
  rw [pauliZ_eq, pauliX_eq]
  cases m <;> cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **One ancilla of the `CCZ` state**: `|+⟩` on the wire `y` (unnormalised), the surgery
`P Z_y` (outcome `m`) and the readout `X_y` (outcome `s`) leave `½ (-1)^(s m) P^s` on the
data and the wire in `|±⟩`: the copy of `P` into `y` is read out in `X`. -/
theorem copy_readout (hP : P * P = 1) (hPy : OffWire n y P) (m s : Bool) :
    projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) s *
      (projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) m * wireOp n y (col 1 1)) =
    ((if s && m then -1 / 2 else 1 / 2 : ℂ) • (if s then P else 1)) *
      wireOp n y (col 1 (if s then -1 else 1)) := by
  rw [mul_wireOp_eq_J y _ hP hPy, projHalf_J y, projHalf_wireOp, projHalf_neg]
  simp only [J_mul_wireOp y hP hPy, wireOp_mul_J y hP hPy]
  rw [copy_colA m s, copy_colB m s, J_smul_col]
  congr 1
  have hsP : (if s then P else 1) = eigP P + (if s then -1 else 1 : ℂ) • eigM P := by
    cases s
    · simp only [Bool.false_eq_true, ite_false, one_smul, eigP_add_eigM]
    · simp only [ite_true, neg_one_smul, ← sub_eq_add_neg, eigP_sub_eigM]
  rw [hsP, smul_add, smul_smul]
  cases m <;> cases s <;> norm_num

end copy

/-! ## `Z`-type operators are diagonal -/

section diagonal

open FormalRV.Compile.Passes.WireView
open FormalRV.PauliRotation (projHalf)

variable {n : Nat}

/-- The bit a wire holds in a basis state, as a Boolean. -/
def bitOf (i : Fin (2 ^ n)) (w : Fin n) : Bool := decide (bits i w = 1)

/-- An operator diagonal on one wire is diagonal on the register. -/
theorem wireOp_diagonal (w : Fin n) (d : Fin 2 → ℂ) :
    wireOp n w (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ d (bits i w)) := by
  ext i j
  simp only [wireOp, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    split_ifs with h1 h2
    · exact absurd (bits.injective (funext fun v ↦ by
        by_cases hv : v = w
        · subst hv; exact h2
        · exact h1 v hv)) hij
    · rfl
    · rfl

theorem wireOp_Z_diag (w : Fin n) :
    wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix =
      Matrix.diagonal (fun i ↦ sgn (bitOf i w)) := by
  have : (FormalRV.BQCode.Pauli.Z).toMatrix =
      Matrix.diagonal (fun c : Fin 2 ↦ sgn (decide (c = 1))) := by
    rw [pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [sgn]
  rw [this, wireOp_diagonal]
  rfl

theorem projHalf_diagonal (f : Fin (2 ^ n) → ℂ) (b : Bool) :
    projHalf (Matrix.diagonal f) b =
      Matrix.diagonal (fun i ↦ 2⁻¹ * (1 + (if b then -1 else 1) * f i)) := by
  ext i j
  simp only [projHalf, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

theorem eigM_diagonal (f : Fin (2 ^ n) → ℂ) :
    eigM (Matrix.diagonal f) = Matrix.diagonal (fun i ↦ 2⁻¹ * (1 - f i)) := by
  ext i j
  simp only [eigM, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

theorem eigP_diagonal (f : Fin (2 ^ n) → ℂ) :
    eigP (Matrix.diagonal f) = Matrix.diagonal (fun i ↦ 2⁻¹ * (1 + f i)) := by
  ext i j
  simp only [eigP, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

theorem eproj_diagonal (p : Fin (2 ^ n) → Bool) (a : Bool) :
    eproj (Matrix.diagonal fun i ↦ sgn (p i)) a =
      Matrix.diagonal (fun i ↦ if p i = a then 1 else 0) := by
  cases a <;> simp only [eproj, Bool.false_eq_true, ite_false, ite_true, eigM_diagonal,
    eigP_diagonal] <;> congr 1 <;> funext i <;> cases p i <;> simp [sgn] <;> norm_num

/-- A `diag3` of three diagonal involutions is diagonal. -/
theorem diag3_diagonal (p q r : Fin (2 ^ n) → Bool) (f : Bool → Bool → Bool → ℂ) :
    diag3 (Matrix.diagonal fun i ↦ sgn (p i)) (Matrix.diagonal fun i ↦ sgn (q i))
        (Matrix.diagonal fun i ↦ sgn (r i)) f =
      Matrix.diagonal (fun i ↦ f (p i) (q i) (r i)) := by
  simp only [diag3, E3, eproj_diagonal, Matrix.diagonal_mul_diagonal, Fintype.sum_bool,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext i
  rcases hp : p i <;> rcases hq : q i <;> rcases hr : r i <;> simp [hp, hq, hr]

end diagonal

/-! ## The `|CCZ⟩` state as an insertion -/

section cczstate

open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.PreparationExecution (ket)
open FormalRV.PauliRotation (projHalf)

variable {n : Nat}

/-- A phase on the inserted basis states is a diagonal operator after the insertion. -/
theorem insertOp_phase {k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W)
    (φ ψ : Bits k → ℂ) :
    insertOp n W (fun p ↦ φ p * ψ p) =
      Matrix.diagonal (fun i ↦ φ (fun t ↦ bits i (W t))) * insertOp n W ψ := by
  ext i j
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  obtain ⟨y, rfl⟩ := bits.symm.surjective j
  rw [Matrix.diagonal_mul, insertOp_apply hW, insertOp_apply hW]
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> simp

/-- Inserting the all-ones vector is inserting `|0⟩ + |1⟩` on every wire. -/
theorem insertOp_ones {k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W) :
    insertOp n W (fun _ ↦ 1) = (List.ofFn fun t ↦ wireOp n (W t) (col 1 1)).prod := by
  ext i j
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  obtain ⟨y, rfl⟩ := bits.symm.surjective j
  rw [insertOp_apply hW, ofFn_wireOp_apply n k W hW]
  have hcol : ∀ r c : Fin 2, col 1 1 r c = if c = 0 then 1 else 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [col]
  simp only [hcol]
  rw [Finset.prod_boole]
  by_cases h1 : ∀ v, (∀ t, W t ≠ v) → x v = y v <;>
    by_cases h2 : ∀ t, y (W t) = 0 <;> simp [h1, h2]

/-- The `|CCZ⟩` ket: `(-1)^(p₀ p₁ p₂) / √8`. -/
theorem ket_ccz (p : Bits 3) :
    ket .cczState (bits.symm p) =
      cczPhase (decide (p 0 = 1)) (decide (p 1 = 1)) (decide (p 2 = 1)) * ((Real.sqrt 8 : ℂ))⁻¹ := by
  show (if ((bits.symm p : Fin (2 ^ 3)) : Nat) = 7 then -1 else 1) / (Real.sqrt 8 : ℂ) = _
  rw [bits_symm_val, Fin.sum_univ_three]
  generalize p 0 = a
  generalize p 1 = b
  generalize p 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cczPhase, div_eq_mul_inv]

theorem insertOp_const {k : Nat} (W : Fin k → Fin n) (ψ : Bits k → ℂ) (c : ℂ) :
    insertOp n W (fun p ↦ c * ψ p) = c • insertOp n W ψ := by
  simp only [insertOp, Finset.smul_sum, smul_smul]

/-- **The `|CCZ⟩` insertion** on the wires `W`: `CCZ` on them after `|+++⟩` (unnormalised),
over `√8`. -/
theorem insertOp_ccz {W : Fin 3 → Fin n} (hW : Function.Injective W) :
    insertOp n W (fun p ↦ ket .cczState (bits.symm p)) =
      ((Real.sqrt 8 : ℂ))⁻¹ • (Matrix.diagonal (fun i ↦
          cczPhase (bitOf i (W 0)) (bitOf i (W 1)) (bitOf i (W 2))) *
        (wireOp n (W 0) (col 1 1) * (wireOp n (W 1) (col 1 1) * wireOp n (W 2) (col 1 1)))) := by
  have e : (fun p : Bits 3 ↦ ket .cczState (bits.symm p)) = fun p ↦
      cczPhase (decide (p 0 = 1)) (decide (p 1 = 1)) (decide (p 2 = 1)) *
        (((Real.sqrt 8 : ℂ))⁻¹ * 1) := by
    funext p; rw [ket_ccz, mul_one]
  rw [e, insertOp_phase hW, insertOp_const, insertOp_ones hW]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.mul_smul]
  rfl

variable (a b c x y z : Fin n)

/-- `Z` on a wire. -/
noncomputable abbrev zW (w : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix

/-- `CCZ` on three wires. -/
noncomputable def cczW : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (fun i ↦ cczPhase (bitOf i x) (bitOf i y) (bitOf i z))

/-- **The copy**: after the surgeries `Z_a Z_x = (-1)^ma`, `Z_b Z_y`, `Z_c Z_z`, a `CCZ` on the
ancillas `x y z` is a `CCZ` on the data with its signs shifted by the outcomes. -/
theorem zcopy_ccz (ma mb mc : Bool) :
    projHalf (zW c * zW z) mc * (projHalf (zW b * zW y) mb *
        (projHalf (zW a * zW x) ma * cczW x y z)) =
      diag3 (zW a) (zW b) (zW c) (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc)) *
        (projHalf (zW c * zW z) mc * (projHalf (zW b * zW y) mb * projHalf (zW a * zW x) ma)) := by
  simp only [zW, wireOp_Z_diag, diag3_diagonal, cczW, Matrix.diagonal_mul_diagonal,
    projHalf_diagonal]
  refine congrArg Matrix.diagonal ?_
  funext i
  rcases ha : bitOf i a <;> rcases hb : bitOf i b <;> rcases hc : bitOf i c <;>
    rcases hx : bitOf i x <;> rcases hy : bitOf i y <;> rcases hz : bitOf i z <;>
    cases ma <;> cases mb <;> cases mc <;> simp [sgn, cczPhase] <;> norm_num

/-- The `X` readout of an ancilla wire. -/
noncomputable abbrev xR (w : Fin n) (s : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  projHalf (wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix) s

/-- The surgery of the data wire `d` with its ancilla `w`. -/
noncomputable abbrev zzR (d w : Fin n) (m : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  projHalf (zW d * zW w) m

theorem zzR_comm (d w d' w' : Fin n) (m m' : Bool) :
    zzR d w m * zzR d' w' m' = zzR d' w' m' * zzR d w m := by
  simp only [zzR, zW, wireOp_Z_diag, Matrix.diagonal_mul_diagonal, projHalf_diagonal]
  congr 1; funext i; ring

theorem offWire_zzR {d w v : Fin n} (hd : d ≠ v) (hw : w ≠ v) (m : Bool) :
    OffWire n v (zzR d w m) :=
  offWire_projHalf' (OffWire.mul (offWire_wireOp hd _) (offWire_wireOp hw _)) m

theorem xR_comm_mul {w : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : OffWire n w M)
    (s : Bool) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    xR w s * (M * N) = M * (xR w s * N) := by
  rw [xR, projHalf_wireOp]; exact wireOp_comm_mul w hM _ N

theorem offWire_xR {w v : Fin n} (h : w ≠ v) (s : Bool) : OffWire n v (xR w s) := by
  rw [xR, projHalf_wireOp]; exact offWire_wireOp h _

/-- The ancilla's state after its readout. -/
noncomputable abbrev xD (w : Fin n) (s : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n w (col 1 (if s then -1 else 1))

/-- The scalar one ancilla's copy and readout leave. -/
noncomputable def kap (s m : Bool) : ℂ := if s && m then -1 / 2 else 1 / 2

/-- `P` when `s`. -/
noncomputable abbrev zIf (d : Fin n) (s : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if s then zW d else 1

theorem offWire_zIf {d v : Fin n} (h : d ≠ v) (s : Bool) : OffWire n v (zIf d s) := by
  unfold zIf; split
  · exact offWire_wireOp h _
  · exact OffWire.one

/-- **The three readouts**: after the surgeries on the three copies (`|+⟩` unnormalised on
`x y z`), the `X` readouts leave `κ · Z_a^sx Z_b^sy Z_c^sz` on the data and each ancilla in
`|±⟩`. -/
theorem three_readouts (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (ma mb mc sx sy sz : Bool) :
    xR z sz * (xR y sy * (xR x sx * (zzR c z mc * (zzR b y mb * (zzR a x ma *
        (wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1)))))))) =
      (kap sx ma * kap sy mb * kap sz mc) •
        ((zIf a sx * (zIf b sy * zIf c sz)) * (xD x sx * (xD y sy * xD z sz))) := by
  -- the copies of the three data qubits, each with its own readout
  have hG : ∀ (d w : Fin n) (m s : Bool), d ≠ w →
      xR w s * (zzR d w m * wireOp n w (col 1 1)) = (kap s m • zIf d s) * xD w s := by
    intro d w m s hdw
    have := copy_readout (n := n) w (P := zW d) (Fusion.wireOp_pauliZ_sq d)
      (offWire_wireOp hdw _) m s
    simpa only [kap, zIf, xD] using! this
  -- step 1: the surgeries past each other and past the other copies' columns
  rw [← Matrix.mul_assoc (zzR b y mb) (zzR a x ma), zzR_comm b y a x,
    Matrix.mul_assoc (zzR a x ma) (zzR b y mb),
    ← Matrix.mul_assoc (zzR c z mc) (zzR a x ma), zzR_comm c z a x,
    Matrix.mul_assoc (zzR a x ma) (zzR c z mc)]
  rw [← wireOp_comm_mul x (offWire_zzR hbx (Ne.symm hxy) mb) (col 1 1),
    ← wireOp_comm_mul x (offWire_zzR hcx (Ne.symm hxz) mc) (col 1 1)]
  -- the first copy: `G_x`
  rw [show xR x sx * (zzR a x ma * (wireOp n x (col 1 1) * (zzR c z mc * (zzR b y mb *
      (wireOp n y (col 1 1) * wireOp n z (col 1 1)))))) =
      (xR x sx * (zzR a x ma * wireOp n x (col 1 1))) * (zzR c z mc * (zzR b y mb *
      (wireOp n y (col 1 1) * wireOp n z (col 1 1)))) by simp only [Matrix.mul_assoc]]
  have hGx_y : OffWire n y (xR x sx * (zzR a x ma * wireOp n x (col 1 1))) :=
    OffWire.mul (offWire_xR hxy sx) (OffWire.mul (offWire_zzR hay hxy ma) (offWire_wireOp hxy _))
  have hGx_z : OffWire n z (xR x sx * (zzR a x ma * wireOp n x (col 1 1))) :=
    OffWire.mul (offWire_xR hxz sx) (OffWire.mul (offWire_zzR haz hxz ma) (offWire_wireOp hxz _))
  rw [xR_comm_mul hGx_y, xR_comm_mul hGx_z]
  -- the second and third copies
  rw [← Matrix.mul_assoc (zzR c z mc) (zzR b y mb), zzR_comm c z b y,
    Matrix.mul_assoc (zzR b y mb) (zzR c z mc),
    ← wireOp_comm_mul y (offWire_zzR hcy (Ne.symm hyz) mc) (col 1 1)]
  rw [show xR y sy * (zzR b y mb * (wireOp n y (col 1 1) * (zzR c z mc * wireOp n z (col 1 1)))) =
      (xR y sy * (zzR b y mb * wireOp n y (col 1 1))) * (zzR c z mc * wireOp n z (col 1 1)) by
    simp only [Matrix.mul_assoc]]
  have hGy_z : OffWire n z (xR y sy * (zzR b y mb * wireOp n y (col 1 1))) :=
    OffWire.mul (offWire_xR hyz sy) (OffWire.mul (offWire_zzR hbz hyz mb) (offWire_wireOp hyz _))
  rw [xR_comm_mul hGy_z, hG a x ma sx hax, hG b y mb sy hby, hG c z mc sz hcz]
  -- the data factors to the front
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [wireOp_comm_mul x (offWire_zIf hbx sy), wireOp_comm_mul y (offWire_zIf hcy sz),
    wireOp_comm_mul x (offWire_zIf hcx sz)]
  congr 1
  ring

theorem offWire_eproj {v : Fin n} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : OffWire n v P)
    (b : Bool) : OffWire n v (eproj P b) := by
  unfold eproj; split
  · exact offWire_eigM h
  · exact offWire_eigP h

theorem offWire_diag3 {v : Fin n} {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : OffWire n v A) (hB : OffWire n v B) (hC : OffWire n v C) (f : Bool → Bool → Bool → ℂ) :
    OffWire n v (diag3 A B C f) := by
  unfold diag3
  refine OffWire.sum _ fun p _ ↦ OffWire.sum _ fun q _ ↦ OffWire.sum _ fun r _ ↦ ?_
  exact OffWire.smul _ (OffWire.mul (OffWire.mul (offWire_eproj hA p) (offWire_eproj hB q))
    (offWire_eproj hC r))

theorem zW_tri {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Tri (zW a) (zW b) (zW c) :=
  ⟨Fusion.wireOp_pauliZ_sq a, Fusion.wireOp_pauliZ_sq b, Fusion.wireOp_pauliZ_sq c,
    WireView.wireOp_comm (Ne.symm hab) _ _, WireView.wireOp_comm (Ne.symm hac) _ _,
    WireView.wireOp_comm (Ne.symm hbc) _ _⟩

theorem zIf_diag3 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Bool) :
    zIf a s = diag3 (zW a) (zW b) (zW c) (fun p _ _ ↦ if s then sgn p else 1) ∧
    zIf b s = diag3 (zW a) (zW b) (zW c) (fun _ q _ ↦ if s then sgn q else 1) ∧
    zIf c s = diag3 (zW a) (zW b) (zW c) (fun _ _ r ↦ if s then sgn r else 1) := by
  have h := zW_tri hab hac hbc
  cases s
  · simp only [zIf, Bool.false_eq_true, ite_false]
    exact ⟨(diag3_one h).symm, (diag3_one h).symm, (diag3_one h).symm⟩
  · simp only [zIf, ite_true]
    exact ⟨A_diag3, B_diag3 h, C_diag3 h⟩

/-- **The `CCZ` teleportation, before the fix-ups**: the delivery of `|CCZ⟩` on `x y z`, the
surgeries `Z_a Z_x`, `Z_b Z_y`, `Z_c Z_z`, the readouts of `X_x X_y X_z` and the frames
`Z_a^sx Z_b^sy Z_c^sz` are `CCZ` on the data with its signs shifted by the surgeries' outcomes,
each ancilla left in `|±⟩`. -/
theorem ccz_teleport (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {W : Fin 3 → Fin n} (hW : Function.Injective W) (hW0 : W 0 = x)
    (hW1 : W 1 = y) (hW2 : W 2 = z) (ma mb mc sx sy sz : Bool) :
    (zIf c sz * (zIf b sy * zIf a sx)) *
      (xR z sz * (xR y sy * (xR x sx * (zzR c z mc * (zzR b y mb * (zzR a x ma *
        insertOp n W (fun p ↦ ket .cczState (bits.symm p)))))))) =
      (((Real.sqrt 8 : ℂ))⁻¹ * (kap sx ma * kap sy mb * kap sz mc)) •
        (diag3 (zW a) (zW b) (zW c) (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc)) *
          (xD x sx * (xD y sy * xD z sz))) := by
  have htri := zW_tri hab hac hbc
  set Sh := diag3 (zW a) (zW b) (zW c) (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc))
    with hSh
  rw [insertOp_ccz hW, hW0, hW1, hW2]
  simp only [Matrix.mul_smul]
  -- the copy: the surgeries turn `CCZ_xyz` into the shifted `CCZ` on the data
  have hcopy := zcopy_ccz a b c x y z ma mb mc
  have e1 : zzR c z mc * (zzR b y mb * (zzR a x ma * (cczW x y z *
      (wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1)))))) =
      Sh * (zzR c z mc * (zzR b y mb * (zzR a x ma *
        (wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1)))))) := by
    calc _ = (zzR c z mc * (zzR b y mb * (zzR a x ma * cczW x y z))) *
          (wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1))) := by
          simp only [Matrix.mul_assoc]
      _ = (Sh * (zzR c z mc * (zzR b y mb * zzR a x ma))) *
          (wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1))) := by
          rw [← hcopy]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [show cczW x y z = Matrix.diagonal (fun i ↦
      cczPhase (bitOf i x) (bitOf i y) (bitOf i z)) from rfl] at e1
  rw [e1]
  -- the readouts pass the data's `CCZ`
  have hSx := offWire_diag3 (offWire_wireOp hax (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hbx (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcx (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc))
  have hSy := offWire_diag3 (offWire_wireOp hay (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hby (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcy (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc))
  have hSz := offWire_diag3 (offWire_wireOp haz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hbz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc))
  rw [xR_comm_mul hSx, xR_comm_mul hSy, xR_comm_mul hSz,
    three_readouts a b c x y z hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz]
  -- the frames cancel the readouts' `Z`s
  obtain ⟨ha1, hb1, hc1⟩ := zIf_diag3 hab hac hbc sx
  obtain ⟨ha2, hb2, hc2⟩ := zIf_diag3 hab hac hbc sy
  obtain ⟨ha3, hb3, hc3⟩ := zIf_diag3 hab hac hbc sz
  have hframes : (zIf c sz * (zIf b sy * zIf a sx)) * (Sh * (zIf a sx * (zIf b sy * zIf c sz))) =
      Sh := by
    rw [ha1, hb2, hc3, hSh]
    simp only [diag3_mul htri]
    refine diag3_congr fun p q r ↦ ?_
    cases sx <;> cases sy <;> cases sz <;> cases p <;> cases q <;> cases r <;> simp [sgn]
  simp only [Matrix.mul_smul, smul_smul]
  refine congrArg₂ _ rfl ?_
  calc (zIf c sz * (zIf b sy * zIf a sx)) *
        (Sh * ((zIf a sx * (zIf b sy * zIf c sz)) * (xD x sx * (xD y sy * xD z sz))))
      = ((zIf c sz * (zIf b sy * zIf a sx)) * (Sh * (zIf a sx * (zIf b sy * zIf c sz)))) *
          (xD x sx * (xD y sy * xD z sz)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hframes]

end cczstate

/-! ## The fix-ups -/

section fixups

variable {n : Nat} {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- The fused `CZ` gadget's operator on two of the three involutions. -/
theorem cz_diag3 (h : Tri A B C) :
    eigP A + eigM A * B = diag3 A B C (fun p q _ ↦ if p && q then -1 else 1) ∧
    eigP A + eigM A * C = diag3 A B C (fun p _ r ↦ if p && r then -1 else 1) ∧
    eigP B + eigM B * C = diag3 A B C (fun _ q r ↦ if q && r then -1 else 1) := by
  have hA : A = diag3 A B C (fun p _ _ ↦ sgn p) := A_diag3
  have hB : B = diag3 A B C (fun _ q _ ↦ sgn q) := B_diag3 h
  have hC : C = diag3 A B C (fun _ _ r ↦ sgn r) := C_diag3 h
  have eP : ∀ {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {p : Bool → Bool → Bool → Bool},
      P = diag3 A B C (fun a b c ↦ sgn (p a b c)) →
      ∀ {Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {q : Bool → Bool → Bool → Bool},
      Q = diag3 A B C (fun a b c ↦ sgn (q a b c)) →
      eigP P + eigM P * Q = diag3 A B C (fun a b c ↦ if p a b c && q a b c then -1 else 1) := by
    intro P p hP Q q hQ
    rw [eigP_diag3 h hP, eigM_diag3 h hP]
    conv_lhs => rw [hQ]
    rw [diag3_mul h, diag3_add]
    exact diag3_congr fun a b c ↦ by cases p a b c <;> cases q a b c <;> simp [sgn]
  exact ⟨eP hA hB, eP hA hC, eP hB hC⟩

/-- **The fix-ups undo the shift**: after the teleportation's shifted `CCZ`, the guarded `CZ`s
(`CZ_bc` when `ma`, `CZ_ac` when `mb`, `CZ_ab` when `mc`, in that order) and the guarded
frames (`Z_c` when `ma ∧ mb`, `Z_b` when `ma ∧ mc`, `Z_a` when `mb ∧ mc`) leave `CCZ`, up to
the sign `(-1)^(ma mb mc)`. -/
theorem fixups_shift (h : Tri A B C) (ma mb mc : Bool) :
    (if mb && mc then A else 1) * ((if ma && mc then B else 1) * ((if ma && mb then C else 1) *
      ((if mc then eigP A + eigM A * B else 1) * ((if mb then eigP A + eigM A * C else 1) *
        ((if ma then eigP B + eigM B * C else 1) *
          diag3 A B C (fun p q r ↦ cczPhase (xor p ma) (xor q mb) (xor r mc))))))) =
      (if ma && mb && mc then -1 else 1 : ℂ) • ccz3 A B C := by
  obtain ⟨hab, hac, hbc⟩ := cz_diag3 h
  have hA : A = diag3 A B C (fun p _ _ ↦ sgn p) := A_diag3
  have hB : B = diag3 A B C (fun _ q _ ↦ sgn q) := B_diag3 h
  have hC : C = diag3 A B C (fun _ _ r ↦ sgn r) := C_diag3 h
  have h1 := diag3_one h
  have ite3 : ∀ (c : Bool) (f : Bool → Bool → Bool → ℂ),
      (if c then diag3 A B C f else 1) = diag3 A B C (fun p q r ↦ if c then f p q r else 1) := by
    intro c f; cases c
    · simp only [Bool.false_eq_true, ite_false]; exact h1.symm
    · simp
  have hA' : (if mb && mc then A else 1) =
      diag3 A B C (fun p q r ↦ if mb && mc then sgn p else 1) := by
    conv_lhs => rw [hA]
    exact ite3 _ _
  have hB' : (if ma && mc then B else 1) =
      diag3 A B C (fun p q r ↦ if ma && mc then sgn q else 1) := by
    conv_lhs => rw [hB]
    exact ite3 _ _
  have hC' : (if ma && mb then C else 1) =
      diag3 A B C (fun p q r ↦ if ma && mb then sgn r else 1) := by
    conv_lhs => rw [hC]
    exact ite3 _ _
  rw [hA', hB', hC', hab, hac, hbc, ite3, ite3, ite3]
  simp only [diag3_mul h, ccz3, diag3_smul]
  refine diag3_congr fun p q r ↦ ?_
  cases ma <;> cases mb <;> cases mc <;> cases p <;> cases q <;> cases r <;> simp [sgn, cczPhase]

end fixups

end FormalRV.Compile.Passes.Fusion
