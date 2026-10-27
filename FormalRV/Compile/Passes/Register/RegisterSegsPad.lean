import FormalRV.Compile.Passes.PadK
import FormalRV.Compile.Passes.Register.RegisterSegs

/-!
# A register of segments with unused logical qubits

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.6 (the padded form).

`RegisterSegs` for a family whose `k·c` logical slots are only partly used: segment `s` has
`count` blocks and `used ≤ k·count` logical qubits, the others in `|0⟩` (`PK`).  The register is
`opCat` of the segments' `V·PK` (`segMat`), the first segment on the low bits, on `Σ used` logical
bits: family `i` owns the logical wires `[LO_i, LO_i + used_i)` with `LO_i = Σ_{j<i} used_j`, the
numbering of a program with the families next to each other.

`regMatP_isometry`; `reg_factorP`, `reg_checkP`: as `reg_factor`, `reg_check`, for a used logical
wire `k·b + j < used`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix
open scoped Kronecker
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.SystemTensorEmbedding
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation
open FormalRV.PauliRotation (axisMat)

/-! ## §1. The operations on tensor products of matrices -/

theorem catP_left {n₁ n₂ k₁ k₂ : Nat} (M₁ : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ k₁)) ℂ)
    (M₂ : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ k₂)) ℂ)
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) (a : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ)
    (h : A * M₁ = M₁ * a) :
    opCat A (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) * opCat M₁ M₂ =
      opCat M₁ M₂ * opCat a (1 : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ) := by
  rw [opCat_mul, opCat_mul, h, Matrix.one_mul, Matrix.mul_one]

theorem catP_right {n₁ n₂ k₁ k₂ : Nat} (M₁ : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ k₁)) ℂ)
    (M₂ : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ k₂)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) (b : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ)
    (h : B * M₂ = M₂ * b) :
    opCat (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) B * opCat M₁ M₂ =
      opCat M₁ M₂ * opCat (1 : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ) b := by
  rw [opCat_mul, opCat_mul, h, Matrix.one_mul, Matrix.mul_one]

theorem catP_fixed_left {n₁ n₂ k₁ k₂ : Nat} (M₁ : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ k₁)) ℂ)
    (M₂ : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ k₂)) ℂ) (S : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ)
    (h : S * M₁ = M₁) :
    opCat S (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) * opCat M₁ M₂ = opCat M₁ M₂ := by
  rw [opCat_mul, h, Matrix.one_mul]

theorem catP_fixed_right {n₁ n₂ k₁ k₂ : Nat} (M₁ : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ k₁)) ℂ)
    (M₂ : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ k₂)) ℂ) (S : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ)
    (h : S * M₂ = M₂) :
    opCat (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) S * opCat M₁ M₂ = opCat M₁ M₂ := by
  rw [opCat_mul, h, Matrix.one_mul]

/-! ## §2. Segments with unused logical qubits -/

/-- A family's segment: `count` blocks of a certified code, the first `used` logical slots in
use. -/
structure SegP where
  name : String
  code : CodeBlock
  cert : CertifiedCodeBlock.Certificate code
  count : Nat
  used : Nat
  hused : used ≤ code.k * count

/-- Physical bits. -/
def segsNP : List SegP → Nat
  | [] => 0
  | s :: r => s.code.n * s.count + segsNP r

/-- Logical bits: the used ones. -/
def segsKP : List SegP → Nat
  | [] => 0
  | s :: r => s.used + segsKP r

/-- One segment: its block register, with the unused logical bits fixed to `|0⟩`. -/
noncomputable def segMat (s : SegP) :
    Matrix (Fin (2 ^ (s.code.n * s.count))) (Fin (2 ^ s.used)) ℂ :=
  (BlockRegister.certificate s.cert.block s.count).matrix * PK (s.code.k * s.count) s.used

theorem segMat_isometry (s : SegP) : (segMat s).conjTranspose * segMat s = 1 := by
  unfold segMat
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (BlockRegister.certificate s.cert.block s.count).matrix.conjTranspose,
    (BlockRegister.certificate s.cert.block s.count).isometry, Matrix.one_mul,
    PK_isometry _ _ s.hused]

theorem seg_intertwineP (s : SegP)
    (A : Matrix (Fin (2 ^ (s.code.n * s.count))) (Fin (2 ^ (s.code.n * s.count))) ℂ)
    (q : Nat) (kind : FormalRV.PPM.Prog.PKind) (hq : q < s.used)
    (h : A * (BlockRegister.certificate s.cert.block s.count).matrix =
      (BlockRegister.certificate s.cert.block s.count).matrix *
        axisMat (s.code.k * s.count) [⟨q, kind⟩]) :
    A * segMat s = segMat s * axisMat s.used [⟨q, kind⟩] := by
  unfold segMat
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, PK_axis _ _ s.hused _ kind hq, ← Matrix.mul_assoc]

theorem seg_fixedP (s : SegP)
    (S : Matrix (Fin (2 ^ (s.code.n * s.count))) (Fin (2 ^ (s.code.n * s.count))) ℂ)
    (h : S * (BlockRegister.certificate s.cert.block s.count).matrix =
      (BlockRegister.certificate s.cert.block s.count).matrix) :
    S * segMat s = segMat s := by
  unfold segMat
  rw [← Matrix.mul_assoc, h]

/-- **The register of the segments.** -/
noncomputable def regMatP :
    (segs : List SegP) → Matrix (Fin (2 ^ segsNP segs)) (Fin (2 ^ segsKP segs)) ℂ
  | [] => (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
  | s :: r => opCat (segMat s) (regMatP r)

theorem regMatP_isometry :
    ∀ segs : List SegP, (regMatP segs).conjTranspose * regMatP segs = 1
  | [] => by
      show (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ).conjTranspose *
        (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | s :: r => by
      show (opCat (segMat s) (regMatP r)).conjTranspose * opCat (segMat s) (regMatP r) = 1
      rw [opCat_conjTranspose, opCat_mul, segMat_isometry, regMatP_isometry r]
      exact opCat_one

/-- The first segment of this name, with its physical and logical offsets. -/
def segFindP : List SegP → String → Option (Nat × Nat × SegP)
  | [], _ => none
  | s :: r, F =>
      if s.name = F then some (0, 0, s)
      else (segFindP r F).map fun x ↦ (x.1 + s.code.n * s.count, x.2.1 + s.used, x.2.2)

theorem segFindP_bound : ∀ (segs : List SegP) (F : String) (nb kb : Nat) (s : SegP),
    segFindP segs F = some (nb, kb, s) →
      nb + s.code.n * s.count ≤ segsNP segs ∧ kb + s.used ≤ segsKP segs ∧ s.name = F
  | [], F, nb, kb, s, h => by simp [segFindP] at h
  | t :: r, F, nb, kb, s, h => by
      unfold segFindP at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [segsNP, segsKP]
        exact ⟨by omega, by omega, hn⟩
      · obtain ⟨⟨a, b, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        obtain ⟨h1, h2, h3⟩ := segFindP_bound r F a b s' hs
        simp only [segsNP, segsKP]
        exact ⟨by omega, by omega, h3⟩

/-! ## §3. The logical operators and the checks of a segment, on the whole register -/

theorem reg_factorP : ∀ (segs : List SegP) (F : String) (nb kb : Nat) (s : SegP),
    segFindP segs F = some (nb, kb, s) →
    ∀ (b j : Nat) (kind : FormalRV.PPM.Prog.PKind), b < s.count → j < s.code.k →
      s.code.k * b + j < s.used →
      ∃ p, selectedLogical s.code kind j = some p ∧
        signedMatrix (segsNP segs) (ambient (segsNP segs) s.code.n
            (fun x ↦ nb + (s.code.n * b + x)) p) * regMatP segs =
          regMatP segs * axisMat (segsKP segs) [⟨kb + (s.code.k * b + j), kind⟩]
  | [], F, nb, kb, s, h => by simp [segFindP] at h
  | t :: r, F, nb, kb, s, h => by
      intro b j kind hb hj hu
      unfold segFindP at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨p, hp, hint⟩ := BlockRegisterOperators.declared_intertwines t.cert t.count
          ⟨b, hb⟩ ⟨j, hj⟩ kind
        refine ⟨p, hp, ?_⟩
        have hwire : (BlockRegister.wire t.code.k t.count ⟨b, hb⟩ ⟨j, hj⟩).val =
            t.code.k * b + j := rfl
        rw [hwire] at hint
        have hseg := seg_intertwineP t _ _ kind hu hint
        have hc := catP_left (segMat t) (regMatP r) _ _ hseg
        rw [axis_left _ _ _ _ hu, ← signed_left (t.code.n * t.count) (segsNP r) t.code.n
          (fun i ↦ t.code.n * b + i) p (fun x hx ↦ by nlinarith)] at hc
        simp only [Nat.zero_add]
        exact hc
      · obtain ⟨⟨a, c, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        obtain ⟨p, hp, hint⟩ := reg_factorP r F a c s' hs b j kind hb hj hu
        refine ⟨p, hp, ?_⟩
        have hbound := segFindP_bound r F a c s' hs
        have hc := catP_right (segMat t) (regMatP r) _ _ hint
        have hlt : ∀ x, x < s'.code.n → a + (s'.code.n * b + x) < segsNP r := by
          intro x hx
          have : s'.code.n * b + x < s'.code.n * s'.count := by nlinarith
          omega
        rw [axis_right, ← signed_right (t.code.n * t.count) (segsNP r) s'.code.n
          (fun x ↦ a + (s'.code.n * b + x)) p hlt] at hc
        have e1 : (fun x ↦ a + t.code.n * t.count + (s'.code.n * b + x)) =
            (fun x ↦ t.code.n * t.count + (a + (s'.code.n * b + x))) := by
          funext x; omega
        have e2 : c + t.used + (s'.code.k * b + j) = t.used + (c + (s'.code.k * b + j)) := by
          omega
        rw [e1, e2]
        exact hc

theorem reg_checkP : ∀ (segs : List SegP) (F : String) (nb kb : Nat) (s : SegP),
    segFindP segs F = some (nb, kb, s) →
    ∀ (b : Nat) (g : CodeOper), b < s.count → g ∈ s.code.stabs →
      signedMatrix (segsNP segs) (ambient (segsNP segs) s.code.n (fun x ↦ nb + (s.code.n * b + x))
          (denseOper s.code.n g)) * regMatP segs = regMatP segs
  | [], F, nb, kb, s, h => by simp [segFindP] at h
  | t :: r, F, nb, kb, s, h => by
      intro b g hb hg
      unfold segFindP at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hfix := seg_fixedP t _ (block_check t.cert t.count b g hb hg)
        have hc := catP_fixed_left (segMat t) (regMatP r) _ hfix
        rw [← signed_left (t.code.n * t.count) (segsNP r) t.code.n (fun i ↦ t.code.n * b + i)
          (denseOper t.code.n g) (fun x hx ↦ by nlinarith)] at hc
        simp only [Nat.zero_add]
        exact hc
      · obtain ⟨⟨a, c, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        have hint := reg_checkP r F a c s' hs b g hb hg
        have hbound := segFindP_bound r F a c s' hs
        have hc := catP_fixed_right (segMat t) (regMatP r) _ hint
        have hlt : ∀ x, x < s'.code.n → a + (s'.code.n * b + x) < segsNP r := by
          intro x hx
          have : s'.code.n * b + x < s'.code.n * s'.count := by nlinarith
          omega
        rw [← signed_right (t.code.n * t.count) (segsNP r) s'.code.n
          (fun x ↦ a + (s'.code.n * b + x)) (denseOper s'.code.n g) hlt] at hc
        have e1 : (fun x ↦ a + t.code.n * t.count + (s'.code.n * b + x)) =
            (fun x ↦ t.code.n * t.count + (a + (s'.code.n * b + x))) := by
          funext x; omega
        rw [e1]
        exact hc

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.regMatP_isometry
#verify_clean FormalRV.Compile.Passes.LayoutM.reg_factorP
#verify_clean FormalRV.Compile.Passes.LayoutM.reg_checkP
