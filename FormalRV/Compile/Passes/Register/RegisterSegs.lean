import FormalRV.Compile.Passes.Register.RegisterCat

/-!
# A register of segments: `count` blocks of one certified code each, one segment after another

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.6.

`regCert segs` is the tensor of the segments' block registers (`BlockRegister.certificate`,
the first segment on the low bits).  A segment found by name (`segFind`) sits at physical bit
`nb` and logical bit `kb`; its block `b`, logical `j` is the operator `reg_factor` intertwines,
and each placed stabilizer of its code fixes the register's isometry (`reg_check`).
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

/-! ## §1. The tensor product of two block certificates -/

/-- Two certificates side by side, the first on the low bits. -/
noncomputable def catCert {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂))) :
    BlockEncoding.Certificate (Fin (2 ^ (n₁ + n₂))) (Fin (2 ^ (k₁ + k₂))) :=
  BlockEncoding.reindex (BlockEncoding.pair c₁ c₂) (paddingIndex n₁ n₂).symm
    (paddingIndex k₁ k₂).symm

theorem catCert_matrix {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂))) :
    (catCert c₁ c₂).matrix = opCat c₁.matrix c₂.matrix := rfl

theorem cat_left {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂)))
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) (a : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ)
    (h : A * c₁.matrix = c₁.matrix * a) :
    opCat A (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) * (catCert c₁ c₂).matrix =
      (catCert c₁ c₂).matrix * opCat a (1 : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ) := by
  rw [catCert_matrix, opCat_mul, opCat_mul, h, Matrix.one_mul, Matrix.mul_one]

theorem cat_right {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂)))
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) (b : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ)
    (h : B * c₂.matrix = c₂.matrix * b) :
    opCat (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) B * (catCert c₁ c₂).matrix =
      (catCert c₁ c₂).matrix * opCat (1 : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ) b := by
  rw [catCert_matrix, opCat_mul, opCat_mul, h, Matrix.one_mul, Matrix.mul_one]

theorem cat_fixed_left {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂)))
    (S : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) (h : S * c₁.matrix = c₁.matrix) :
    opCat S (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) * (catCert c₁ c₂).matrix =
      (catCert c₁ c₂).matrix := by
  rw [catCert_matrix, opCat_mul, h, Matrix.one_mul]

theorem cat_fixed_right {n₁ n₂ k₁ k₂ : Nat}
    (c₁ : BlockEncoding.Certificate (Fin (2 ^ n₁)) (Fin (2 ^ k₁)))
    (c₂ : BlockEncoding.Certificate (Fin (2 ^ n₂)) (Fin (2 ^ k₂)))
    (S : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) (h : S * c₂.matrix = c₂.matrix) :
    opCat (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) S * (catCert c₁ c₂).matrix =
      (catCert c₁ c₂).matrix := by
  rw [catCert_matrix, opCat_mul, h, Matrix.one_mul]

/-! ## §2. Segments -/

/-- A family's segment: `count` blocks of a certified code, named for the family. -/
structure Seg where
  name : String
  code : CodeBlock
  cert : CertifiedCodeBlock.Certificate code
  count : Nat

/-- Physical bits of a list of segments. -/
def segsN : List Seg → Nat
  | [] => 0
  | s :: r => s.code.n * s.count + segsN r

/-- Logical bits of a list of segments. -/
def segsK : List Seg → Nat
  | [] => 0
  | s :: r => s.code.k * s.count + segsK r

/-- **The register of the segments**: the tensor of their block registers. -/
noncomputable def regCert :
    (segs : List Seg) → BlockEncoding.Certificate (Fin (2 ^ segsN segs)) (Fin (2 ^ segsK segs))
  | [] => BlockEncoding.identity (Fin (2 ^ 0))
  | s :: r => catCert (BlockRegister.certificate s.cert.block s.count) (regCert r)

/-- The first segment of this name, with its physical and logical offsets. -/
def segFind : List Seg → String → Option (Nat × Nat × Seg)
  | [], _ => none
  | s :: r, F =>
      if s.name = F then some (0, 0, s)
      else (segFind r F).map fun x ↦
        (x.1 + s.code.n * s.count, x.2.1 + s.code.k * s.count, x.2.2)

theorem segFind_bound : ∀ (segs : List Seg) (F : String) (nb kb : Nat) (s : Seg),
    segFind segs F = some (nb, kb, s) →
      nb + s.code.n * s.count ≤ segsN segs ∧ kb + s.code.k * s.count ≤ segsK segs ∧
        s.name = F
  | [], F, nb, kb, s, h => by simp [segFind] at h
  | t :: r, F, nb, kb, s, h => by
      unfold segFind at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [segsN, segsK]
        exact ⟨by omega, by omega, hn⟩
      · obtain ⟨⟨a, b, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        obtain ⟨h1, h2, h3⟩ := segFind_bound r F a b s' hs
        simp only [segsN, segsK]
        exact ⟨by omega, by omega, h3⟩

/-- The placed stabilizers of one block of a homogeneous register fix its isometry. -/
theorem block_check {code : CodeBlock} (c : CertifiedCodeBlock.Certificate code) (count b : Nat)
    (g : CodeOper) (hb : b < count) (hg : g ∈ code.stabs) :
    signedMatrix (code.n * count) (ambient (code.n * count) code.n (fun x ↦ code.n * b + x)
        (denseOper code.n g)) * (BlockRegister.certificate c.block count).matrix =
      (BlockRegister.certificate c.block count).matrix := by
  have hcheck : signedMatrix code.n (denseOper code.n g) ∈ c.block.checks := by
    show _ ∈ code.stabs.map fun op ↦ signedMatrix code.n (denseOper code.n op)
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hflat : BlockRegister.onPort (signedMatrix code.n (denseOper code.n g)) count
      ⟨b, hb⟩ ∈ (BlockRegister.certificate c.block count).checks := by
    rw [BlockRegisterChecks.flat_checks]
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨⟨b, hb⟩, rfl⟩,
      List.mem_map.mpr ⟨_, hcheck, rfl⟩⟩
  rw [BlockRegisterOperators.onPort_signed] at hflat
  exact (BlockRegister.certificate c.block count).fixed _ hflat

/-! ## §3. The logical operators and the checks of a segment, on the whole register -/

theorem reg_factor : ∀ (segs : List Seg) (F : String) (nb kb : Nat) (s : Seg),
    segFind segs F = some (nb, kb, s) →
    ∀ (b j : Nat) (kind : FormalRV.PPM.Prog.PKind), b < s.count → j < s.code.k →
      ∃ p, selectedLogical s.code kind j = some p ∧
        signedMatrix (segsN segs) (ambient (segsN segs) s.code.n
            (fun x ↦ nb + (s.code.n * b + x)) p) * (regCert segs).matrix =
          (regCert segs).matrix * axisMat (segsK segs) [⟨kb + (s.code.k * b + j), kind⟩]
  | [], F, nb, kb, s, h => by simp [segFind] at h
  | t :: r, F, nb, kb, s, h => by
      intro b j kind hb hj
      unfold segFind at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨p, hp, hint⟩ := BlockRegisterOperators.declared_intertwines t.cert t.count
          ⟨b, hb⟩ ⟨j, hj⟩ kind
        refine ⟨p, hp, ?_⟩
        have hc := cat_left (BlockRegister.certificate t.cert.block t.count) (regCert r) _ _ hint
        have hwire : (BlockRegister.wire t.code.k t.count ⟨b, hb⟩ ⟨j, hj⟩).val =
            t.code.k * b + j := rfl
        have hlt : t.code.k * b + j < t.code.k * t.count := by nlinarith
        rw [hwire, axis_left _ _ _ _ hlt, ← signed_left (t.code.n * t.count) (segsN r) t.code.n
          (fun i ↦ t.code.n * b + i) p (fun x hx ↦ by nlinarith)] at hc
        simp only [Nat.zero_add]
        exact hc
      · obtain ⟨⟨a, c, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        obtain ⟨p, hp, hint⟩ := reg_factor r F a c s' hs b j kind hb hj
        refine ⟨p, hp, ?_⟩
        have hbound := segFind_bound r F a c s' hs
        have hc := cat_right (BlockRegister.certificate t.cert.block t.count) (regCert r) _ _ hint
        have hlt : ∀ x, x < s'.code.n → a + (s'.code.n * b + x) < segsN r := by
          intro x hx
          have : s'.code.n * b + x < s'.code.n * s'.count := by nlinarith
          omega
        rw [axis_right, ← signed_right (t.code.n * t.count) (segsN r) s'.code.n
          (fun x ↦ a + (s'.code.n * b + x)) p hlt] at hc
        have e1 : (fun x ↦ a + t.code.n * t.count + (s'.code.n * b + x)) =
            (fun x ↦ t.code.n * t.count + (a + (s'.code.n * b + x))) := by
          funext x; omega
        have e2 : c + t.code.k * t.count + (s'.code.k * b + j) =
            t.code.k * t.count + (c + (s'.code.k * b + j)) := by omega
        rw [e1, e2]
        exact hc

theorem reg_check : ∀ (segs : List Seg) (F : String) (nb kb : Nat) (s : Seg),
    segFind segs F = some (nb, kb, s) →
    ∀ (b : Nat) (g : CodeOper), b < s.count → g ∈ s.code.stabs →
      signedMatrix (segsN segs) (ambient (segsN segs) s.code.n (fun x ↦ nb + (s.code.n * b + x))
          (denseOper s.code.n g)) * (regCert segs).matrix = (regCert segs).matrix
  | [], F, nb, kb, s, h => by simp [segFind] at h
  | t :: r, F, nb, kb, s, h => by
      intro b g hb hg
      unfold segFind at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hfix := block_check t.cert t.count b g hb hg
        have hc := cat_fixed_left (BlockRegister.certificate t.cert.block t.count) (regCert r) _
          hfix
        rw [← signed_left (t.code.n * t.count) (segsN r) t.code.n (fun i ↦ t.code.n * b + i)
          (denseOper t.code.n g) (fun x hx ↦ by nlinarith)] at hc
        simp only [Nat.zero_add]
        exact hc
      · obtain ⟨⟨a, c, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, rfl⟩ := hh
        have hint := reg_check r F a c s' hs b g hb hg
        have hbound := segFind_bound r F a c s' hs
        have hc := cat_fixed_right (BlockRegister.certificate t.cert.block t.count) (regCert r) _
          hint
        have hlt : ∀ x, x < s'.code.n → a + (s'.code.n * b + x) < segsN r := by
          intro x hx
          have : s'.code.n * b + x < s'.code.n * s'.count := by nlinarith
          omega
        rw [← signed_right (t.code.n * t.count) (segsN r) s'.code.n
          (fun x ↦ a + (s'.code.n * b + x)) (denseOper s'.code.n g) hlt] at hc
        have e1 : (fun x ↦ a + t.code.n * t.count + (s'.code.n * b + x)) =
            (fun x ↦ t.code.n * t.count + (a + (s'.code.n * b + x))) := by
          funext x; omega
        rw [e1]
        exact hc

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.reg_factor
#verify_clean FormalRV.Compile.Passes.LayoutM.reg_check
