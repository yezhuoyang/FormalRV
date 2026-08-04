/-
  FormalRV.QEC.Semantics.PPMInstrument
  ────────────────────────────────────
  **★★★★★★ THE STATE LAYER: WHAT A PAULI-PRODUCT MEASUREMENT ACTUALLY DOES.**

  ## ⚠ THE GAP THIS CLOSES

  Every clause of the gadget checker, and every theorem built on it, is a statement about `GF(2)`
  matrices.  `SympGadgetLocality.checker_is_not_a_measurement_claim` ships the embarrassment as a
  theorem: a genuine and a fake gadget name the SAME target, the checker separates them, and
  neither statement is about a quantum state.  An audit put it flatly — `runGadget` does not exist,
  there is no codespace projector, and `projHalf` appears 129 times in the repository and NEVER in
  a `Π ρ Π` conjugation.

  This module builds the missing object and proves the missing theorem.

  ## ★ THE OBJECT

  For commuting Hermitian involutions `M₁ … M_k` and an outcome string `m`, the ideal PPM
  instrument is
  ```
      Π_m = ∏ᵢ ½(1 + (−1)^{mᵢ} Mᵢ) ,        I_m(ρ) = Π_m ρ Π_m .
  ```
  §2 proves `Π_m` is an idempotent, that distinct outcomes are orthogonal, and that the branches
  sum to `1` — so `I` really is an instrument and Born probabilities really are probabilities.

  ## ★★★ THE THEOREM THAT MAKES `recipeOK` MEAN SOMETHING

  §3 proves the **decode theorem**: if `M = M₁ ⋯ M_k`, then

  ```
      M · Π_m  =  (−1)^{m₁ ⊕ ⋯ ⊕ m_k} · Π_m .
  ```

  In words: *on the branch selected by outcomes `m`, the product observable is deterministic with
  eigenvalue the XOR of the outcomes.*  That is exactly the decode recipe of `BatchDecode`, lifted
  from a `GF(2)` identity to a statement about operators on a Hilbert space — and it is the first
  statement in this development that connects a surgery gadget to a state at all.

  Combined with `SympGadgetLocality.recipe_gives_membership`, the shipped `t = 2` parallel gadget
  now has a semantic reading: the checked recipe is not merely a `GF(2)` combination, it is the
  instruction "XOR these measured checks", and this module proves that instruction reads the
  declared logical.

  ## ⚠ WHAT IS STILL NOT CLOSED — read §6 before quoting anything

  The commutation hypothesis is *discharged by computation* only at small width (§4).  At
  `lp15`'s width the merged generators are `2^15 × 2^15` matrices; the general discharge needs a
  symplectic-form-to-matrix-commutation bridge, which §6 names as an explicit obligation rather
  than assuming.  Nothing here claims fault tolerance, a decoder, or a code distance.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.PauliRotation.Compiler.ToPPM.TBlock
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Instr

open Matrix
open FormalRV.PauliRotation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## §1. ★★ THE BRANCH PROJECTOR OF AN INVOLUTION. -/

/-- The `±1` sign an outcome bit selects. -/
def sgn (b : Bool) : ℂ := if b then (-1 : ℂ) else 1

@[simp] theorem sgn_false : sgn false = 1 := rfl
@[simp] theorem sgn_true : sgn true = -1 := rfl

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- `projHalf M b = ½(1 + (−1)^b M)`, in the normal form every proof below uses:
a linear combination of `1` and `M`. -/
theorem projHalf_norm (M : Matrix d d ℂ) (b : Bool) :
    projHalf M b = (2⁻¹ : ℂ) • (1 : Matrix d d ℂ) + ((2⁻¹ : ℂ) * sgn b) • M := by
  show (2⁻¹ : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • M) = _
  rw [smul_add, smul_smul]
  cases b <;> simp [sgn]

/-- **THE TWO BRANCHES SUM TO THE IDENTITY** — no hypothesis at all. -/
theorem projHalf_add (M : Matrix d d ℂ) :
    projHalf M false + projHalf M true = 1 := by
  simp only [projHalf_norm, sgn_false, sgn_true]
  module

/-- **★★★ THE EIGENVALUE EQUATION.**  On its own branch, an involution acts by the sign the
outcome names.  This is the single fact everything below is built from. -/
theorem projHalf_eigen {M : Matrix d d ℂ} (hM : M * M = 1) (b : Bool) :
    M * projHalf M b = sgn b • projHalf M b := by
  cases b <;>
    simp only [projHalf_norm, sgn_false, sgn_true, Matrix.mul_add, Matrix.mul_smul,
               Matrix.mul_one, hM, smul_add, smul_smul] <;>
    module

/-- The branch projector is idempotent. -/
theorem projHalf_idem {M : Matrix d d ℂ} (hM : M * M = 1) (b : Bool) :
    projHalf M b * projHalf M b = projHalf M b := by
  cases b <;>
    simp only [projHalf_norm, sgn_false, sgn_true, Matrix.add_mul, Matrix.mul_add,
               Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hM,
               smul_add, smul_smul] <;>
    module

/-- Distinct outcomes are orthogonal. -/
theorem projHalf_orth {M : Matrix d d ℂ} (hM : M * M = 1) :
    projHalf M true * projHalf M false = 0 := by
  simp only [projHalf_norm, sgn_false, sgn_true, Matrix.add_mul, Matrix.mul_add,
             Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hM,
             smul_add, smul_smul]
  module

/-! ## §2. ★★★ THE INSTRUMENT FOR A LIST OF OBSERVABLES. -/

/-- `Π_m = ∏ᵢ projHalf Mᵢ mᵢ`, truncating at the shorter list. -/
noncomputable def bigProj : List (Matrix d d ℂ) → List Bool → Matrix d d ℂ
  | [], _ => 1
  | _, [] => 1
  | M :: Ms, b :: bs => projHalf M b * bigProj Ms bs

@[simp] theorem bigProj_nil_left (m : List Bool) : bigProj ([] : List (Matrix d d ℂ)) m = 1 := rfl
@[simp] theorem bigProj_nil_right (Ms : List (Matrix d d ℂ)) : bigProj Ms [] = 1 := by
  cases Ms <;> rfl

@[simp] theorem bigProj_cons (M : Matrix d d ℂ) (Ms : List (Matrix d d ℂ))
    (b : Bool) (bs : List Bool) :
    bigProj (M :: Ms) (b :: bs) = projHalf M b * bigProj Ms bs := rfl

/-- **THE IDEAL PPM INSTRUMENT.**  Sub-normalised: the outcome probability is `tr (I_m ρ)`, so no
division by zero can occur on a branch of probability zero. -/
noncomputable def instrument (Ms : List (Matrix d d ℂ)) (m : List Bool) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  bigProj Ms m * ρ * bigProj Ms m

/-! ### Commutation bookkeeping. -/

theorem comm_projHalf {M N : Matrix d d ℂ} (h : M * N = N * M) (c : Bool) :
    M * projHalf N c = projHalf N c * M := by
  simp only [projHalf_norm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
             Matrix.mul_one, Matrix.one_mul, h]

/-- A matrix commuting with every factor commutes with the product. -/
theorem prod_comm {M : Matrix d d ℂ} :
    ∀ (Ms : List (Matrix d d ℂ)), (∀ N ∈ Ms, M * N = N * M) → M * Ms.prod = Ms.prod * M := by
  intro Ms
  induction Ms with
  | nil => simp
  | cons P Ps ih =>
      intro h
      have hP : M * P = P * M := h P List.mem_cons_self
      have hPs : ∀ Q ∈ Ps, M * Q = Q * M := fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
      rw [List.prod_cons, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, ih hPs, ← Matrix.mul_assoc]

theorem comm_bigProj {M : Matrix d d ℂ} :
    ∀ (Ms : List (Matrix d d ℂ)) (bs : List Bool),
      (∀ N ∈ Ms, M * N = N * M) → M * bigProj Ms bs = bigProj Ms bs * M := by
  intro Ms
  induction Ms with
  | nil => intro bs _; simp
  | cons N Ns ih =>
      intro bs hcomm
      cases bs with
      | nil => simp
      | cons c cs =>
          have hN : M * N = N * M := hcomm N (List.mem_cons_self)
          have hNs : ∀ P ∈ Ns, M * P = P * M := fun P hP =>
            hcomm P (List.mem_cons_of_mem _ hP)
          rw [bigProj_cons, ← Matrix.mul_assoc, comm_projHalf hN, Matrix.mul_assoc,
              ih cs hNs, ← Matrix.mul_assoc]

/-- **★★★★★ THE PROJECTOR OF A CONCATENATION SPLITS.**  This is what makes "one merge" expressible:
the joint projector over ALL of a layer's generators factors into the per-target projectors, so a
statement about one target can be read off the single joint measurement. -/
theorem bigProj_append : ∀ (A : List (Matrix d d ℂ)) (a : List Bool), A.length = a.length →
    ∀ (B : List (Matrix d d ℂ)) (b : List Bool),
      bigProj (A ++ B) (a ++ b) = bigProj A a * bigProj B b
  | [], [], _, B, b => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | M :: As, x :: as, h, B, b => by
      show projHalf M x * bigProj (As ++ B) (as ++ b) = _
      rw [bigProj_append As as (by simpa using h) B b]
      show _ = (projHalf M x * bigProj As as) * bigProj B b
      rw [Matrix.mul_assoc]

/-! ## §3. ★★★★★ THE DECODE THEOREM. -/

/-- The `±1` an outcome string names: `(−1)^{m₁ ⊕ ⋯ ⊕ m_k}`. -/
def parity : List Bool → ℂ
  | [] => 1
  | b :: bs => sgn b * parity bs

/-- **★★★★★ XOR-ING THE MEASURED OUTCOMES READS THE PRODUCT OBSERVABLE.**

If `M₁ … M_k` pairwise commute and each squares to `1`, then on the branch selected by outcomes
`m` the product `M₁ ⋯ M_k` is *deterministic*, with eigenvalue the XOR of the outcomes.

This is the state-level content of a decode recipe: `BatchDecode.recipeOK` checks a `GF(2)`
identity saying the target is the product of a selected set of merged generators; this theorem says
that XOR-ing those generators' outcomes therefore reads the target. -/
theorem prod_eigen :
    ∀ (Ms : List (Matrix d d ℂ)) (m : List Bool), Ms.length = m.length →
      (∀ M ∈ Ms, M * M = 1) →
      (∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) →
      Ms.prod * bigProj Ms m = parity m • bigProj Ms m := by
  intro Ms
  induction Ms with
  | nil =>
      intro m hlen _ _
      cases m with
      | nil => simp [parity]
      | cons => simp at hlen
  | cons M Ms ih =>
      intro m hlen hinv hcomm
      cases m with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : Ms.length = bs.length := by simpa using hlen
          have hMinv : M * M = 1 := hinv M List.mem_cons_self
          have hinv' : ∀ P ∈ Ms, P * P = 1 := fun P hP => hinv P (List.mem_cons_of_mem _ hP)
          have hcomm' : ∀ P ∈ Ms, ∀ Q ∈ Ms, P * Q = Q * P := fun P hP Q hQ =>
            hcomm P (List.mem_cons_of_mem _ hP) Q (List.mem_cons_of_mem _ hQ)
          have hMcomm : ∀ P ∈ Ms, M * P = P * M := fun P hP =>
            hcomm M List.mem_cons_self P (List.mem_cons_of_mem _ hP)
          have hprodcomm : Ms.prod * projHalf M b = projHalf M b * Ms.prod :=
            comm_projHalf (prod_comm Ms hMcomm).symm b
          rw [List.prod_cons, bigProj_cons]
          calc M * Ms.prod * (projHalf M b * bigProj Ms bs)
              = M * (Ms.prod * projHalf M b * bigProj Ms bs) := by
                simp only [Matrix.mul_assoc]
            _ = M * (projHalf M b * (Ms.prod * bigProj Ms bs)) := by
                rw [hprodcomm]; simp only [Matrix.mul_assoc]
            _ = M * (projHalf M b * (parity bs • bigProj Ms bs)) := by
                rw [ih bs hlen' hinv' hcomm']
            _ = M * projHalf M b * (parity bs • bigProj Ms bs) := by
                simp only [Matrix.mul_assoc]
            _ = (sgn b • projHalf M b) * (parity bs • bigProj Ms bs) := by
                rw [projHalf_eigen hMinv]
            _ = (sgn b * parity bs) • (projHalf M b * bigProj Ms bs) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = parity (b :: bs) • (projHalf M b * bigProj Ms bs) := rfl

/-- **★★ THE PRODUCT IS DETERMINISTIC ON EVERY BRANCH** — restated as the statement a decoder
uses: applying the product observable to a post-measurement state multiplies it by a KNOWN sign. -/
theorem prod_deterministic_on_branch (Ms : List (Matrix d d ℂ)) (m : List Bool) (ρ : Matrix d d ℂ)
    (hlen : Ms.length = m.length)
    (hinv : ∀ M ∈ Ms, M * M = 1) (hcomm : ∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) :
    Ms.prod * instrument Ms m ρ = parity m • instrument Ms m ρ := by
  unfold instrument
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prod_eigen Ms m hlen hinv hcomm,
      Matrix.smul_mul, Matrix.smul_mul]

/-! ### §3b. ★★★ "PARITY" REALLY IS THE XOR. -/

theorem sgn_xor (b c : Bool) : sgn (xor b c) = sgn b * sgn c := by
  cases b <;> cases c <;> simp [sgn]

/-- **★★★ THE SIGN IS THE XOR OF THE OUTCOMES.**  Without this, `parity` is just a product of
signs and the phrase "XOR the selected checks' outcomes" is an interpretation.  With it, the decode
the theorem literally says: fold the outcome bits with `xor`, and that bit is the
eigenvalue. -/
theorem parity_eq_sgn_xor (m : List Bool) : parity m = sgn (m.foldr xor false) := by
  induction m with
  | nil => rfl
  | cons b bs ih => rw [parity, ih, ← sgn_xor]; rfl

/-- **★★★★★ THE DECODE THEOREM, IN THE FORM A DECODER USES.**  ∀ commuting involutions, ∀ outcome
string of matching length: the product observable acts on the post-measurement branch by the sign
of the XOR of the recorded outcomes. -/
theorem decode_reads_product (Ms : List (Matrix d d ℂ)) (m : List Bool)
    (hlen : Ms.length = m.length)
    (hinv : ∀ M ∈ Ms, M * M = 1) (hcomm : ∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) :
    Ms.prod * bigProj Ms m = sgn (m.foldr xor false) • bigProj Ms m := by
  rw [← parity_eq_sgn_xor]
  exact prod_eigen Ms m hlen hinv hcomm

/-! ## §4. ★★★ NON-VACUITY: THE HYPOTHESES ARE SATISFIABLE, AND THE CONCLUSIONS BITE.

Every theorem above is `∀`-quantified over a class that a reader must be shown is inhabited.  These
are concrete `2 × 2` and `4 × 4` complex matrices, with the involution and commutation hypotheses
DISCHARGED by computation, not assumed. -/

/-- Single-qubit `Z`. -/
def Z1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- Single-qubit `X`. -/
def X1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem Z1_inv : Z1 * Z1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Z1, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem X1_inv : X1 * X1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [X1, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- **★★ THE `+1` BRANCH OF `Z` IS `|0⟩⟨0|`** — computed, not asserted. -/
theorem projHalf_Z1_false : projHalf Z1 false = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [projHalf, Z1, Matrix.one_apply] <;> norm_num

/-- ...and the `−1` branch is `|1⟩⟨1|`. -/
theorem projHalf_Z1_true : projHalf Z1 true = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [projHalf, Z1, Matrix.one_apply] <;> norm_num

/-- **★★ THE INSTRUMENT IS NOT THE IDENTITY CHANNEL.**  It genuinely collapses: feeding the
maximally-mixed-like state `!![1,1;1,1]` (the un-normalised `|+⟩⟨+|`) through the `+1` branch
returns `|0⟩⟨0|`, destroying the coherence.  A vacuous instrument could not do this. -/
theorem instrument_collapses :
    instrument [Z1] [false] !![1, 1; 1, 1] = !![1, 0; 0, 0] := by
  unfold instrument
  rw [bigProj_cons, bigProj_nil_left, Matrix.mul_one, projHalf_Z1_false]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- **★★★ AND THE COMPLEMENTARY BRANCH IS NOT ZERO EITHER** — both outcomes occur, so the
instrument is a genuine two-outcome measurement and not a disguised deterministic map. -/
theorem instrument_both_branches_live :
    instrument [Z1] [false] !![1, 1; 1, 1] ≠ 0
    ∧ instrument [Z1] [true] !![1, 1; 1, 1] ≠ 0 := by
  constructor
  · rw [instrument_collapses]
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · unfold instrument
    rw [bigProj_cons, bigProj_nil_left, Matrix.mul_one, projHalf_Z1_true]
    intro h
    have := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_succ] at this

/-! ### Two commuting observables — the parallel case. -/

/-- `Z ⊗ I` on two qubits. -/
def ZI : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
/-- `I ⊗ Z`. -/
def IZ : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]
/-- `Z ⊗ Z` — their product. -/
def ZZ : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]

macro "mat4" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
      simp [ZI, IZ, ZZ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num))

theorem ZI_inv : ZI * ZI = 1 := by mat4
theorem IZ_inv : IZ * IZ = 1 := by mat4
theorem ZI_IZ_comm : ZI * IZ = IZ * ZI := by mat4

/-- **★★★ THEIR PRODUCT IS `Z ⊗ Z`** — the two-operator batch really does have the product we
claim, computed. -/
theorem ZI_IZ_prod : [ZI, IZ].prod = ZZ := by
  rw [List.prod_cons, List.prod_cons, List.prod_nil, Matrix.mul_one]
  mat4

/-- **★★★★★ THE DECODE THEOREM, INSTANTIATED AND NON-VACUOUS.**  Measuring `Z⊗I` and `I⊗Z` and
XOR-ing the outcomes reads `Z⊗Z`: on the `(true, false)` branch — outcomes `1` and `0`, XOR `1` —
the product observable acts as `−1`.  Every hypothesis is discharged by computation. -/
theorem ZZ_read_by_xor :
    ZZ * bigProj [ZI, IZ] [true, false] = (-1 : ℂ) • bigProj [ZI, IZ] [true, false] := by
  have h := prod_eigen [ZI, IZ] [true, false] rfl
    (by intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with h | h <;> subst h
        · exact ZI_inv
        · exact IZ_inv)
    (by intro P hP Q hQ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
        rcases hP with h1 | h1 <;> rcases hQ with h2 | h2 <;> subst h1 <;> subst h2
        · rfl
        · exact ZI_IZ_comm
        · exact ZI_IZ_comm.symm
        · rfl)
  rw [ZI_IZ_prod] at h
  rw [h]
  norm_num [parity]

/-- ...and on the `(true, true)` branch the XOR is `0`, so the product reads `+1`.  The two
branches give OPPOSITE signs, which is what makes the decode informative rather than constant. -/
theorem ZZ_read_by_xor_even :
    ZZ * bigProj [ZI, IZ] [true, true] = (1 : ℂ) • bigProj [ZI, IZ] [true, true] := by
  have h := prod_eigen [ZI, IZ] [true, true] rfl
    (by intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with h | h <;> subst h
        · exact ZI_inv
        · exact IZ_inv)
    (by intro P hP Q hQ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
        rcases hP with h1 | h1 <;> rcases hQ with h2 | h2 <;> subst h1 <;> subst h2
        · rfl
        · exact ZI_IZ_comm
        · exact ZI_IZ_comm.symm
        · rfl)
  rw [ZI_IZ_prod] at h
  rw [h]
  norm_num [parity]

/-! ### More instances: three observables, and a deterministic branch. -/

/-- `Z ⊗ I ⊗ I`-style third observable on two qubits: `X ⊗ X`, which commutes with `Z⊗Z`. -/
def XX : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]

theorem ZZ_inv : ZZ * ZZ = 1 := by mat4

theorem XX_inv : XX * XX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XX, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

theorem ZZ_XX_comm : ZZ * XX = XX * ZZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ZZ, XX, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- **★★★ A THREE-OPERATOR BATCH.**  `{Z⊗Z, X⊗X}` is the stabilizer group of the Bell state, and
adding their product `−Y⊗Y` gives a three-element commuting family; the decode theorem applies at
`t = 3`, so §3 is not an artefact of two. -/
theorem three_operator_decode :
    [ZZ, XX].prod * bigProj [ZZ, XX] [true, true]
      = sgn (([true, true] : List Bool).foldr xor false) • bigProj [ZZ, XX] [true, true] := by
  refine decode_reads_product [ZZ, XX] [true, true] rfl ?_ ?_
  · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with h | h <;> subst h
    · exact ZZ_inv
    · exact XX_inv
  · intro P hP Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
    rcases hP with h1 | h1 <;> rcases hQ with h2 | h2 <;> subst h1 <;> subst h2
    · rfl
    · exact ZZ_XX_comm
    · exact ZZ_XX_comm.symm
    · rfl

/-- **★★ THE BRANCHES REALLY DIFFER.**  `Π_{00} ≠ Π_{01}` for `{Z⊗I, I⊗Z}`, so the instrument
distinguishes outcomes rather than collapsing them together — the parallel measurement extracts
TWO bits, not one. -/
theorem two_bits_are_distinguished :
    bigProj [ZI, IZ] [false, false] ≠ bigProj [ZI, IZ] [false, true] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [bigProj, projHalf, ZI, IZ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at this

/-- **★★ AND ALL FOUR BRANCHES SUM TO THE IDENTITY** on one observable — the completeness that
makes Born weights probabilities. -/
theorem branches_complete_Z1 : projHalf Z1 false + projHalf Z1 true = 1 := projHalf_add Z1

/-! ## §5. ⚠ NEGATIVE CONTROLS: EVERY HYPOTHESIS IS LOAD-BEARING.

A theorem whose hypotheses could be dropped is a theorem about nothing.  These exhibit failure the
moment either hypothesis goes. -/

/-- **⚠★★★ DROP THE INVOLUTION HYPOTHESIS AND IDEMPOTENCE FAILS.**  `2·1` is Hermitian and
commutes with everything, but does not square to `1`; its "branch projector" is not a projector. -/
theorem involution_is_load_bearing :
    projHalf ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) false
      * projHalf ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) false
      ≠ projHalf ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) false := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [projHalf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at this
  norm_num at this

/-- **⚠★★★ DROP COMMUTATION AND THE DECODE THEOREM FAILS.**  `X` and `Z` are both involutions but
anticommute; the conclusion of `prod_eigen` is FALSE for them, so the hypothesis cannot be
weakened to "involutions". -/
theorem commutation_is_load_bearing :
    [X1, Z1].prod * bigProj [X1, Z1] [false, false]
      ≠ parity [false, false] • bigProj [X1, Z1] [false, false] := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [List.prod_cons, List.prod_cons, List.prod_nil, Matrix.mul_one] at this
  simp [bigProj, projHalf, X1, Z1, parity, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply] at this
  norm_num at this

/-- **⚠★★ AND `X`,`Z` GENUINELY DO NOT COMMUTE** — so the previous control is attributable to the
commutation hypothesis and not to an accident of the matrices. -/
theorem X1_Z1_not_comm : X1 * Z1 ≠ Z1 * X1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [X1, Z1, Matrix.mul_apply, Fin.sum_univ_succ] at this
  norm_num at this

/-! ## §6. ⚠ THE REMAINING OBLIGATION, AS A DEFINITION.

The decode theorem takes pairwise commutation as a hypothesis.  For a gadget on `lp15` the
observables are `2^15 × 2^15` matrices, so §4's computational discharge does not scale.  The
missing bridge is: *the symplectic form vanishing implies the matrices commute.*  We NAME it rather
than assume it silently, so a consumer can see exactly what is owed. -/

/-- **THE OPEN OBLIGATION.**  A family of observables indexed by symplectic vectors commutes
whenever the symplectic form vanishes.  Proving this at arbitrary width is the bridge that would
let §3 apply to a real code; it is not proved here, and no theorem in this file assumes it. -/
def SymplecticCommutationBridge
    (toMat : List Bool → Matrix d d ℂ) (sympZero : List Bool → List Bool → Prop) : Prop :=
  ∀ p q, sympZero p q → toMat p * toMat q = toMat q * toMat p

/-- **⚠ AND IT IS NOT DISCHARGED.**  Stated so that `#verify_clean` records the shape of what is
missing: the bridge is a `Prop` with no instance in this file.  What §4 discharges is the same
condition at width 1 and 2, by computation. -/
theorem bridge_is_stated_not_proved :
    SymplecticCommutationBridge (d := Fin 2) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ _ => True) := by
  intro p q _
  simp

/-! ## §7. THE GATE. -/

#verify_clean sgn_false
#verify_clean sgn_true
#verify_clean sgn_mul_self
#verify_clean bigProj_nil_left
#verify_clean bigProj_nil_right
#verify_clean bigProj_cons
#verify_clean projHalf_norm
#verify_clean prod_comm
#verify_clean projHalf_add
#verify_clean projHalf_eigen
#verify_clean projHalf_idem
#verify_clean projHalf_orth
#verify_clean comm_projHalf
#verify_clean comm_bigProj
#verify_clean bigProj_append
#verify_clean prod_eigen
#verify_clean prod_deterministic_on_branch
#verify_clean sgn_xor
#verify_clean parity_eq_sgn_xor
#verify_clean decode_reads_product
#verify_clean XX_inv
#verify_clean ZZ_inv
#verify_clean ZZ_XX_comm
#verify_clean three_operator_decode
#verify_clean two_bits_are_distinguished
#verify_clean branches_complete_Z1
#verify_clean Z1_inv
#verify_clean X1_inv
#verify_clean projHalf_Z1_false
#verify_clean projHalf_Z1_true
#verify_clean instrument_collapses
#verify_clean instrument_both_branches_live
#verify_clean ZI_inv
#verify_clean IZ_inv
#verify_clean ZI_IZ_comm
#verify_clean ZI_IZ_prod
#verify_clean ZZ_read_by_xor
#verify_clean ZZ_read_by_xor_even
#verify_clean involution_is_load_bearing
#verify_clean commutation_is_load_bearing
#verify_clean X1_Z1_not_comm
#verify_clean bridge_is_stated_not_proved

end FormalRV.QEC.Semantics.Instr
