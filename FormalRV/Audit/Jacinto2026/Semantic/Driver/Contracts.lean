import FormalRV.Audit.Jacinto2026.Semantic.Driver.Words
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Generic

/-!
# The new gadgets' contracts, as named premises

User decision of 2026-10-20 (source first, gap explicit): the source bound of `jacinto2026` is
proved from two contracts of Jacinto's own gadgets, stated here.  The multiplication's is
discharged (`MulContract.jc_mult_contract`, with the program's table `T`); the coset
initialiser's (`JcCosetContracts`) is still a premise.

* **The coset initialiser** (`jcCosetInit`, Gouzien–Sangouard Figs. 6–8): on every pair of words
  whose scratch and own record band are clear and whose register holds a value `x < N`, the
  initialiser leaves, its records forgotten, the uniform coset superposition
  `2^(−cm/2) Σ_{j < 2^cm} |x + j·N⟩` of each (`CosetAction`); the second initialiser does not
  touch the first one's records.
* **The windowed multiplication** (`jcMultiplication`): its call lowers to the window's
  Hadamards followed by a measuring command whose action, its records forgotten, is GE2021's
  runway multiplication at one piece (`MargAction` with `Words.jcMulOut`).

`JcContracts` bundles them at the parsed calls of `jcRecycled`, for every environment carrying the
point's values and every fuel above `f0`.  From the two initialisers `jc_prefix` derives the
branch family before any window of the shared recycled-window argument
(`Semiclassical.qpePhi … 0 0`, the records of both initialisers forgotten).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (ComAvoids c_eval_forgetRest_comm forgetRest_append)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open GEWordContract (Vec word setRegN getRegN testBit_setRegN testBit_getRegN Cells MargAction
  forgetRest_sum' forgetRest_smul' gapWires mem_gapRest)
open GEFullStatePilot (hadS)
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpePhi qpeWord qpeWord_bit qpeRegs qpeRegs_zero
  semiAmp)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open Matrix

/-! ## The coset initialiser's contract -/

/-- The coset superposition of the word `z` on the band `[zB, zB + nL)`: its value `x` becomes
`x + j·N` for every `j < 2^cm`, each with amplitude `2^(−cm/2)`. -/
noncomputable def cosetOut (dim zB nL cm N z : Nat) : Vec dim :=
  hadS cm • ∑ j ∈ Finset.range (2 ^ cm), word dim (setRegN z zB nL (getRegN z zB nL + j * N))

/-- ★ **The coset initialiser's contract**: on every pair of admitted words, their register below
`N`, the command leaves, its records `R` forgotten, the pair of coset superpositions. -/
def CosetAction {dim : Nat} (C : BaseCom dim) (Lc : List (Nat × Bool)) (R : List Nat)
    (zB nL cm N : Nat) : Prop :=
  ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → Cells Lc z → Cells Lc z' →
    getRegN z zB nL < N → getRegN z' zB nL < N →
    forgetRest dim R (c_eval C (word dim z * (word dim z')ᴴ)) =
      cosetOut dim zB nL cm N z * (cosetOut dim zB nL cm N z')ᴴ

/-- The coset initialiser on a finite superposition of admitted words. -/
theorem CosetAction.on_sum {dim : Nat} {C : BaseCom dim} {Lc : List (Nat × Bool)} {R : List Nat}
    {zB nL cm N : Nat} (hC : CosetAction C Lc R zB nL cm N) {ι : Type} (S : Finset ι)
    (β : ι → ℂ) (u : ι → Nat)
    (hu : ∀ i ∈ S, u i < 2 ^ dim ∧ Cells Lc (u i) ∧ getRegN (u i) zB nL < N) :
    forgetRest dim R (c_eval C ((∑ i ∈ S, β i • word dim (u i)) *
      (∑ i ∈ S, β i • word dim (u i))ᴴ)) =
      (∑ i ∈ S, β i • cosetOut dim zB nL cm N (u i)) *
        (∑ i ∈ S, β i • cosetOut dim zB nL cm N (u i))ᴴ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul,
    forgetRest_sum', forgetRest_smul']
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  congr 1
  obtain ⟨hi1, hi2, hi3⟩ := hu i hi
  obtain ⟨hj1, hj2, hj3⟩ := hu j hj
  exact hC (u j) (u i) hj1 hi1 hj2 hi2 hj3 hi3

/-! ## The contracts at the parsed calls -/

/-- The record band `[lo, lo + n)`, as wires. -/
noncomputable abbrev recBand (dim lo n : Nat) : List Nat := restWires dim (gapWires dim lo (lo + n))

/-- The parsed call `jcCosetInit(jL, cm, N, zB, tBase, cBase, cbz)`, at its arguments' values. -/
def ciCall (v : String → Nat) (zB cbz : Nat) : Circ :=
  .call "jcCosetInit" ([v "jL", v "cm", v "N", zB, v "tBase", v "cBase", cbz].map GExpr.lit)
    MapExpr.idM

/-- The parsed call `jcMultiplication(k, w, cbk)`, at its arguments' values. -/
def mulCall (k w cbk : Nat) : Circ :=
  .call "jcMultiplication" ([k, w, cbk].map GExpr.lit) MapExpr.idM

/-- An environment carrying the point's values, but for the window binder `m`. -/
def EnvAt (env : VarEnv) (aenv : ArrEnv) (v : String → Nat) : Prop :=
  ∀ name, name ≠ "dim" → name ≠ "m" → (GExpr.var name).eval env aenv = v name

/-- The record base, after the quantum register. -/
abbrev jcRb (v : String → Nat) : Nat := v "tBase" + v "bits"

/-- The first window's records, after the two initialisers'. -/
abbrev jcC0 (v : String → Nat) : Nat := jcRb v + 2 * v "initRec"

/-- The scratch's width, the carries and the lookup output: `[cBase, tBase + bits)`. -/
abbrev jcNS (v : String → Nat) : Nat := v "jL" - 1 + v "bits"

/-- The exponent's length. -/
abbrev jcNE (v : String → Nat) : Nat := v "nA" + v "ehL"

/-- ★★ **The coset initialisers' contracts**, at their two parsed calls of `jcRecycled`, for every
environment carrying the point's values and every fuel above `f0`. -/
structure JcCosetContracts (dim : Nat) (aenv : ArrEnv) (v : String → Nat) (f0 : Nat) : Prop where
  cosetA : ∀ (f : Nat) (env venv : VarEnv), EnvAt env aenv v → ∃ C : BaseCom dim,
    (elabAt jcGadgets aenv (f + f0) env (ciCall v (v "aBase") (jcRb v))).toBaseCom aenv dim
        venv 0 = some C ∧
      CosetAction C (jcClearCells (v "cBase") (jcNS v) (jcRb v) (v "initRec"))
        (recBand dim (jcRb v) (v "initRec")) (v "aBase") (v "jL") (v "cm") (v "N")
  cosetB : ∀ (f : Nat) (env venv : VarEnv), EnvAt env aenv v → ∃ C : BaseCom dim,
    (elabAt jcGadgets aenv (f + f0) env
        (ciCall v (v "bBase") (jcRb v + v "initRec"))).toBaseCom aenv dim venv 0 = some C ∧
      CosetAction C (jcClearCells (v "cBase") (jcNS v) (jcRb v + v "initRec") (v "initRec"))
        (recBand dim (jcRb v + v "initRec") (v "initRec")) (v "bBase") (v "jL") (v "cm")
        (v "N") ∧
      ∀ w ∈ recBand dim (jcRb v) (v "initRec"), ComAvoids w C

/-- ★★ **The named contracts of Jacinto's new gadgets**: the coset initialisers' and the windowed
multiplication's (discharged by `MulContract.jc_mult_contract`). -/
structure JcContracts (dim : Nat) (aenv : ArrEnv) (v : String → Nat) (T : Nat → Nat)
    (f0 : Nat) : Prop extends JcCosetContracts dim aenv v f0 where
  mult : ∀ (f : Nat) (env venv : VarEnv), EnvAt env aenv v → ∀ k < v "numMults",
    ∃ M : BaseCom dim,
      (elabAt jcGadgets aenv (f + f0) env (mulCall k (qpeW (v "wExp") (jcNE v) k)
          (jcC0 v + k * v "windowRecords"))).toBaseCom aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (qpeW (v "wExp") (jcNE v) k)) M) ∧
      MargAction M (jcMulPre (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords")
          (v "windowRecords"))
        (recBand dim (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (jcMulOut T (v "bits") (v "jL") (v "aBase") (v "bBase") (v "expWire") (v "wExp")
          (v "wMul") (v "numWinMul") (v "tSize") k (v "cBase") (jcNS v)
          (jcC0 v + k * v "windowRecords") (v "windowRecords"))

/-! ## The prefix -/

section Prefix

open GERunway (cosetEnc cosetEnc_one ixSet)

variable {dim aB bB L G cm N xw wE sB nS rb iR R0 nE : Nat}

theorem getRegN_two_pow (b n : Nat) (hn : 0 < n) : getRegN (2 ^ b) b n = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, Nat.testBit_two_pow]
  by_cases hi : i = 0
  · subst hi; simp [hn]
  · have h1 : Nat.testBit 1 i = false := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hi)
    rw [h1]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

/-- ★★ **The prefix**: the flip of `aB`'s low bit and the two coset initialisers leave, both
initialisers' records forgotten, the branch family before any window at one runway piece. -/
theorem jc_prefix (T : Nat → Nat) (wM nW tSize nA : Nat) (hL : L = G + cm) (hG : 0 < G)
    (hcm : 0 < cm) (hN1 : 1 < N) (hNG : N < 2 ^ G)
    (hxa : xw + wE ≤ aB) (hab : aB + L ≤ bB) (hbs : bB + L ≤ sB) (hsr : sB + nS ≤ rb)
    (hrR : rb + 2 * iR ≤ R0) (hfit : R0 + nE ≤ dim) (CA CB : BaseCom dim)
    (hA : CosetAction CA (jcClearCells sB nS rb iR) (recBand dim rb iR) aB L cm N)
    (hB : CosetAction CB (jcClearCells sB nS (rb + iR) iR) (recBand dim (rb + iR) iR) bB L cm N)
    (hav : ∀ w ∈ recBand dim rb iR, ComAvoids w CB) :
    forgetRest dim (recBand dim (rb + iR) iR ++ recBand dim rb iR)
        (c_eval CB (c_eval CA (c_eval (Com.embedU (BaseUCom.X aB))
          (word dim 0 * (word dim 0)ᴴ)))) =
      qpePhi dim 0 aB bB (1 * L) xw wE R0 nE (qpeRegs T 1 G L cm N wE wM nW tSize 0) (1 * cm) nA
          0 0 *
        (qpePhi dim 0 aB bB (1 * L) xw wE R0 nE (qpeRegs T 1 G L cm N wE wM nW tSize 0) (1 * cm)
          nA 0 0)ᴴ := by
  have hdim : aB < dim := by omega
  -- the flip
  have hX : c_eval (Com.embedU (BaseUCom.X aB)) (word dim 0 * (word dim 0)ᴴ) =
      word dim (2 ^ aB) * (word dim (2 ^ aB))ᴴ := by
    have p4 := GEWordContract.gate_pairAction dim (Gate.X aB) (by show aB < dim; omega)
      (fun z ↦ z ^^^ 2 ^ aB) (fun z q _ ↦ GEFullStatePilot.x_gate_bits aB z q)
    have h := p4 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    simpa [FormalRV.QParamSpec.BasisRail.gateCom] using h
  -- the first initialiser
  have hwA : 2 ^ aB < 2 ^ dim := Nat.pow_lt_pow_right (by norm_num) hdim
  have hcA : Cells (jcClearCells sB nS rb iR) (2 ^ aB) := by
    rw [jcClearCells_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [Nat.testBit_two_pow] <;>
      simp only [decide_eq_false_iff_not] <;> omega
  have hvA : getRegN (2 ^ aB) aB L = 1 := getRegN_two_pow aB L (by omega)
  have hA0 := hA (2 ^ aB) (2 ^ aB) hwA hwA hcA hcA (by rw [hvA]; exact hN1)
    (by rw [hvA]; exact hN1)
  rw [hX, forgetRest_append, GEWordContract.forgetRest_comm, ← c_eval_forgetRest_comm _ hav, hA0]
  -- the second, on the first's superposition
  obtain ⟨u, hu⟩ : ∃ u : Nat → Nat, u = fun j ↦ setRegN (2 ^ aB) aB L (1 + j * N) := ⟨_, rfl⟩
  have hcos : cosetOut dim aB L cm N (2 ^ aB) =
      ∑ j ∈ Finset.range (2 ^ cm), hadS cm • word dim (u j) := by
    unfold cosetOut
    rw [Finset.smul_sum, hvA, hu]
  have hu0 : ∀ j, getRegN (u j) bB L = 0 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, hu, testBit_setRegN, Nat.zero_testBit]
    by_cases hi : i < L
    · rw [decide_eq_true hi, Bool.true_and, if_neg (by omega), Nat.testBit_two_pow]
      simp only [decide_eq_false_iff_not]; omega
    · rw [decide_eq_false hi, Bool.false_and]
  have hB0 := hB.on_sum (Finset.range (2 ^ cm)) (fun _ ↦ hadS cm) u (fun j _ ↦ by
    refine ⟨by rw [hu]; exact GEWordContract.setRegN_lt hwA (by omega), ?_, by rw [hu0 j]; omega⟩
    rw [jcClearCells_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [hu, testBit_setRegN, if_neg (by omega),
      Nat.testBit_two_pow] <;> simp only [decide_eq_false_iff_not] <;> omega)
  rw [hcos, hB0]
  -- the coset family is the branch family before any window
  have hvec : ∑ j ∈ Finset.range (2 ^ cm), hadS cm • cosetOut dim bB L cm N (u j) =
      qpePhi dim 0 aB bB (1 * L) xw wE R0 nE (qpeRegs T 1 G L cm N wE wM nW tSize 0) (1 * cm) nA
        0 0 := by
    unfold cosetOut qpePhi
    simp only [ixSet, Nat.one_mul, pow_zero, Finset.sum_product, Finset.sum_range_one,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun j' hj' ↦ ?_))
    have hj1 := Finset.mem_range.mp hj
    have hj2 := Finset.mem_range.mp hj'
    have hpow : 2 ^ (G + cm) = 2 ^ cm * 2 ^ G := by rw [pow_add, mul_comm]
    have hb : ∀ i, i < 2 ^ cm → i * N + N ≤ 2 ^ cm * N := fun i hi ↦ by
      have := Nat.mul_le_mul_right N (show i + 1 ≤ 2 ^ cm by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hNb : 2 ^ cm * N < 2 ^ cm * 2 ^ G := Nat.mul_lt_mul_of_pos_left hNG (Nat.two_pow_pos cm)
    have b1 : 1 + j * N < 2 ^ (G + cm) := by have := hb j hj1; omega
    have b2 : 0 + j' * N < 2 ^ (G + cm) := by have := hb j' hj2; omega
    congr 1
    · simp [semiAmp]
    · congr 1
      rw [qpeRegs_zero T 1 G L cm N wE wM nW tSize hL, cosetEnc_one, cosetEnc_one, hu0 j,
        Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2]
      apply Nat.eq_of_testBit_eq
      intro q
      simp only [hu, testBit_setRegN, qpeWord_bit, Nat.testBit_two_pow, Nat.zero_testBit]
      split_ifs <;> first | rfl | omega | (simp only [decide_eq_false_iff_not]; omega)
  rw [hvec]

end Prefix

#verify_clean CosetAction.on_sum
#verify_clean getRegN_two_pow
#verify_clean jc_prefix

end FormalRV.Audit.Jacinto2026.Driver
