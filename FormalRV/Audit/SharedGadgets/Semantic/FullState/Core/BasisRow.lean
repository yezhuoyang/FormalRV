import FormalRV.Arithmetic.Corpus.CorpusArithCuccaroRail
import FormalRV.Audit.Semantic.Shared.FullState.Arithmetic.Swap
import FormalRV.Audit.Semantic.Shared.FullState.Core.ParityRelease
import FormalRV.Audit.Semantic.Shared.FullState.Lookup.QromWords
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.Examples.Grover.Readout
import FormalRV.Examples.Lookup.Rows
import FormalRV.QParamSpec.Basis.Coset.CosetBornProbability
import FormalRV.QParamSpec.Basis.Coset.CosetSupport
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis
import FormalRV.QParamSpec.Basis.Phase.PhaseTablePacking
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.UniformSupport
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.QParamSpec.Basis.RecordStateValidity
import FormalRV.QParamSpec.Basis.StridedBand
import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.QParamSpec.GenvCongr
import FormalRV.QParamSpec.Hoare.ActionOfCellStep
import FormalRV.QParamSpec.Hoare.Measure.MeasuredRange
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.Shor.EkeraHastad.ArithmeticBudget
import FormalRV.Shor.EkeraHastad.ModularFourier
import FormalRV.Shor.EkeraHastad.NonzeroSuccess
import FormalRV.Shor.EkeraHastad.RecoverEvent
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

/-!
# Basis rows of measuring gadgets, one per machine word

A measuring gadget whose records copy its data has no superposition row, so this module states its
row per machine word: `∀ z < 2^dim . |pre(z)⟩_q[0, dim) ↦ |post(z)⟩_q[0, dim)`, with `basisKet` the
parsed basis column and `allCells` every cell of a word. `block_of_basisAction` and
`basisAction_of_block` convert between the parsed row and the word action, and
`marginal_of_wordAction` and `cells_of_wordAction` carry record marginals and cleared cells through
such a row with the dual-positivity argument of `record_marginal_of_full_basis_rows`.
-/

set_option autoImplicit false

/-! ## Basis rows: one row per machine word

A measuring gadget whose records copy its data has no superposition row: once the records are
forgotten the retained state is a mixture, and no ket states a mixture. Per machine word the
gadget is deterministic, so its row names the whole word before and after:
`∀ z < 2^dim . |pre(z)⟩_q[0, dim) ↦ |post(z)⟩_q[0, dim)`. A basis ket is read as support (the
state lies on that word). With the command's well-formedness the output is the post word.

A caller carries record marginals and cleared cells through such a row with the dual-positivity
argument of `record_marginal_of_full_basis_rows`: only the row's words and `ComOK` are used. -/

namespace FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.Shared.WordContract
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open Matrix

/-- the parsed basis column `|E⟩_q[0, dim)` -/
def basisKet (E : SExpr) : Ket := .w (.ketE E (.range .q (.lit 0) (.var "dim")))

/-- every cell of a machine word -/
def allCells (dim e : Nat) : List (Nat × Bool) :=
  (List.range dim).map (fun i ↦ (i, e.testBit i))

theorem allCells_lt (dim e : Nat) : ∀ p ∈ allCells dim e, p.1 < dim := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact List.mem_range.mp hi

theorem cells_allCells {dim e x : Nat} (hx : x < 2 ^ dim) (he : e < 2 ^ dim) :
    Cells (allCells dim e) x ↔ x = e := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < dim
    · exact h (q, e.testBit q) (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
    · have hp : 2 ^ dim ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · rintro rfl p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rfl

theorem basisKet_cells (de : DefEnv) (fuel dim : Nat) (c : Ctx) (E : SExpr) (e : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hE : SExpr.evalF de fuel c E = (e : ℂ)) :
    writerCells de fuel c (.ketE E (.range .q (.lit 0) (.var "dim"))) = allCells dim e := by
  rw [cellsEq_ketE_stride de fuel c E _ 0 1 dim e
    (by rw [wires_range_q de fuel c _ _ 0 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd),
      Nat.sub_zero]) (valN_toN hE)]
  simp [allCells]

/-- a basis column is a machine word -/
theorem f_to_vec_labelOf (dim : Nat) (j : Fin (2 ^ dim)) :
    f_to_vec dim (labelOf dim j) = word dim (bitWord (labelOf dim j) dim) := by
  unfold word
  apply f_to_vec_congr
  intro i hi
  rw [testBit_bitWord _ dim i hi]

theorem cellsProj_allCells_word {dim e x : Nat} (he : e < 2 ^ dim) (hx : x < 2 ^ dim) :
    cellsProj dim (allCells dim e) * word dim x = word dim e * (word dim e)ᴴ * word dim x := by
  have hL : cellsProj dim (allCells dim e) * word dim x =
      (if x = e then (1 : ℂ) else 0) • word dim x := by
    unfold word
    rw [cellsProj_mul_f_to_vec dim _ (allCells_lt dim e)]
    congr 1
    by_cases h : x = e
    · rw [ite_eq_left h, (cellsInd_eq_one_iff _ _).mpr
        (fun p hp ↦ (cells_allCells hx he).mpr h p hp)]
    · rw [ite_eq_right h]
      exact cellsInd_eq_zero_of_ne_one _ _ (fun h1 ↦ h ((cells_allCells hx he).mp
        ((cellsInd_eq_one_iff _ _).mp h1)))
  rw [hL, Matrix.mul_assoc, word_inner dim he hx]
  by_cases h : x = e
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp

/-- the projector onto every cell of a word is that word's projector -/
theorem cellsProj_allCells (dim e : Nat) (he : e < 2 ^ dim) :
    cellsProj dim (allCells dim e) = word dim e * (word dim e)ᴴ := by
  apply ext_of_mul_basis
  intro j
  rw [basis_vector_eq_f_to_vec_nat_to_funbool]
  change cellsProj dim (allCells dim e) * f_to_vec dim (labelOf dim j) =
    word dim e * (word dim e)ᴴ * f_to_vec dim (labelOf dim j)
  rw [f_to_vec_labelOf]
  exact cellsProj_allCells_word he (bitWord_lt _ dim)

/-- a state on every cell of a word is a multiple of that word -/
theorem satCells_allCells {dim e : Nat} (he : e < 2 ^ dim) {ρ : DensityMat dim}
    (h : satCells dim (allCells dim e) ρ) :
    ρ = ((word dim e)ᴴ * ρ * word dim e) 0 0 • (word dim e * (word dim e)ᴴ) := by
  have h' : cellsProj dim (allCells dim e) * ρ * (cellsProj dim (allCells dim e))ᴴ = ρ := h
  rw [cellsProj_allCells dim e he, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h'
  have h1 : (word dim e)ᴴ * ρ * word dim e =
      ((word dim e)ᴴ * ρ * word dim e) 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  calc ρ = word dim e * ((word dim e)ᴴ * ρ * word dim e) * (word dim e)ᴴ := by
        conv_lhs => rw [← h']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]; simp

theorem satCells_allCells_smul {dim e : Nat} (he : e < 2 ^ dim) (s : ℂ) :
    satCells dim (allCells dim e) (s • (word dim e * (word dim e)ᴴ)) := by
  show cellsProj dim (allCells dim e) * _ * (cellsProj dim (allCells dim e))ᴴ = _
  have hi := word_inner dim he he
  rw [ite_eq_left rfl] at hi
  rw [cellsProj_allCells dim e he, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc word dim e * (word dim e)ᴴ * (word dim e * (word dim e)ᴴ) * (word dim e * (word dim e)ᴴ)
      = word dim e * ((word dim e)ᴴ * word dim e) * ((word dim e)ᴴ * word dim e) *
          (word dim e)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi, Matrix.mul_one, Matrix.mul_one]

theorem trace_word_outer (dim x : Nat) (hx : x < 2 ^ dim) :
    Matrix.trace (word dim x * (word dim x)ᴴ) = 1 := by
  rw [Matrix.trace_mul_comm, word_inner dim hx hx, ite_eq_left rfl]
  simp

/-- the basis row's precondition at a word is support on that word -/
theorem basis_holds_iff (de : DefEnv) (fuel dim : Nat) (c : Ctx) (E : SExpr) (e : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hE : SExpr.evalF de fuel c E = (e : ℂ))
    (a : Assertion) (ha : a.ket = basisKet E) (ρ : DensityMat dim) :
    AssertionHolds de fuel c dim (some a) ρ ↔ satCells dim (allCells dim e) ρ := by
  obtain ⟨k, er, cr⟩ := a
  simp only at ha
  subst ha
  show satisfiesWriter de fuel c dim (.ketE E (.range .q (.lit 0) (.var "dim"))) ρ ↔ _
  rw [satisfiesWriter_iff_satCells de fuel c dim _ rfl, basisKet_cells de fuel dim c E e hd hE]

/-- the value of the binder bound `2^dim` -/
theorem pow_dim_value (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (.var "dim"))) = 2 ^ dim :=
  valN_toN (valN_pow de fuel c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd))

/-- A proved word action is the parsed basis row. -/
theorem block_of_basisAction (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P Q : SExpr) (p q : Nat → Nat) (pre post : Assertion)
    (hbind : b.binders = [("z", some ((SExpr.lit 2).pow (.var "dim")))])
    (hA : b.assumes = some pre) (hAk : pre.ket = basisKet P)
    (hE : b.ensures = some post) (hEk : post.ket = basisKet Q)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hp : ∀ z : Nat, z < 2 ^ dim → p z < 2 ^ dim) (hq : ∀ z : Nat, z < 2 ^ dim → q z < 2 ^ dim)
    (hact : ∀ z : Nat, z < 2 ^ dim → SProp'.holds de fuel (c.withVar "z" (z : ℂ)) b.requires →
      c_eval C (word dim (p z) * (word dim (p z))ᴴ) = word dim (q z) * (word dim (q z))ᴴ) :
    Block b de fuel c dim C := by
  unfold Block
  rw [hbind]
  intro z hz hreq ρ hρ
  rw [pow_dim_value de fuel dim c hd] at hz
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  rw [hA, basis_holds_iff de fuel dim _ P (p z) hd' (hP z) pre hAk] at hρ
  show AssertionHolds de fuel _ dim b.ensures (c_eval C ρ)
  rw [hE, basis_holds_iff de fuel dim _ Q (q z) hd' (hQ z) post hEk,
    satCells_allCells (hp z hz) hρ, c_eval_smul, hact z hz hreq]
  exact satCells_allCells_smul (hq z hz) _

/-- A well-formed command meeting its parsed basis row sends each word to its post word. -/
theorem basisAction_of_block (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P Q : SExpr) (p q : Nat → Nat) (pre post : Assertion)
    (hbind : b.binders = [("z", some ((SExpr.lit 2).pow (.var "dim")))])
    (hA : b.assumes = some pre) (hAk : pre.ket = basisKet P)
    (hE : b.ensures = some post) (hEk : post.ket = basisKet Q)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hp : ∀ z : Nat, z < 2 ^ dim → p z < 2 ^ dim) (hq : ∀ z : Nat, z < 2 ^ dim → q z < 2 ^ dim)
    (hOK : ComOK C) (hblock : Block b de fuel c dim C)
    (z : Nat) (hz : z < 2 ^ dim)
    (hreq : SProp'.holds de fuel (c.withVar "z" (z : ℂ)) b.requires) :
    c_eval C (word dim (p z) * (word dim (p z))ᴴ) = word dim (q z) * (word dim (q z))ᴴ := by
  have hb := hblock
  unfold Block at hb
  rw [hbind] at hb
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hrow := hb z (by rw [pow_dim_value de fuel dim c hd]; exact hz) hreq
    (word dim (p z) * (word dim (p z))ᴴ)
    (by rw [hA, basis_holds_iff de fuel dim _ P (p z) hd' (hP z) pre hAk]
        simpa only [one_smul] using satCells_allCells_smul (hp z hz) 1)
  change AssertionHolds de fuel _ dim b.ensures _ at hrow
  rw [hE, basis_holds_iff de fuel dim _ Q (q z) hd' (hQ z) post hEk] at hrow
  have hs := satCells_allCells (hq z hz) hrow
  have htr := congrArg Matrix.trace hs
  rw [c_eval_trace_preserving hOK, trace_word_outer dim _ (hp z hz), Matrix.trace_smul,
    trace_word_outer dim _ (hq z hz), smul_eq_mul, mul_one] at htr
  rw [hs, ← htr, one_smul]

/-- **Record marginals through a basis row.** A well-formed command sending each admitted word
`x` to `g x`, whose band `CB` reads `x`'s band `B`, moves `B`'s distribution to `CB` on every
state supported on the admitted words. -/
theorem marginal_of_wordAction {dim n B CB : Nat} (hB : B + n ≤ dim) (hCB : CB + n ≤ dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (C : BaseCom dim) (hOK : ComOK C)
    (g : Nat → Nat)
    (hact : ∀ x, x < 2 ^ dim → Cells L x →
      c_eval C (word dim x * (word dim x)ᴴ) = word dim (g x) * (word dim (g x))ᴴ)
    (hband : ∀ x, x < 2 ^ dim → Cells L x → ∀ i, i < n →
      (g x).testBit (CB + i) = x.testBit (B + i))
    (ρ : DensityMat dim) (hρ : satCells dim L ρ) (w : Nat) (hw : w < 2 ^ n) :
    bandReadsProb dim (strideWires CB 1 n) w (c_eval C ρ) =
      bandReadsProb dim (strideWires B 1 n) w ρ := by
  apply record_marginal_of_full_basis_rows hB hCB L hL C hOK ?_ ρ hρ w hw
  intro a ha
  have hx := bitWord_lt a dim
  have hax : ∀ q, q < dim → a q = (bitWord a dim).testBit q :=
    fun q hq ↦ (testBit_bitWord a dim q hq).symm
  have hcx : Cells L (bitWord a dim) := fun p hp ↦ by rw [← hax p.1 (hL p hp)]; exact ha p hp
  have hpure : FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim a =
      word dim (bitWord a dim) * (word dim (bitWord a dim))ᴴ := by
    show f_to_vec dim a * (f_to_vec dim a)ᴴ = _
    rw [show f_to_vec dim a = word dim (bitWord a dim) from
      f_to_vec_congr dim _ _ hax]
  rw [hpure, hact _ hx hcx]
  change bandReadsProb dim (strideWires CB 1 n) _
    (FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim _ _) = 1
  have hpat : ∀ p ∈ (strideWires CB 1 n).zipIdx,
      (bitWord a dim |> g |> Nat.testBit) p.1 = Nat.testBit (ewWord B n a) p.2 := by
    intro p hp
    rw [zipIdx_strideWires] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    simp only [Nat.one_mul]
    rw [hband _ hx hcx i hi', ← hax (B + i) (by omega), testBit_bitWord _ n i hi']
  rw [FormalRV.QParamSpec.BasisExpMeasureReadout.bandReadsProb_outerOf dim _ _ _ _
    (fun w hw ↦ by
      simp [strideWires] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      omega), ite_eq_left ⟨hpat, rfl⟩]

/-- **Cleared cells through a basis row.** If every admitted word's image meets the cells
`M`, so does the command's output on every positive state supported on the admitted words. -/
theorem cells_of_wordAction {dim : Nat} (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hM : ∀ p ∈ M, p.1 < dim) (C : BaseCom dim) (g : Nat → Nat)
    (hact : ∀ x, x < 2 ^ dim → Cells L x →
      c_eval C (word dim x * (word dim x)ᴴ) = word dim (g x) * (word dim (g x))ᴴ)
    (hcells : ∀ x, x < 2 ^ dim → Cells L x → Cells M (g x))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (hL' : satCells dim L ρ) :
    satCells dim M (c_eval C ρ) := by
  let Y := cellsProj dim M
  have hYH : Yᴴ = Y := cellsProj_conjTranspose dim M
  have hYI : Y * Y = Y := cellsProj_mul_self dim M
  let F := dualOf C (1 - Y)
  have hFpsd : F.PosSemidef := dualOf_posSemidef C (posSemidef_one_sub_proj hYH hYI)
  have hFZ : F * cellsProj dim L = 0 * cellsProj dim L := by
    apply mul_cellsProj_eq_of_basis_action L hL
    intro a ha
    rw [Matrix.zero_mul]
    have hx := bitWord_lt a dim
    have hax : ∀ q, q < dim → a q = (bitWord a dim).testBit q :=
      fun q hq ↦ (testBit_bitWord a dim q hq).symm
    have hcx : Cells L (bitWord a dim) := fun p hp ↦ by rw [← hax p.1 (hL p hp)]; exact ha p hp
    have hva : f_to_vec dim a = word dim (bitWord a dim) :=
      f_to_vec_congr dim _ _ hax
    rw [hva]
    apply mul_col_eq_zero_of_trace_eq_zero hFpsd
    rw [show F = dualOf C (1 - Y) from rfl, ← trace_mul_c_eval, hact _ hx hcx,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    have hY : Y * word dim (g (bitWord a dim)) = word dim (g (bitWord a dim)) := by
      show cellsProj dim M * f_to_vec dim _ = _
      rw [cellsProj_mul_f_to_vec dim M hM, (cellsInd_eq_one_iff _ _).mpr
        (hcells _ hx hcx), one_smul]
      rfl
    rw [← Matrix.mul_assoc, hY, sub_self]
  rw [Matrix.zero_mul] at hFZ
  have hz : cellsProj dim L * ρ * (cellsProj dim L)ᴴ = ρ := hL'
  have htr : Matrix.trace ((1 - Y) * c_eval C ρ) = 0 := by
    rw [trace_mul_c_eval]
    change Matrix.trace (F * ρ) = 0
    calc Matrix.trace (F * ρ) = Matrix.trace (F * (cellsProj dim L * ρ * (cellsProj dim L)ᴴ)) := by
          rw [hz]
      _ = Matrix.trace (F * cellsProj dim L * ρ * (cellsProj dim L)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFZ, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  exact proj_conj_eq_self_of_trace_compl_zero hYH hYI (c_eval_psd_preserving C ρ hρ) htr

end FormalRV.Audit.SharedGadgets.WordContract

#verify_clean FormalRV.Audit.SharedGadgets.WordContract.cellsProj_allCells
#verify_clean FormalRV.Audit.SharedGadgets.WordContract.satCells_allCells
#verify_clean FormalRV.Audit.SharedGadgets.WordContract.block_of_basisAction
#verify_clean FormalRV.Audit.SharedGadgets.WordContract.basisAction_of_block
#verify_clean FormalRV.Audit.SharedGadgets.WordContract.marginal_of_wordAction
#verify_clean FormalRV.Audit.SharedGadgets.WordContract.cells_of_wordAction
