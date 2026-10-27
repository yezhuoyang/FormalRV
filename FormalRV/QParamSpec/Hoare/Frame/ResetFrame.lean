import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.QParamSpec.Basis.Readout.Readout
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.Examples.Lookup.ListDriver
import FormalRV.Verifier.ProofGate
import Mathlib.Analysis.Matrix.Order

/-!
# Reset frames: a command that never touches `w` commutes with forgetting `w`

`forgetRest dim rs` is the repository's reset-based "forget these wires" channel — a chain of
`resetAt dim w := Com.meas w (embedU (X w)) cskip`.  A command `C` that avoids every wire in `rs`
(syntactically: `ComAvoids w C`) commutes with it, because every Kraus operator of a reset is a
single-wire pad on `w` and `C`'s own Kraus operators are built from pads/projectors on other wires.

The consequences transported here:
* a Born read of a band disjoint from `rs` is blind to `forgetRest rs` (`bandReadsProb_forgetRest_eq`);
* cell support on wires disjoint from `rs` transports BACK through `forgetRest rs` for a
  positive-semidefinite state (`satCells_of_forgetRest`).

Everything is stated over the shipped `c_eval` / `resetAt` / `forgetRest` / `bandReadsProb` /
`cellsProj` / `satCells`; nothing is redefined.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_add)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest forgetRest_nil
  forgetRest_cons bandReadsProb bandProj bandProj_eq_padBand padBand_eq_prod padFactors
  stabilises_of_support)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_nil cellsProj_cons)
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.QParamSpec.BasisForget (trace_forgetRest)
open FormalRV.Examples.Lookup.ListDriver (uc_eval_X_eq σx_conjTranspose)
open FormalRV.SQIRPort (pad_u_comm_uc_eval_of_fresh)
open FormalRV.QParamSpec.BasisMeasBasis (emCellCom)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisReadout (roChain)
open Matrix
open scoped MatrixOrder ComplexOrder

/-! ## §0  Commuting with every single-wire operator on `w` -/

/-- `M` commutes with every single-wire operator padded onto wire `w`. -/
def PadComm (dim w : Nat) (M : Square dim) : Prop :=
  ∀ N : Matrix (Fin 2) (Fin 2) ℂ, M * pad_u dim w N = pad_u dim w N * M

namespace PadComm

variable {dim w : Nat}

theorem one : PadComm dim w (1 : Square dim) := fun N => by
  rw [Matrix.one_mul, Matrix.mul_one]

theorem mul {M M' : Square dim} (h : PadComm dim w M) (h' : PadComm dim w M') :
    PadComm dim w (M * M') := fun N => by
  rw [Matrix.mul_assoc, h' N, ← Matrix.mul_assoc, h N, Matrix.mul_assoc]

theorem add {M M' : Square dim} (h : PadComm dim w M) (h' : PadComm dim w M') :
    PadComm dim w (M + M') := fun N => by
  rw [Matrix.add_mul, Matrix.mul_add, h N, h' N]

theorem sub {M M' : Square dim} (h : PadComm dim w M) (h' : PadComm dim w M') :
    PadComm dim w (M - M') := fun N => by
  rw [Matrix.sub_mul, Matrix.mul_sub, h N, h' N]

theorem conjTranspose {M : Square dim} (h : PadComm dim w M) : PadComm dim w Mᴴ := fun N => by
  have h1 := congrArg Matrix.conjTranspose (h Nᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pad_u_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h1
  exact h1.symm

/-- A pad on a different wire commutes (no bounds needed). -/
theorem of_pad {v : Nat} (hvw : v ≠ w) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    PadComm dim w (pad_u dim v A) := fun N =>
  pad_u_disjoint_comm' dim v w A N hvw

/-- A projector on a different wire commutes. -/
theorem proj {n : Nat} (hn : n ≠ w) (b : Bool) : PadComm dim w (BaseUCom.proj n dim b) :=
  of_pad hn (BaseUCom.bool_to_matrix b)

/-- The matrix of a unitary circuit that is fresh on `w` commutes. -/
theorem uc_eval {u : BaseUCom dim} (hu : BaseUCom.is_fresh w u) :
    PadComm dim w (uc_eval u) := fun N =>
  (pad_u_comm_uc_eval_of_fresh w u hu N).symm

/-- Push a pad-conjugation through an `M`-conjugation. -/
theorem conj_pad_eq {M : Square dim} (h : PadComm dim w M) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMat dim) :
    M * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ) * Mᴴ
      = pad_u dim w N * (M * ρ * Mᴴ) * (pad_u dim w N)ᴴ := by
  have h2 := h.conjTranspose Nᴴ
  rw [← pad_u_conjTranspose] at h2
  calc M * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ) * Mᴴ
      = (M * pad_u dim w N) * ρ * ((pad_u dim w N)ᴴ * Mᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (pad_u dim w N * M) * ρ * (Mᴴ * (pad_u dim w N)ᴴ) := by rw [h N, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem pad_conj_eq {M : Square dim} (h : PadComm dim w M) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMat dim) :
    pad_u dim w N * (M * ρ * Mᴴ) * (pad_u dim w N)ᴴ
      = M * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ) * Mᴴ :=
  (h.conj_pad_eq N ρ).symm

/-- The projector of a cell list on wires other than `w` commutes. -/
theorem cellsProj (L : List (Nat × Bool)) (hdis : ∀ p ∈ L, p.1 ≠ w) :
    PadComm dim w (cellsProj dim L) := by
  induction L with
  | nil => rw [cellsProj_nil]; exact one
  | cons p L ih =>
    rw [cellsProj_cons]
    exact (proj (hdis p List.mem_cons_self) p.2).mul
      (ih (fun q hq => hdis q (List.mem_cons_of_mem _ hq)))

/-- The band projector of a band avoiding `w` commutes (generalises the private
`bandProj_comm_x` of `Basis/ReadoutRecordFrame.lean` to any 2×2 `N`). -/
theorem bandProj (ws : List Nat) (bitAt : Nat → Bool) (hdis : ∀ q ∈ ws, q ≠ w) :
    PadComm dim w (bandProj dim ws bitAt) := fun N => by
  rw [bandProj_eq_padBand, padBand_eq_prod]
  apply Commute.list_prod_left
  intro A hA
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  exact pad_u_disjoint_comm' dim p.1 w _ N (hdis p.1 (List.fst_mem_of_mem_zipIdx hp))

end PadComm

/-! ## §1  `ComAvoids`: the syntactic "never touches `w`" -/

/-- `C` never touches wire `w`: every gate is fresh on `w` and no measurement reads `w`. -/
inductive ComAvoids {dim : Nat} (w : Nat) : BaseCom dim → Prop
  | cskip : ComAvoids w Com.cskip
  | embedU (u : BaseUCom dim) (hu : BaseUCom.is_fresh w u) : ComAvoids w (Com.embedU u)
  | useq {c₁ c₂ : BaseCom dim} (h₁ : ComAvoids w c₁) (h₂ : ComAvoids w c₂) :
      ComAvoids w (Com.useq c₁ c₂)
  | meas (n : Nat) {c₁ c₂ : BaseCom dim} (hn : n ≠ w) (h₁ : ComAvoids w c₁)
      (h₂ : ComAvoids w c₂) : ComAvoids w (Com.meas n c₁ c₂)

/-- ★ **A command avoiding `w` commutes with every pad-conjugation on `w`.** -/
theorem c_eval_pad_conj_of_avoids {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    c_eval C (pad_u dim w N * ρ * (pad_u dim w N)ᴴ)
      = pad_u dim w N * c_eval C ρ * (pad_u dim w N)ᴴ := by
  induction h generalizing ρ with
  | cskip => rfl
  | embedU u hu =>
    show uc_eval u * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ) * (uc_eval u)ᴴ
      = pad_u dim w N * (uc_eval u * ρ * (uc_eval u)ᴴ) * (pad_u dim w N)ᴴ
    exact (PadComm.uc_eval hu).conj_pad_eq N ρ
  | useq h₁ h₂ ih₁ ih₂ =>
    show c_eval _ (c_eval _ (pad_u dim w N * ρ * (pad_u dim w N)ᴴ))
      = pad_u dim w N * c_eval _ (c_eval _ ρ) * (pad_u dim w N)ᴴ
    rw [ih₁, ih₂]
  | meas n hn h₁ h₂ ih₁ ih₂ =>
    show c_eval _ (BaseUCom.proj n dim true * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ)
          * (BaseUCom.proj n dim true)ᴴ)
        + c_eval _ (BaseUCom.proj n dim false * (pad_u dim w N * ρ * (pad_u dim w N)ᴴ)
          * (BaseUCom.proj n dim false)ᴴ)
      = pad_u dim w N * (c_eval _ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
          + c_eval _ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
        * (pad_u dim w N)ᴴ
    rw [(PadComm.proj hn true).conj_pad_eq, (PadComm.proj hn false).conj_pad_eq, ih₁, ih₂,
      Matrix.mul_add, Matrix.add_mul]

/-! ## §2  Commuting with one reset, then with a whole `forgetRest` -/

/-- The definitional shape of one reset, spelled with the pads it is made of. -/
private theorem c_eval_resetAt_shape (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) ρ
      = pad_u dim w σx * (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
          * (pad_u dim w σx)ᴴ
        + BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ := by
  show uc_eval (BaseUCom.X w : BaseUCom dim)
        * (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
        * (uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ
      + BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ = _
  rw [uc_eval_X_eq]

/-- ★ **A command avoiding `w` commutes with the reset of `w`.** -/
theorem c_eval_resetAt_comm_of_avoids {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C)
    (ρ : DensityMat dim) :
    c_eval C (c_eval (resetAt dim w) ρ) = c_eval (resetAt dim w) (c_eval C ρ) := by
  have hP : ∀ (b : Bool) (σ : DensityMat dim),
      c_eval C (BaseUCom.proj w dim b * σ * (BaseUCom.proj w dim b)ᴴ)
        = BaseUCom.proj w dim b * c_eval C σ * (BaseUCom.proj w dim b)ᴴ :=
    fun b σ => c_eval_pad_conj_of_avoids h (BaseUCom.bool_to_matrix b) σ
  rw [c_eval_resetAt_shape, c_eval_resetAt_shape, c_eval_add,
    c_eval_pad_conj_of_avoids h σx, hP, hP]

/-- ★★ **A command avoiding every wire of `rs` commutes with `forgetRest rs`.** -/
theorem c_eval_forgetRest_comm {dim : Nat} {C : BaseCom dim} (rs : List Nat)
    (h : ∀ w ∈ rs, ComAvoids w C) (ρ : DensityMat dim) :
    c_eval C (forgetRest dim rs ρ) = forgetRest dim rs (c_eval C ρ) := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons w t ih =>
    rw [forgetRest_cons, forgetRest_cons, ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),
      c_eval_resetAt_comm_of_avoids (h w List.mem_cons_self)]

/-- One reset commutes with conjugation by a matrix that commutes with every pad on `w`. -/
theorem c_eval_resetAt_conj_comm {dim w : Nat} {M : Square dim} (hM : PadComm dim w M)
    (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (M * ρ * Mᴴ) = M * c_eval (resetAt dim w) ρ * Mᴴ := by
  rw [c_eval_resetAt_shape, c_eval_resetAt_shape]
  have hP : ∀ b : Bool, BaseUCom.proj w dim b * (M * ρ * Mᴴ) * (BaseUCom.proj w dim b)ᴴ
      = M * (BaseUCom.proj w dim b * ρ * (BaseUCom.proj w dim b)ᴴ) * Mᴴ :=
    fun b => hM.pad_conj_eq (BaseUCom.bool_to_matrix b) ρ
  rw [hP true, hP false, hM.pad_conj_eq σx, Matrix.mul_add, Matrix.add_mul]

/-- ★★ **`forgetRest rs` commutes with conjugation by anything that commutes with every pad on
every wire of `rs`.** -/
theorem forgetRest_conj_comm {dim : Nat} (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (rs : List Nat)
    (h : ∀ w ∈ rs, ∀ N : Matrix (Fin 2) (Fin 2) ℂ, M * pad_u dim w N = pad_u dim w N * M)
    (ρ : DensityMat dim) :
    forgetRest dim rs (M * ρ * Mᴴ) = M * forgetRest dim rs ρ * Mᴴ := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons w t ih =>
    rw [forgetRest_cons, forgetRest_cons, c_eval_resetAt_conj_comm (h w List.mem_cons_self),
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-! ## §3  Traces against an operator that commutes with the reset wires -/

/-- `tr (P · (A ρ Aᴴ)) = tr (P · (AᴴA) ρ)` for a pad `A` on a wire `P` commutes with. -/
theorem trace_mul_pad_conj {dim w : Nat} {P : Square dim} (hP : PadComm dim w P)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (σ : DensityMat dim) :
    Matrix.trace (P * (pad_u dim w N * σ * (pad_u dim w N)ᴴ))
      = Matrix.trace (P * (pad_u dim w (Nᴴ * N) * σ)) := by
  calc Matrix.trace (P * (pad_u dim w N * σ * (pad_u dim w N)ᴴ))
      = Matrix.trace ((P * pad_u dim w N * σ) * (pad_u dim w N)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((pad_u dim w N)ᴴ * (P * pad_u dim w N * σ)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((pad_u dim w Nᴴ * P) * pad_u dim w N) * σ) := by
        rw [pad_u_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((P * (pad_u dim w Nᴴ * pad_u dim w N)) * σ) := by
        rw [← hP Nᴴ]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [pad_u_mul_pad_u, Matrix.mul_assoc]

/-- One reset is invisible to a trace against an operator commuting with its wire. -/
theorem trace_mul_resetAt_eq {dim w : Nat} (P : Square dim) (hw : w < dim)
    (hP : PadComm dim w P) (ρ : DensityMat dim) :
    Matrix.trace (P * c_eval (resetAt dim w) ρ) = Matrix.trace (P * ρ) := by
  rw [c_eval_resetAt_shape, Matrix.mul_add, Matrix.trace_add, trace_mul_pad_conj hP,
    σx_conjTranspose, σx_mul_σx, pad_u_id hw, Matrix.one_mul]
  change Matrix.trace (P * (pad_u dim w (BaseUCom.bool_to_matrix true) * ρ
      * (pad_u dim w (BaseUCom.bool_to_matrix true))ᴴ))
    + Matrix.trace (P * (pad_u dim w (BaseUCom.bool_to_matrix false) * ρ
      * (pad_u dim w (BaseUCom.bool_to_matrix false))ᴴ)) = _
  rw [trace_mul_pad_conj hP, trace_mul_pad_conj hP, BaseUCom.bool_to_matrix_conjTranspose,
    BaseUCom.bool_to_matrix_conjTranspose, BaseUCom.bool_to_matrix_true,
    BaseUCom.bool_to_matrix_false, proj1_mul_proj1, proj0_mul_proj0, ← Matrix.trace_add,
    ← Matrix.mul_add, ← Matrix.add_mul, ← pad_u_add, add_comm proj1 proj0,
    proj0_add_proj1_eq_id, pad_u_id hw, Matrix.one_mul]

/-- ★★ **`forgetRest rs` is invisible to a trace against an operator that commutes with every pad
on every wire of `rs`.** -/
theorem trace_mul_forgetRest_eq {dim : Nat} (P : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (rs : List Nat) (hw : ∀ w ∈ rs, w < dim)
    (hcomm : ∀ w ∈ rs, ∀ N : Matrix (Fin 2) (Fin 2) ℂ, P * pad_u dim w N = pad_u dim w N * P)
    (ρ : DensityMat dim) :
    Matrix.trace (P * forgetRest dim rs ρ) = Matrix.trace (P * ρ) := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons w t ih =>
    rw [forgetRest_cons, ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
      (fun v hv => hcomm v (List.mem_cons_of_mem _ hv)),
      trace_mul_resetAt_eq P (hw w List.mem_cons_self) (hcomm w List.mem_cons_self)]

/-- ★★★ **A Born read of a band disjoint from `rs` is blind to `forgetRest rs`.** -/
theorem bandReadsProb_forgetRest_eq {dim : Nat} (ws rs : List Nat) (hw : ∀ w ∈ rs, w < dim)
    (hdis : ∀ w ∈ rs, ∀ q ∈ ws, q ≠ w) (v : Nat) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (forgetRest dim rs ρ) = bandReadsProb dim ws v ρ :=
  trace_mul_forgetRest_eq _ rs hw
    (fun w hw' => PadComm.bandProj ws (fun j => Nat.testBit v j) (hdis w hw')) ρ

/-! ## §4  Cell support transports back through `forgetRest` -/

theorem proj_comm_proj (dim v u : Nat) (b c : Bool) :
    BaseUCom.proj v dim b * BaseUCom.proj u dim c
      = BaseUCom.proj u dim c * BaseUCom.proj v dim b := by
  by_cases hvu : v = u
  · subst hvu
    show pad_u dim v (BaseUCom.bool_to_matrix b) * pad_u dim v (BaseUCom.bool_to_matrix c)
      = pad_u dim v (BaseUCom.bool_to_matrix c) * pad_u dim v (BaseUCom.bool_to_matrix b)
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> cases c <;> simp only [BaseUCom.bool_to_matrix_true,
      BaseUCom.bool_to_matrix_false, proj0_mul_proj1, proj1_mul_proj0]
  · exact pad_u_disjoint_comm' dim v u _ _ hvu

theorem proj_comm_cellsProj (dim v : Nat) (b : Bool) (L : List (Nat × Bool)) :
    BaseUCom.proj v dim b * cellsProj dim L = cellsProj dim L * BaseUCom.proj v dim b := by
  induction L with
  | nil => rw [cellsProj_nil, Matrix.one_mul, Matrix.mul_one]
  | cons p L ih =>
    rw [cellsProj_cons, ← Matrix.mul_assoc, proj_comm_proj, Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

/-- The cell projector is Hermitian. -/
theorem cellsProj_conjTranspose (dim : Nat) (L : List (Nat × Bool)) :
    (cellsProj dim L)ᴴ = cellsProj dim L := by
  induction L with
  | nil => rw [cellsProj_nil, Matrix.conjTranspose_one]
  | cons p L ih =>
    rw [cellsProj_cons, Matrix.conjTranspose_mul, ih, BaseUCom.proj_conjTranspose,
      proj_comm_cellsProj]

/-- The cell projector is idempotent. -/
theorem cellsProj_mul_self (dim : Nat) (L : List (Nat × Bool)) :
    cellsProj dim L * cellsProj dim L = cellsProj dim L := by
  induction L with
  | nil => rw [cellsProj_nil, Matrix.one_mul]
  | cons p L ih =>
    rw [cellsProj_cons]
    calc BaseUCom.proj p.1 dim p.2 * cellsProj dim L
          * (BaseUCom.proj p.1 dim p.2 * cellsProj dim L)
        = BaseUCom.proj p.1 dim p.2 * (cellsProj dim L * BaseUCom.proj p.1 dim p.2)
            * cellsProj dim L := by simp only [Matrix.mul_assoc]
      _ = (BaseUCom.proj p.1 dim p.2 * BaseUCom.proj p.1 dim p.2)
            * (cellsProj dim L * cellsProj dim L) := by
          rw [← proj_comm_cellsProj]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [BaseUCom.proj_mul_proj, ih]

/-- ★★★ **Cell support on wires disjoint from `rs` transports BACK through `forgetRest rs`** for a
positive-semidefinite state.  (`hL` is not needed by the argument; it is kept for the shape the
callers have.) -/
theorem satCells_of_forgetRest {dim : Nat} (L : List (Nat × Bool)) (rs : List Nat)
    (hL : ∀ p ∈ L, p.1 < dim) (hw : ∀ w ∈ rs, w < dim)
    (hdis : ∀ p ∈ L, ∀ w ∈ rs, p.1 ≠ w) (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (h : satCells dim L (forgetRest dim rs ρ)) : satCells dim L ρ := by
  have _ := hL
  have hPH : (cellsProj dim L)ᴴ = cellsProj dim L := cellsProj_conjTranspose dim L
  have hPP : cellsProj dim L * cellsProj dim L = cellsProj dim L := cellsProj_mul_self dim L
  have hPc : ∀ w ∈ rs, PadComm dim w (cellsProj dim L) :=
    fun w hw' => PadComm.cellsProj L (fun p hp => hdis p hp w hw')
  -- the complementary projector
  set Q : Square dim := 1 - cellsProj dim L with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hQc : ∀ w ∈ rs, PadComm dim w Q :=
    fun w hw' => PadComm.one.sub (hPc w hw')
  -- the forgotten state is fixed by the cell projector, so `Q` has zero weight on it …
  have hPF : cellsProj dim L * forgetRest dim rs ρ = forgetRest dim rs ρ := by
    have h' : cellsProj dim L * forgetRest dim rs ρ * (cellsProj dim L)ᴴ
        = forgetRest dim rs ρ := h
    calc cellsProj dim L * forgetRest dim rs ρ
        = cellsProj dim L * (cellsProj dim L * forgetRest dim rs ρ * (cellsProj dim L)ᴴ) := by
          rw [h']
      _ = (cellsProj dim L * cellsProj dim L) * forgetRest dim rs ρ * (cellsProj dim L)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = forgetRest dim rs ρ := by rw [hPP, h']
  -- … and, by §3, the same zero weight on `ρ` itself
  have htr : Matrix.trace (Q * ρ) = 0 := by
    rw [← trace_mul_forgetRest_eq Q rs hw (fun w hw' N => hQc w hw' N) ρ, hQ, Matrix.sub_mul,
      Matrix.one_mul, hPF, sub_self, Matrix.trace_zero]
  -- positivity: `Q ρ Q` is PSD with zero trace, hence `0`; then `x⋆ ρ x = 0 ⇒ ρ x = 0` on the
  -- range of `Q` gives `ρ Q = 0`
  have hS : (Q * ρ * Qᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same Q
  have htrS : (Q * ρ * Qᴴ).trace = 0 := by
    rw [hQH, Matrix.trace_mul_cycle, hQQ, htr]
  have hS0 : Q * ρ * Q = 0 := by
    have h0 := hS.trace_eq_zero_iff.mp htrS
    rwa [hQH] at h0
  have hvec : ∀ x : Fin (2 ^ dim) → ℂ, (ρ * Q) *ᵥ x = 0 := by
    intro x
    rw [← Matrix.mulVec_mulVec]
    apply (hρ.dotProduct_mulVec_zero_iff (Q *ᵥ x)).mp
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQH, hS0, Matrix.vecMul_zero,
      zero_dotProduct]
  have hρQ : ρ * Q = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hvec x, Matrix.zero_mulVec]
  have hρP : ρ * cellsProj dim L = ρ := by
    have : ρ * (1 - cellsProj dim L) = 0 := hρQ
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hρH : ρᴴ = ρ := hρ.1
  have hPρ : cellsProj dim L * ρ = ρ := by
    have h2 := congrArg Matrix.conjTranspose hρP
    rwa [Matrix.conjTranspose_mul, hρH, hPH] at h2
  exact stabilises_of_support (cellsProj dim L) ρ hPH hρH hPρ

/-! ## §5  The measuring cells GE2021 uses avoid every other wire -/

theorem ComAvoids.writeCell {dim : Nat} (w j r : Nat) (hj : w ≠ j) (hr : w ≠ r) :
    ComAvoids w (writeCell dim j r) :=
  ComAvoids.meas j (Ne.symm hj) (ComAvoids.embedU _ ((BaseUCom.fresh_X w r).mp hr))
    ComAvoids.cskip

theorem ComAvoids.emCellCom {dim : Nat} (w q c t : Nat) (hq : w ≠ q) (hc : w ≠ c) (ht : w ≠ t) :
    ComAvoids w (emCellCom dim q c t) :=
  ComAvoids.useq
    (ComAvoids.meas q (Ne.symm hq) (ComAvoids.embedU _ ((BaseUCom.fresh_X w c).mp hc))
      ComAvoids.cskip)
    (ComAvoids.meas c (Ne.symm hc)
      (ComAvoids.useq
        (ComAvoids.embedU _ ((BaseUCom.fresh_CNOT w q t).mp ⟨hq, ht⟩))
        (ComAvoids.embedU _ ((BaseUCom.fresh_X w q).mp hq)))
      ComAvoids.cskip)

theorem ComAvoids.foldl_range {dim : Nat} (w n : Nat) (cell : Nat → BaseCom dim)
    (h : ∀ k, k < n → ComAvoids w (cell k)) :
    ComAvoids w ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  induction n with
  | zero => exact ComAvoids.cskip
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ComAvoids.useq (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem ComAvoids.roChain {dim : Nat} (w B cb n : Nat)
    (h : ∀ k, k < n → w ≠ B + k ∧ w ≠ cb + k) : ComAvoids w (roChain dim B cb n) := by
  induction n with
  | zero => exact ComAvoids.cskip
  | succ n ih =>
    show ComAvoids w (Com.useq (FormalRV.QParamSpec.BasisReadout.roChain dim B cb n)
      (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell dim (B + n) (cb + n)))
    exact ComAvoids.useq (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (ComAvoids.writeCell w (B + n) (cb + n) (h n (Nat.lt_succ_self n)).1
        (h n (Nat.lt_succ_self n)).2)

end FormalRV.QParamSpec.Hoare

#verify_clean FormalRV.QParamSpec.Hoare.PadComm.conj_pad_eq
#verify_clean FormalRV.QParamSpec.Hoare.PadComm.cellsProj
#verify_clean FormalRV.QParamSpec.Hoare.PadComm.bandProj
#verify_clean FormalRV.QParamSpec.Hoare.c_eval_pad_conj_of_avoids
#verify_clean FormalRV.QParamSpec.Hoare.c_eval_resetAt_comm_of_avoids
#verify_clean FormalRV.QParamSpec.Hoare.c_eval_forgetRest_comm
#verify_clean FormalRV.QParamSpec.Hoare.c_eval_resetAt_conj_comm
#verify_clean FormalRV.QParamSpec.Hoare.forgetRest_conj_comm
#verify_clean FormalRV.QParamSpec.Hoare.trace_mul_pad_conj
#verify_clean FormalRV.QParamSpec.Hoare.trace_mul_resetAt_eq
#verify_clean FormalRV.QParamSpec.Hoare.trace_mul_forgetRest_eq
#verify_clean FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq
#verify_clean FormalRV.QParamSpec.Hoare.proj_comm_proj
#verify_clean FormalRV.QParamSpec.Hoare.proj_comm_cellsProj
#verify_clean FormalRV.QParamSpec.Hoare.cellsProj_conjTranspose
#verify_clean FormalRV.QParamSpec.Hoare.cellsProj_mul_self
#verify_clean FormalRV.QParamSpec.Hoare.satCells_of_forgetRest
#verify_clean FormalRV.QParamSpec.Hoare.ComAvoids.writeCell
#verify_clean FormalRV.QParamSpec.Hoare.ComAvoids.emCellCom
#verify_clean FormalRV.QParamSpec.Hoare.ComAvoids.foldl_range
#verify_clean FormalRV.QParamSpec.Hoare.ComAvoids.roChain
