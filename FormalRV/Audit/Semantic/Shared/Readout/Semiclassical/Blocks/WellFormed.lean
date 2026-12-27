import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Controls
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Hoare.PairSupport

/-!
# The window loop preserves trace

The readout of a window is a well-formed command when its wires and records are on the device
(`comOK_qpeRead`), and the loop of windows preserves the trace of a state when the windows do
(`trace_blkLoop`).  The windows are asked for trace preservation only: a lowered callee is known
to preserve trace (`Descent/Passes/Ground/GroundChannel`), not to be syntactically well formed.

`blkLoop_satCells`: after the loop, from a branch with clear exponent wires and records, every
exponent wire is in `|0⟩` (it is measured and reset by its window's readout, and the windows read
it as a control): the state is in the support of any list of cells `(q, false)` on exponent
wires.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList ComAvoids)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParam.Ex1 (hBandCom)
open GEWordContract (Vec word)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_mul_f_to_vec cellsInd_eq_one_iff)
open FormalRV.QParamSpec.CallFrame (satCells satCells_add)
open FormalRV.QParamSpec.Hoare (satCells_sum)
open Matrix

/-! ## Well-formedness -/

theorem comOK_rotCells (dim q : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (hq : q < dim) :
    ∀ D, (∀ t < D, wire t < dim) → ComOK (rotCells dim q D wire angle)
  | 0, _ => ComOK.cskip
  | D + 1, hw => by
      have ih := comOK_rotCells dim q wire angle hq D fun t ht ↦ hw t (by omega)
      unfold rotCells at ih ⊢
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact ComOK.useq ih (ComOK.meas (hw D (by omega))
        (ComOK.embedU (UCom.WellTyped.app1 hq)) ComOK.cskip)

theorem comOK_writeCell (dim j r : Nat) (hj : j < dim) (hr : r < dim) :
    ComOK (writeCell dim j r) :=
  ComOK.meas hj (ComOK.embedU (UCom.WellTyped.app1 hr)) ComOK.cskip

theorem comOK_stageCell (dim q k D : Nat) (wire : Nat → Nat) (angle : Nat → ℝ) (hq : q < dim)
    (hk : k < dim) (hw : ∀ t < D, wire t < dim) : ComOK (stageCell dim q k D wire angle) :=
  ComOK.useq (comOK_rotCells dim q wire angle hq D hw)
    (ComOK.useq (ComOK.embedU (UCom.WellTyped.app1 hq))
      (ComOK.useq (comOK_writeCell dim q k hq hk) (comOK_writeCell dim k q hk hq)))

theorem comOK_windowCells (dim : Nat) (q k D : Nat → Nat) (wire : Nat → Nat → Nat)
    (angle : Nat → Nat → ℝ) :
    ∀ n, (∀ i < n, q i < dim ∧ k i < dim ∧ ∀ t < D i, wire i t < dim) →
      ComOK (windowCells dim n q k D wire angle)
  | 0, _ => ComOK.cskip
  | n + 1, h => by
      have ih := comOK_windowCells dim q k D wire angle n fun i hi ↦ h i (by omega)
      unfold windowCells at ih ⊢
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact ComOK.useq ih (comOK_stageCell dim (q n) (k n) (D n) (wire n) (angle n)
        (h n (by omega)).1 (h n (by omega)).2.1 (h n (by omega)).2.2)

/-- **A window's readout is well formed** when its wires and records are on the device. -/
theorem comOK_qpeRead (dim xw R0 nA p w : Nat) (hx : xw + w ≤ dim) (hr : R0 + p + w ≤ dim) :
    ComOK (qpeRead dim xw R0 nA p w) := by
  unfold qpeRead
  refine comOK_windowCells dim _ _ _ _ _ w fun i hi ↦ ⟨by omega, by omega, fun t _ ↦ by omega⟩

/-- **The window loop preserves trace** when the windows do, and the window wires and the records
are on the device. -/
theorem trace_blkLoop (dim xw R0 nA : Nat) (wid : Nat → Nat) (M : Nat → BaseCom dim) :
    ∀ n, (∀ k < n, ∀ ρ, Matrix.trace (c_eval (M k) ρ) = Matrix.trace ρ) →
      (∀ k < n, xw + wid k ≤ dim) → R0 + blkPos wid n ≤ dim →
      ∀ ρ, Matrix.trace (c_eval (blkLoop dim xw R0 nA wid M n) ρ) = Matrix.trace ρ
  | 0, _, _, _, _ => rfl
  | n + 1, hM, hx, hr, ρ => by
      have hp : blkPos wid (n + 1) = blkPos wid n + wid n := rfl
      rw [show blkLoop dim xw R0 nA wid M (n + 1) =
        Com.useq (blkLoop dim xw R0 nA wid M n)
          (Com.useq (hBandCom dim xw (wid n))
            (Com.useq (M n) (qpeRead dim xw R0 nA (blkPos wid n) (wid n)))) from rfl]
      simp only [c_eval_useq]
      rw [c_eval_trace_preserving
          (comOK_qpeRead dim xw R0 nA (blkPos wid n) (wid n) (hx n (by omega)) (by omega)),
        hM n (by omega),
        c_eval_trace_preserving
          (FormalRV.QParamSpec.BasisForget.comOK_hBandCom dim xw (wid n) (hx n (by omega)))]
      exact trace_blkLoop dim xw R0 nA wid M n (fun k hk ↦ hM k (by omega))
        (fun k hk ↦ hx k (by omega)) (by omega) ρ

/-! ## The exponent wires end clear -/

/-- Cell support of a sum over a list. -/
theorem satCells_list_sum {dim : Nat} {L : List (Nat × Bool)} {ι : Type} (l : List ι)
    (ρ : ι → DensityMat dim) (h : ∀ i ∈ l, satCells dim L (ρ i)) :
    satCells dim L (l.map ρ).sum := by
  induction l with
  | nil =>
      unfold satCells
      simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons]
      exact satCells_add (h a List.mem_cons_self) (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

section Cells

variable {dim xw wE R0 nE : Nat}

/-- A branch with the exponent value `0` is fixed by the projector of cells `(q, false)` on
exponent wires. -/
theorem blkVec_cells (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (L : List (Nat × Bool))
    (hLd : ∀ p ∈ L, p.1 < dim) (hL : ∀ p ∈ L, xw ≤ p.1 ∧ p.1 < xw + wE ∧ p.2 = false)
    (r : Nat) (u : Nat → ℂ) :
    cellsProj dim L * blkVec dim xw wE R0 nE 0 r u = blkVec dim xw wE R0 nE 0 r u := by
  unfold blkVec
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_smul]
  congr 1
  show cellsProj dim L * f_to_vec dim (Nat.testBit (blkWord xw wE R0 nE 0 r z)) = _
  rw [cellsProj_mul_f_to_vec dim L hLd, (cellsInd_eq_one_iff _ _).mpr ?_, one_smul]
  · rfl
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hL p hp
    rw [h3, blkWord_bit, ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩, Nat.zero_testBit]

/-- **The exponent wires end clear.**  After the loop of windows that avoid the readout's records
and read the exponent wires as controls, from a branch with clear exponent wires and records, the
state is in the support of any cells `(q, false)` on exponent wires. -/
theorem blkLoop_satCells (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (M : Nat → BaseCom dim) (nA : Nat) (wid : Nat → Nat)
    (u0 : Nat → ℂ) (n : Nat) (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n ≤ nE)
    (hrec : ∀ k < n, ∀ q, R0 ≤ q → q < R0 + nE → ComAvoids q (M k))
    (hexp : ∀ k < n, ∀ q, xw ≤ q → q < xw + wE → ReadsAsControl q (M k))
    (L : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < dim)
    (hL : ∀ p ∈ L, xw ≤ p.1 ∧ p.1 < xw + wE ∧ p.2 = false) :
    satCells dim L (c_eval (blkLoop dim xw R0 nA wid M n)
      (blkVec dim xw wE R0 nE 0 0 u0 * (blkVec dim xw wE R0 nE 0 0 u0)ᴴ)) := by
  rw [blk_loop hx hfit hdis M (fun _ K a ↦ blkBlock dim xw wE R0 nE K a) nA wid u0 n hwid hpos
    (blk_hyp_of_controls hx hfit M wid n hpos hrec hexp) n (le_refl n)]
  refine satCells_list_sum _ _ fun J _ ↦ satCells_sum _ _ fun r _ ↦ ?_
  have hfix := blkVec_cells (nE := nE) hdis L hLd hL r
    (blkAmp (fun _ K a ↦ blkBlock dim xw wE R0 nE K a) nA wid u0 J r)
  show cellsProj dim L * (_ * _ᴴ) * (cellsProj dim L)ᴴ = _
  rw [← Matrix.mul_assoc, hfix, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hfix]

end Cells

#verify_clean comOK_rotCells
#verify_clean comOK_stageCell
#verify_clean comOK_windowCells
#verify_clean comOK_qpeRead
#verify_clean trace_blkLoop
#verify_clean satCells_list_sum
#verify_clean blkVec_cells
#verify_clean blkLoop_satCells

end FormalRV.Audit.Shared.Semiclassical
