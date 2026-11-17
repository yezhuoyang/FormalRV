import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Loop
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Lower

/-!
# A window's Hadamards and readout, as parsed with any index expressions

`Recycled/Lower.rdRead` is the readout text of the drivers that name their window wire, record
base and register width (`expWire`, `readBase`, `nA`).  A driver that writes these as expressions
has the same statements with other index expressions: for `0 ≤ i < w`, the rotations
`Rz(q, d)` for `1 ≤ d < depth + 1`, each guarded by a record, a Hadamard, the measurement of `q`
into a record and the reset.  `blkReadT gE qE recE depE wE` is that text for the guard record
`gE` (it reads `d`), the wire `qE`, the record `recE`, the depth `depE` and the width `wE`.

* `blkReadT_lower`: in any gadget table the text lowers to the shared window of stages
  (`windowCells`), each index expression evaluated with `i` (and `d`) bound.
* `windowCells_congr`: a window of stages reads its guard wires below each stage's depth only.
* `blkReadT_qpe`: with the expressions evaluated, the text lowers to `qpeRead`.
* `blkHadT_lower`: the Hadamards on the window wires lower to `hBandCom`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq toBaseCom_unrollAsc)

/-! ## The text -/

/-- The rotations of a readout stage, guarded by the records `gE`. -/
def blkRotT (gE qE depE : GExpr) : Circ :=
  .forRange "d" (.lit 1) (.add depE (.lit 1)) (.cif gE (.Rz qE (.var "d")))

/-- One readout stage: the rotations, a Hadamard, the measurement and the reset. -/
def blkStageT (gE qE recE depE : GExpr) : Circ :=
  .seq (blkRotT gE qE depE) (.seq (.H qE) (.seq (.measure qE recE) (.cif recE (.X qE))))

/-- The readout of a window of width `wE`. -/
def blkReadT (gE qE recE depE wE : GExpr) : Circ :=
  .forRange "i" (.lit 0) wE (blkStageT gE qE recE depE)

/-- The Hadamards on the `wE` window wires `qE`. -/
def blkHadT (qE wE : GExpr) : Circ := .forRange "i" (.lit 0) wE (.H qE)

/-! ## The lowering -/

section Lower

variable (genv : GadgetEnv) (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv)

/-- One guarded rotation, lowered. -/
theorem blkRot_cell_lower (gE qE : GExpr) (t : Nat) {g q : Nat}
    (hg : gE.eval (("d", 1 + t) :: env) aenv = g) (hq : qE.eval (("d", 1 + t) :: env) aenv = q) :
    (elabAt genv aenv (N + 2) (("d", 1 + t) :: env) (Circ.cif gE (.Rz qE (.var "d")))).toBaseCom
        aenv dim venv 0 =
      some (Com.meas g (Com.embedU (BaseUCom.Rz (qpeAngle t) q)) Com.cskip) := by
  show (Circ.cif (.lit (gE.eval (("d", 1 + t) :: env) aenv))
      (.Rz (.lit (qE.eval (("d", 1 + t) :: env) aenv))
        (.lit ((GExpr.var "d").eval (("d", 1 + t) :: env) aenv)))).toBaseCom aenv dim venv 0 = _
  rw [hg, hq]
  simp [Circ.toBaseCom, qpeAngle, FormalRV.Symbolic.NExpr.eval,
    FormalRV.Symbolic.ScalarEnv.get_varEnv]

/-- The guarded rotations of a stage, lowered. -/
theorem blkRotT_lower (gE qE depE : GExpr) {q D : Nat} {g : Nat → Nat}
    (hD : depE.eval env aenv = D) (hg : ∀ t, gE.eval (("d", 1 + t) :: env) aenv = g t)
    (hq : ∀ t, qE.eval (("d", 1 + t) :: env) aenv = q) :
    (elabAt genv aenv (N + 3) env (blkRotT gE qE depE)).toBaseCom aenv dim venv 0 =
      some (rotCells dim q D g qpeAngle) := by
  rw [show N + 3 = (N + 2) + 1 by rfl, blkRotT, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt genv aenv (N + 2) (("d", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.cif gE (.Rz qE (.var "d"))))
    (fun t ↦ Com.meas (g t) (Com.embedU (BaseUCom.Rz (qpeAngle t) q)) Com.cskip)
    (fun t ↦ blkRot_cell_lower genv dim N aenv env venv gE qE t (hg t) (hq t))
  rw [h]
  simp [rotCells, FormalRV.Symbolic.NExpr.eval, hD]

/-- **A readout stage lowers to the shared stage cell.** -/
theorem blkStageT_lower (gE qE recE depE : GExpr) {q k D : Nat} {g : Nat → Nat}
    (hD : depE.eval env aenv = D) (hg : ∀ t, gE.eval (("d", 1 + t) :: env) aenv = g t)
    (hqd : ∀ t, qE.eval (("d", 1 + t) :: env) aenv = q) (hq : qE.eval env aenv = q)
    (hr : recE.eval env aenv = k) :
    (elabAt genv aenv (N + 5) env (blkStageT gE qE recE depE)).toBaseCom aenv dim venv 0 =
      some (stageCell dim q k D g qpeAngle) := by
  rw [show N + 5 = (N + 1 + 3) + 1 by rfl, blkStageT, FormalRV.QParam.elab_seq]
  refine (toBaseCom_seq aenv venv 0 _ _ _ _
    (blkRotT_lower genv dim (N + 1) aenv env venv gE qE depE hD hg hqd) ?_).trans rfl
  show (Circ.seq (.H (.lit (qE.eval env aenv)))
      (Circ.seq (.measure (.lit (qE.eval env aenv)) (.lit (recE.eval env aenv)))
        (.cif (.lit (recE.eval env aenv)) (.X (.lit (qE.eval env aenv)))))).toBaseCom
      aenv dim venv 0 = _
  rw [hq, hr]
  simp [Circ.toBaseCom, writeCell, FormalRV.Symbolic.NExpr.eval]

/-- **A window's readout lowers to the shared window of stages**, stage `i` evaluated with `i`
bound. -/
theorem blkReadT_lower (gE qE recE depE wE : GExpr) {w : Nat} {q k D : Nat → Nat}
    {g : Nat → Nat → Nat} (hw : wE.eval env aenv = w)
    (hD : ∀ i, depE.eval (("i", i) :: env) aenv = D i)
    (hg : ∀ i t, gE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = g i t)
    (hqd : ∀ i t, qE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = q i)
    (hq : ∀ i, qE.eval (("i", i) :: env) aenv = q i)
    (hr : ∀ i, recE.eval (("i", i) :: env) aenv = k i) :
    (elabAt genv aenv (N + 6) env (blkReadT gE qE recE depE wE)).toBaseCom aenv dim venv 0 =
      some (windowCells dim w q k D g (fun _ ↦ qpeAngle)) := by
  rw [show N + 6 = (N + 5) + 1 by rfl, blkReadT, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun i ↦ elabAt genv aenv (N + 5) (("i", (GExpr.lit 0).eval env aenv + i) :: env)
      (blkStageT gE qE recE depE))
    (fun i ↦ stageCell dim (q i) (k i) (D i) (g i) qpeAngle)
    (fun i ↦ by
      simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.zero_add]
      exact blkStageT_lower genv dim N aenv (("i", i) :: env) venv gE qE recE depE (hD i) (hg i)
        (hqd i) (hq i) (hr i))
  rw [h]
  simp [windowCells, FormalRV.Symbolic.NExpr.eval, hw]

/-- The Hadamards on the window wires lower to the Hadamard band. -/
theorem blkHadT_lower (qE wE : GExpr) {xw w : Nat} (hw : wE.eval env aenv = w)
    (hq : ∀ i, qE.eval (("i", i) :: env) aenv = xw + i) :
    (elabAt genv aenv (N + 2) env (blkHadT qE wE)).toBaseCom aenv dim venv 0 =
      some (hBandCom dim xw w) := by
  rw [blkHadT, FormalRV.QParam.elab_forRange]
  have h := FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H aenv dim xw venv 0 w
  rw [Nat.zero_add] at h
  rw [← h]
  simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero, hw, Nat.zero_add]
  congr 2
  funext i
  rw [FormalRV.QParam.elab_H, hq i]

end Lower

/-! ## The window reads its guards below each stage's depth -/

/-- The rotations read their guard wires below the depth. -/
theorem rotCells_congr (dim q D : Nat) (wire wire' : Nat → Nat) (angle : Nat → ℝ)
    (h : ∀ t < D, wire t = wire' t) :
    rotCells dim q D wire angle = rotCells dim q D wire' angle := by
  unfold rotCells
  refine List.foldl_ext _ _ _ fun acc t ht ↦ ?_
  rw [h t (List.mem_range.mp ht)]

/-- **A window of stages reads its guard wires below each stage's depth.** -/
theorem windowCells_congr (dim n : Nat) (q k D : Nat → Nat) (wire wire' : Nat → Nat → Nat)
    (angle : Nat → Nat → ℝ) (h : ∀ i < n, ∀ t < D i, wire i t = wire' i t) :
    windowCells dim n q k D wire angle = windowCells dim n q k D wire' angle := by
  unfold windowCells
  refine List.foldl_ext _ _ _ fun acc i hi ↦ ?_
  unfold stageCell
  rw [rotCells_congr dim (q i) (D i) (wire i) (wire' i) (angle i) (h i (List.mem_range.mp hi))]

/-- **The readout text lowers to `qpeRead`**: the window wires from `xw`, the records from `R0`,
read position `p`, width `w`; the guards agree with the records just below the stage's own for
the depths the stage runs. -/
theorem blkReadT_qpe (genv : GadgetEnv) (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv)
    (gE qE recE depE wE : GExpr) {xw R0 nA p w : Nat} (hw : wE.eval env aenv = w)
    (hD : ∀ i, depE.eval (("i", i) :: env) aenv = (p + i) % nA)
    (hg : ∀ i t, t < (p + i) % nA →
      gE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = R0 + p + i - (1 + t))
    (hqd : ∀ i t, qE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = xw + i)
    (hq : ∀ i, qE.eval (("i", i) :: env) aenv = xw + i)
    (hr : ∀ i, recE.eval (("i", i) :: env) aenv = R0 + p + i) :
    (elabAt genv aenv (N + 6) env (blkReadT gE qE recE depE wE)).toBaseCom aenv dim venv 0 =
      some (qpeRead dim xw R0 nA p w) := by
  rw [blkReadT_lower genv dim N aenv env venv gE qE recE depE wE hw hD (fun i t ↦ rfl) hqd hq hr]
  unfold qpeRead
  rw [windowCells_congr dim w _ _ _ _ (fun i t ↦ R0 + p + i - (1 + t)) _
    (fun i _ t ht ↦ hg i t ht)]

#verify_clean blkRot_cell_lower
#verify_clean blkRotT_lower
#verify_clean blkStageT_lower
#verify_clean blkReadT_lower
#verify_clean blkHadT_lower
#verify_clean rotCells_congr
#verify_clean windowCells_congr
#verify_clean blkReadT_qpe

end FormalRV.Audit.Shared.Semiclassical
