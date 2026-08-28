/-
  FormalRV.PPM.Proofs.LoopSlots
  ─────────────────────────────
  **THE LEAF PINS, OFF RECORD-SLOT ZERO — what a gadget inside a `for` needs.**

  `MeasPChannel` §1/§5 pin the two `quarterRot` measurements against the compiler, but at ONE
  position: `measP2Circ`/`measP1Circ` hard-code the emitted record wire as `add mb (lit 0)` and the
  data offset as `lit 0`.  That is exactly the shape `toCircFresh` produces for a leaf compiled ON
  ITS OWN, and it is NOT the shape it produces inside a loop.

  ## ★★★ WHY THE SLOT IS AN EXPRESSION, NOT A NUMBER

  `allocCircAt`'s state is `(off, base, cm)` where `base` is a **`GExpr` slot counter**:

      | off, base, cm, .measP P dst  =>  ... let wire := GExpr.add mBase base
                                             some (measPCircAtWire ancBase off measAnc P wire,
                                                   .add base (.lit 1), (dst.idx, wire) :: cm)

  and `.prepMagic` advances it too (the reset consumes a slot — the fix of 2026-08-25).  Inside a
  `for` the counter carries the binder, so trip `k`'s slots are `mb + (base + k*width + j)`.  A pin
  written at `base = .lit 0` cannot be instantiated there; these can.

  ⚠ NOTHING HERE IS A NEW CLAIM ABOUT THE COMPILER.  Each `_at` definition is the existing one with
  `lit 0` replaced by a parameter, each pin is still `rfl` against `allocCircAt`, and the existing
  pins are recovered by instantiating at `off = .lit 0`, `base = .lit 0`.
-/
import FormalRV.PPM.Proofs.QuarterRotGadget

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.LoopSlots

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.QuarterRotGadget
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.PPM.Prog (PKind)
open FormalRV.PPM.Proofs.MeasPChannel

/-! ## §1 ★★★★★ **THE JOINT-AXIS LEAF AT AN ARBITRARY OFFSET AND SLOT** -/

/-- The joint-axis `measP` leaf, with the SOURCE record name left as a parameter.  ⚠ `idx` is the
name the source program writes (`m[0]` everywhere in this corpus); the compiled wire is chosen by
the allocator and is NOT this. -/
def measP2LeafAt (q : GExpr) (idx : GExpr) : PPMSymN :=
  .measP [ { qubit := q,      kind := PKind.z, reg := PReg.q }
         , { qubit := .lit 0, kind := PKind.z, reg := PReg.anc } ]
         { idx := idx, reg := CReg.m }

/-- `measP2Circ` with the data offset and the emitted record wire as parameters.  ⚠ THE `skip`s ARE
KEPT, for the same reason `MeasPChannel` keeps them: each stage is a `List.foldl` seeded with
`Circ.skip`, so a stage that does nothing is `.seq .skip .skip`. -/
def measP2CircAt (ab an off q rec : GExpr) : Circ :=
  .seq (.seq (.seq .skip .skip) .skip)
    (.seq (.seq (.seq .skip (.CX (.add off q) an)) (.CX (.add ab (.lit 0)) an))
      (.seq (.measure an rec)
        (.seq
          (.seq (.seq .skip (.CX (.add ab (.lit 0)) an)) (.CX (.add off q) an))
          (.seq (.seq .skip .skip) .skip))))

/-- ★★★★★ **THE PIN, AT AN ARBITRARY SLOT** — still `rfl` against the allocator, and it reports the
advanced counter and the binding the following `when` will resolve through. -/
theorem measP2LeafAt_alloc (ab mb an off base : GExpr) (cm : CMap) (q idx : GExpr) :
    allocCircAt ab mb an off base cm (measP2LeafAt q idx)
      = some (measP2CircAt ab an off q (.add mb base),
              .add base (.lit 1), (idx, GExpr.add mb base) :: cm) := rfl

/-- ★ The existing pin is the `off = 0`, `base = 0` instance. -/
theorem measP2CircAt_at_zero (ab mb an q : GExpr) :
    measP2CircAt ab an (.lit 0) q (.add mb (.lit 0)) = measP2Circ ab mb an q := rfl

/-- ★★★★ **THE LOWERING, AT AN ARBITRARY OFFSET AND SLOT.**  ⚠ `Nat.zero_add`/`Nat.add_zero`, not
`rfl`: `Nat.add` recurses on its SECOND argument, so `0 + x` does not reduce while `x + 0` does. -/
theorem measP2At_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab an off q rec : GExpr) :
    (measP2CircAt ab an off q rec).toBaseCom aenv dim env 0
      = some (measP2Com dim (off.eval env aenv + q.eval env aenv) (ab.eval env aenv)
                (an.eval env aenv) (rec.eval env aenv)) := by
  show some (measP2Com dim (0 + (off.eval env aenv + q.eval env aenv))
              (0 + (ab.eval env aenv + 0)) (0 + an.eval env aenv) (rec.eval env aenv)) = _
  simp only [Nat.zero_add, Nat.add_zero]

/-! ## §2 ★★★★★ **THE `X`-ANCILLA LEAF AT AN ARBITRARY SLOT**

★ `measP1` names only the resource ancilla, so it takes no data offset — only the record wire
moves. -/

def measP1LeafAt (idx : GExpr) : PPMSymN :=
  .measP [ { qubit := .lit 0, kind := PKind.x, reg := PReg.anc } ]
         { idx := idx, reg := CReg.m }

def measP1CircAt (ab an rec : GExpr) : Circ :=
  .seq (.seq .skip (.H (.add ab (.lit 0))))
    (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))
      (.seq (.measure an rec)
        (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))
          (.seq .skip (.H (.add ab (.lit 0)))))))

theorem measP1LeafAt_alloc (ab mb an off base : GExpr) (cm : CMap) (idx : GExpr) :
    allocCircAt ab mb an off base cm (measP1LeafAt idx)
      = some (measP1CircAt ab an (.add mb base),
              .add base (.lit 1), (idx, GExpr.add mb base) :: cm) := rfl

theorem measP1CircAt_at_zero (ab mb an : GExpr) :
    measP1CircAt ab an (.add mb (.lit 0)) = measP1Circ ab mb an := rfl

theorem measP1At_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab an rec : GExpr) :
    (measP1CircAt ab an rec).toBaseCom aenv dim env 0
      = some (measP1Com dim (ab.eval env aenv) (an.eval env aenv) (rec.eval env aenv)) := by
  show some (measP1Com dim (0 + (ab.eval env aenv + 0)) (0 + an.eval env aenv)
              (rec.eval env aenv)) = _
  simp only [Nat.zero_add, Nat.add_zero]


/-! ## §3 ★★★★★ **THE TWO FRAMES, AS CHANNELS**

★ `hGadgetComEmitted` takes its corrections abstractly, as `T` / `TX` with
`c_eval T τ = pad_u Q σz · τ · pad_u Q σz` and the `σx` twin.  §3 supplies those for the frames the
compiler ACTUALLY emits, so the H theorem can be quoted at the emitted text rather than at a
hypothesis.

⚠ NEITHER IS `rfl`.  `zGate` is `Rz q (lit 0)`, whose angle is `−π/2⁰ = −π`, and this repo's
`Rz lam = rotation 0 0 lam = diag(1, e^{i·lam})` makes that `σz` ON THE NOSE — no phase is spent
(`QuarterRotGadget.rot_zGate`).  `pauliGate .x` is `Circ.X`, which is `R π 0 π` and needs
`rotation_X` (`MeasBridge.uc_eval_X_pad`).  A frame that looked like `σz` up to a phase would break
the `control` story elsewhere, so both are pinned exactly. -/

/-- The `Z` frame on a data wire, as `frameCirc` emits it. -/
def frameZCircAt (ab off q : GExpr) : Circ :=
  frameCirc ab off [{ qubit := q, kind := PKind.z, reg := PReg.q }]

/-- The `X` frame on a data wire. -/
def frameXCircAt (ab off q : GExpr) : Circ :=
  frameCirc ab off [{ qubit := q, kind := PKind.x, reg := PReg.q }]

/-- ★ The `foldl` seed shows: a one-factor frame is `skip ; gate`, never a bare gate. -/
theorem frameZCircAt_eq (ab off q : GExpr) :
    frameZCircAt ab off q = .seq .skip (.Rz (.add off q) (.lit 0)) := rfl

theorem frameXCircAt_eq (ab off q : GExpr) :
    frameXCircAt ab off q = .seq .skip (.X (.add off q)) := rfl

noncomputable def frameZCom (dim Q : Nat) : BaseCom dim :=
  Com.useq Com.cskip (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) Q))

noncomputable def frameXCom (dim Q : Nat) : BaseCom dim :=
  Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))

theorem frameZ_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab off q : GExpr) :
    (frameZCircAt ab off q).toBaseCom aenv dim env 0
      = some (frameZCom dim (off.eval env aenv + q.eval env aenv)) := by
  show some (Com.useq Com.cskip (Com.embedU (BaseUCom.Rz _
      (0 + (off.eval env aenv + q.eval env aenv))))) = _
  simp only [Nat.zero_add]
  rfl

theorem frameX_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab off q : GExpr) :
    (frameXCircAt ab off q).toBaseCom aenv dim env 0
      = some (frameXCom dim (off.eval env aenv + q.eval env aenv)) := by
  show some (Com.useq Com.cskip (Com.embedU (BaseUCom.X
      (0 + (off.eval env aenv + q.eval env aenv))))) = _
  simp only [Nat.zero_add]
  rfl

/-- ★★★★★ **THE `Z` FRAME IS CONJUGATION BY `σz`** — exactly `hGadgetComEmitted`'s `hT`. -/
theorem frameZ_channel (dim Q : Nat) (τ : DensityMat dim) :
    c_eval (frameZCom dim Q) τ = pad_u dim Q σz * τ * pad_u dim Q σz := by
  have hzh : (pad_u dim Q σz)ᴴ = pad_u dim Q σz := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.conjTranspose_apply]
  show uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) Q : BaseUCom dim) * τ
      * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) Q : BaseUCom dim))ᴴ = _
  rw [uc_eval_Rz_pad, QuarterRotGadget.rot_zGate, hzh]

/-- ★★★★★ **THE `X` FRAME IS CONJUGATION BY `σx`** — exactly `hGadgetComEmitted`'s `hTX`. -/
theorem frameX_channel (dim Q : Nat) (τ : DensityMat dim) :
    c_eval (frameXCom dim Q) τ = pad_u dim Q σx * τ * pad_u dim Q σx := by
  have hxh : (pad_u dim Q σx)ᴴ = pad_u dim Q σx := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  show uc_eval (BaseUCom.X Q : BaseUCom dim) * τ * (uc_eval (BaseUCom.X Q : BaseUCom dim))ᴴ = _
  rw [MeasBridge.uc_eval_X_pad, hxh]

#print axioms frameZCircAt_eq
#print axioms frameXCircAt_eq
#print axioms frameZ_lower
#print axioms frameX_lower
#print axioms frameZ_channel
#print axioms frameX_channel


/-! ## §4 ★★★★★ **THE LAST TWO LEAVES — the reset and the preparation**

★ `allocCircAt`'s `.prepMagic` arm emits BOTH: a `Circ.mzInto` (the reset, consuming a fresh slot —
the fix of 2026-08-25) followed by `prepCirc`.  Together with §1–§3 that is every leaf a
`quarterRot` cell contains.

⚠ `reset_lower` restates `CircBaseComBridge.mzInto_toBaseCom` rather than importing it.  That file
sits in `Shor/ProgramAdapters/`, a lane with in-flight edits from concurrent work; both are `rfl`
against the same definition, so the restatement costs nothing and keeps this file off that
dependency. -/

/-- ★★★★ **THE EMITTED RESET IS `resetCom`.**  `mzInto q rec` measures `q` into `rec`, then reads
`rec` back to reset `q` — the exact two-`meas` shape of `MeasPChannel.resetCom`. -/
theorem reset_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a rec : GExpr) :
    (Circ.mzInto a rec).toBaseCom aenv dim env 0
      = some (resetCom dim (a.eval env aenv) (rec.eval env aenv)) := by
  show some (Com.useq
      (Com.meas (0 + a.eval env aenv)
        (Com.embedU (BaseUCom.X (rec.eval env aenv))) Com.cskip)
      (Com.meas (rec.eval env aenv)
        (Com.embedU (BaseUCom.X (0 + a.eval env aenv))) Com.cskip)) = _
  simp only [Nat.zero_add]
  rfl

/-- ★★★★ **THE EMITTED `|Y+⟩` PREPARATION IS `prepCom`.**  `prepCirc .yState = H ; sGate` and
`sGate = zGate ; sdgGate`, i.e. `H ; Rz(−π/2⁰) ; Rz(−π/2¹)` — which is `prepCom` on the nose.
★ `QuarterRotGadget.prep_gates_are_prepY` is what stops this being about a look-alike matrix: the
composite really is `S·H`. -/
theorem prep_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (w : GExpr) :
    (Circ.seq (Circ.H w) (sGate w)).toBaseCom aenv dim env 0
      = some (prepCom dim (w.eval env aenv)) := by
  show some (Com.useq (Com.embedU (BaseUCom.H (0 + w.eval env aenv)))
      (Com.useq (Com.embedU (BaseUCom.Rz _ (0 + w.eval env aenv)))
        (Com.embedU (BaseUCom.Rz _ (0 + w.eval env aenv))))) = _
  simp only [Nat.zero_add]
  rfl

/-- ★ And the allocator really does emit that pair for a `|Y+⟩` request. -/
theorem prepMagic_alloc (ab mb an off base : GExpr) (cm : CMap) (a : GExpr) :
    allocCircAt ab mb an off base cm (.prepMagic MagicSpecies.yState a)
      = some (Circ.seq (Circ.mzInto (.add ab a) (.add mb base))
                (Circ.seq (Circ.H (.add ab a)) (sGate (.add ab a))),
              .add base (.lit 1), cm) := rfl

#print axioms reset_lower
#print axioms prep_lower
#print axioms prepMagic_alloc

#print axioms measP2LeafAt_alloc
#print axioms measP2CircAt_at_zero
#print axioms measP2At_lower
#print axioms measP1LeafAt_alloc
#print axioms measP1CircAt_at_zero
#print axioms measP1At_lower

end FormalRV.PPM.Proofs.LoopSlots
