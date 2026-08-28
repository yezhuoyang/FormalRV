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
import FormalRV.PPM.Proofs.RotCompose
import FormalRV.PPM.Proofs.PrimerMz
import FormalRV.QParam.Ex1_ParallelH

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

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
open FormalRV.PPM.Proofs.QuarterRotAssembly (AvoidsWire)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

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


/-! ## §5 ★★★★★★ **A WHOLE ROTATION, ASSEMBLED — G3 at the atom**

★★★ §1–§4 pin every LEAF.  §5 chains them: `allocCircAt` threads `(off, base, cm)` left-to-right
through `.app`, so a five-statement rotation is one `rfl` against the allocator, and the three
slots it consumes come out as `base`, `base+1`, `base+2`.

⚠⚠ THE `when`s RESOLVE THROUGH THE `cmap`, AND THAT IS THE PART A HAND-WRITTEN PIN GETS WRONG.
`.prepMagic` consumes a slot but deliberately does NOT bind it (the reset's record is the
emitter's; binding it could SHADOW a real `m[k]`).  So `m[0]` resolves to the measP2 record at
`base+1` and `m[1]` to the measP1 record at `base+2` — NOT to `base` and `base+1`.  Getting that
off by one would compile, and would condition each frame on the wrong outcome.

⚠ WHAT THIS IS NOT.  `quarterRotZSym` is the rotation as the SOURCE writes it, defined here.
Connecting it to `10_DJ.qppm`'s actual parse is a separate `decide` pin, in the shape of
`PrimerMz.mzBody_is_mzP`. -/

/-- One `Z`-axis quarter rotation, as the source program writes it. -/
def quarterRotZSym (q : GExpr) : PPMSymN :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2LeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }]))
              (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }])))))

/-- The three record wires trip `base` uses: the reset's, then the two measurements'. -/
def rotRr (mb base : GExpr) : GExpr := .add mb base
def rotR0 (mb base : GExpr) : GExpr := .add mb (.add base (.lit 1))
def rotR1 (mb base : GExpr) : GExpr := .add mb (.add (.add base (.lit 1)) (.lit 1))

/-- The `Circ` the allocator emits for it. -/
def quarterRotZCirc (ab mb an off base q : GExpr) : Circ :=
  Circ.seq
    (Circ.seq (Circ.mzInto (.add ab (.lit 0)) (rotRr mb base))
              (Circ.seq (Circ.H (.add ab (.lit 0))) (sGate (.add ab (.lit 0)))))
    (Circ.seq (measP2CircAt ab an off q (rotR0 mb base))
      (Circ.seq (measP1CircAt ab an (rotR1 mb base))
        (Circ.seq (Circ.cif (rotR0 mb base) (frameZCircAt ab off q))
                  (Circ.cif (rotR1 mb base) (frameZCircAt ab off q)))))

/-- ★★★★★★ **THE ROTATION PIN** — `rfl` against the allocator, reporting the emitted circuit, the
counter advanced by THREE, and the two bindings the `when`s resolved through. -/
theorem quarterRotZSym_alloc (ab mb an off base : GExpr) (cm : CMap) (q : GExpr) :
    allocCircAt ab mb an off base cm (quarterRotZSym q)
      = some (quarterRotZCirc ab mb an off base q,
              .add (.add (.add base (.lit 1)) (.lit 1)) (.lit 1),
              (.lit 1, rotR1 mb base) :: (.lit 0, rotR0 mb base) :: cm) := rfl

/-- The `BaseCom` it lowers to — the emitter's own bracketing, kept. -/
noncomputable def quarterRotZComEmitted (dim A M Rr R0 R1 Q : Nat) : BaseCom dim :=
  Com.useq (Com.useq (resetCom dim A Rr) (prepCom dim A))
    (Com.useq (measP2Com dim Q A M R0)
      (Com.useq (measP1Com dim A M R1)
        (Com.useq (Com.meas R0 (frameZCom dim Q) Com.cskip)
                  (Com.meas R1 (frameZCom dim Q) Com.cskip))))

/-- ★ `seq` lowers componentwise when both halves do.  ⚠ `Circ.toBaseCom`'s `.seq` arm is a
`match` on BOTH results, not an `Option.bind`, so a `bind`-shaped `show` does not match it. -/
theorem seq_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (a b : Circ) (A B : BaseCom dim)
    (ha : a.toBaseCom aenv dim env 0 = some A) (hb : b.toBaseCom aenv dim env 0 = some B) :
    (Circ.seq a b).toBaseCom aenv dim env 0 = some (Com.useq A B) := by
  show (match a.toBaseCom aenv dim env 0, b.toBaseCom aenv dim env 0 with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

/-- ★ And a `when` becomes a `Com.meas` on the record wire, with `cskip` on the `0` branch. -/
theorem cif_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ)
    (B : BaseCom dim) (hb : b.toBaseCom aenv dim env 0 = some B) :
    (Circ.cif c b).toBaseCom aenv dim env 0
      = some (Com.meas (c.eval env aenv) B Com.cskip) := by
  show (match b.toBaseCom aenv dim env 0 with
        | some b' => some (Com.meas (c.eval env aenv) b' Com.cskip)
        | none    => none) = _
  rw [hb]

/-- ★★★★★ **THE LOWERING.**  Five leaves and four `seq`s — nothing but the combinators. -/
theorem quarterRotZCirc_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) :
    (quarterRotZCirc ab mb an off base q).toBaseCom aenv dim env 0
      = some (quarterRotZComEmitted dim
                (ab.eval env aenv) (an.eval env aenv)
                ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
                ((rotR1 mb base).eval env aenv)
                (off.eval env aenv + q.eval env aenv)) := by
  have hab : (GExpr.add ab (GExpr.lit 0)).eval env aenv = ab.eval env aenv := by
    show ab.eval env aenv + 0 = _
    simp
  refine seq_lower aenv env _ _ _ _ (seq_lower aenv env _ _ _ _ ?_ ?_)
    (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_
      (seq_lower aenv env _ _ _ _ ?_ ?_)))
  · rw [reset_lower, hab]
  · rw [prep_lower, hab]
  · rw [measP2At_lower]
  · rw [measP1At_lower]
  · exact cif_lower aenv env _ _ _ (frameZ_lower aenv dim env ab off q)
  · exact cif_lower aenv env _ _ _ (frameZ_lower aenv dim env ab off q)

/-- ★★★★★★ **AND IT IS `quarterRotZCom` AS A CHANNEL.**

★ THE BRACKETING DIFFERENCE COSTS NOTHING, AND THAT IS WHY THIS IS `rfl`.  The emitter's `seqAll`
right-nests while `quarterRotZCom` groups the two measurements together; but
`c_eval (Com.useq a b) ρ = c_eval b (c_eval a ρ)` reduces BOTH to the same iterated application, so
two `useq`-trees with the same LEAF ORDER are definitionally equal at `c_eval`.  Only the order
matters, and it is reset, prep, measP2, measP1, cond, cond on both sides. -/
theorem quarterRotZComEmitted_c_eval (dim A M Rr R0 R1 Q : Nat) (ρ : DensityMat dim) :
    c_eval (quarterRotZComEmitted dim A M Rr R0 R1 Q) ρ
      = c_eval (QuarterRotAssembly.quarterRotZCom dim Q A M Rr R0 R1 (frameZCom dim Q)) ρ := rfl

#print axioms quarterRotZSym_alloc
#print axioms quarterRotZCirc_lower
#print axioms quarterRotZComEmitted_c_eval


/-! ## §6 ★★★★★ **THE `X`-AXIS LEAF, AT AN ARBITRARY SLOT**

★ `measPCircAtWire` handles an `X` factor with a basis change: `toZBasis .x = H w` before the
ladder and `fromZBasis .x = H w` after.  So the emitted circuit is §1's with the two `skip`
basis-change slots filled — and the `skip`s AROUND those `H`s stay, because the stage is still a
`foldl` seeded with `skip`. -/

def measP2XLeafAt (q : GExpr) (idx : GExpr) : PPMSymN :=
  .measP [ { qubit := q,      kind := PKind.x, reg := PReg.q }
         , { qubit := .lit 0, kind := PKind.z, reg := PReg.anc } ]
         { idx := idx, reg := CReg.m }

def measP2XCircAt (ab an off q rec : GExpr) : Circ :=
  .seq (.seq (.seq .skip (.H (.add off q))) .skip)
    (.seq (.seq (.seq .skip (.CX (.add off q) an)) (.CX (.add ab (.lit 0)) an))
      (.seq (.measure an rec)
        (.seq
          (.seq (.seq .skip (.CX (.add ab (.lit 0)) an)) (.CX (.add off q) an))
          (.seq (.seq .skip (.H (.add off q))) .skip))))

theorem measP2XLeafAt_alloc (ab mb an off base : GExpr) (cm : CMap) (q idx : GExpr) :
    allocCircAt ab mb an off base cm (measP2XLeafAt q idx)
      = some (measP2XCircAt ab an off q (.add mb base),
              .add base (.lit 1), (idx, GExpr.add mb base) :: cm) := rfl

theorem measP2XAt_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab an off q rec : GExpr) :
    (measP2XCircAt ab an off q rec).toBaseCom aenv dim env 0
      = some (XAxisCom.measP2XCom dim (off.eval env aenv + q.eval env aenv) (ab.eval env aenv)
                (an.eval env aenv) (rec.eval env aenv)) := by
  show some (XAxisCom.measP2XCom dim (0 + (off.eval env aenv + q.eval env aenv))
              (0 + (ab.eval env aenv + 0)) (0 + an.eval env aenv) (rec.eval env aenv)) = _
  simp only [Nat.zero_add, Nat.add_zero]

#print axioms measP2XLeafAt_alloc
#print axioms measP2XAt_lower


/-! ## §7 ★★★★★★ **THE `X` ROTATION, ASSEMBLED**

★ Same five statements as §5 with two changes the artifact actually makes: the measured axis is
`X q[i]` (so `measP2XLeafAt`), and both frames are `frame X q[i]`.  It lands on
`RotCompose.quarterRotXComEmitted` — the form §10 there proved equal to the defined conjugate — so
nothing on this rotation is a stand-in either. -/

def quarterRotXSym (q : GExpr) : PPMSymN :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2XLeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }]))
              (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }])))))

def quarterRotXCirc (ab mb an off base q : GExpr) : Circ :=
  Circ.seq
    (Circ.seq (Circ.mzInto (.add ab (.lit 0)) (rotRr mb base))
              (Circ.seq (Circ.H (.add ab (.lit 0))) (sGate (.add ab (.lit 0)))))
    (Circ.seq (measP2XCircAt ab an off q (rotR0 mb base))
      (Circ.seq (measP1CircAt ab an (rotR1 mb base))
        (Circ.seq (Circ.cif (rotR0 mb base) (frameXCircAt ab off q))
                  (Circ.cif (rotR1 mb base) (frameXCircAt ab off q)))))

theorem quarterRotXSym_alloc (ab mb an off base : GExpr) (cm : CMap) (q : GExpr) :
    allocCircAt ab mb an off base cm (quarterRotXSym q)
      = some (quarterRotXCirc ab mb an off base q,
              .add (.add (.add base (.lit 1)) (.lit 1)) (.lit 1),
              (.lit 1, rotR1 mb base) :: (.lit 0, rotR0 mb base) :: cm) := rfl

noncomputable def quarterRotXComFlat (dim A M Rr R0 R1 Q : Nat) : BaseCom dim :=
  Com.useq (Com.useq (resetCom dim A Rr) (prepCom dim A))
    (Com.useq (XAxisCom.measP2XCom dim Q A M R0)
      (Com.useq (measP1Com dim A M R1)
        (Com.useq (Com.meas R0 (frameXCom dim Q) Com.cskip)
                  (Com.meas R1 (frameXCom dim Q) Com.cskip))))

theorem quarterRotXCirc_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) :
    (quarterRotXCirc ab mb an off base q).toBaseCom aenv dim env 0
      = some (quarterRotXComFlat dim
                (ab.eval env aenv) (an.eval env aenv)
                ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
                ((rotR1 mb base).eval env aenv)
                (off.eval env aenv + q.eval env aenv)) := by
  have hab : (GExpr.add ab (GExpr.lit 0)).eval env aenv = ab.eval env aenv := by
    show ab.eval env aenv + 0 = _
    simp
  refine seq_lower aenv env _ _ _ _ (seq_lower aenv env _ _ _ _ ?_ ?_)
    (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_
      (seq_lower aenv env _ _ _ _ ?_ ?_)))
  · rw [reset_lower, hab]
  · rw [prep_lower, hab]
  · rw [measP2XAt_lower]
  · rw [measP1At_lower]
  · exact cif_lower aenv env _ _ _ (frameX_lower aenv dim env ab off q)
  · exact cif_lower aenv env _ _ _ (frameX_lower aenv dim env ab off q)

/-- ★★★★★ **AND IT IS `quarterRotXComEmitted` AS A CHANNEL** — the form `RotCompose` §10 proved
equal to the defined conjugate `H ; Zrot ; H`. -/
theorem quarterRotXComFlat_c_eval (dim A M Rr R0 R1 Q : Nat) (ρ : DensityMat dim) :
    c_eval (quarterRotXComFlat dim A M Rr R0 R1 Q) ρ
      = c_eval (RotCompose.quarterRotXComEmitted dim Q A M Rr R0 R1 (frameXCom dim Q)) ρ := rfl

#print axioms quarterRotXSym_alloc
#print axioms quarterRotXCirc_lower
#print axioms quarterRotXComFlat_c_eval


/-! ## §8 ★★★★★★ **THE WHOLE CELL — `10_DJ.qppm`'s loop body, as a channel**

★★★ Three rotations, `Z ; X ; Z`, sharing `anc[0]` and the parity ancilla, with a fresh record
triple each.  The allocator threads the slot counter through all three, so trip `base` consumes
slots `base … base+8` — the nine `mWidth` reports.

⚠ THE `cmap` SHADOWS, AND THAT IS WHAT MAKES THE THIRD ROTATION READ ITS OWN OUTCOMES.  Every
rotation writes the SAME source names `m[0]`, `m[1]`; `cm.find?` returns the FIRST match and each
rotation PREPENDS, so `when m[0]` in rotation 3 resolves to rotation 3's record, not rotation 1's.
The pin is `rfl` against `allocCircAt`, so this is checked rather than reasoned about. -/

/-- The slot counter after one rotation — three sites, as the allocator writes it. -/
def slotAdd3 (base : GExpr) : GExpr := .add (.add (.add base (.lit 1)) (.lit 1)) (.lit 1)

/-- The two bindings one rotation leaves in the `cmap`. -/
def rotBinds (mb base : GExpr) (cm : CMap) : CMap :=
  (.lit 1, rotR1 mb base) :: (.lit 0, rotR0 mb base) :: cm

/-- `10_DJ.qppm`'s loop body, as the source writes it. -/
def hCellSym (q : GExpr) : PPMSymN :=
  .app (quarterRotZSym q) (.app (quarterRotXSym q) (quarterRotZSym q))

def hCellCirc (ab mb an off base q : GExpr) : Circ :=
  Circ.seq (quarterRotZCirc ab mb an off base q)
    (Circ.seq (quarterRotXCirc ab mb an off (slotAdd3 base) q)
              (quarterRotZCirc ab mb an off (slotAdd3 (slotAdd3 base)) q))

/-- ★★★★★★ **THE CELL PIN** — nine slots consumed, six bindings left, `rfl`. -/
theorem hCellSym_alloc (ab mb an off base : GExpr) (cm : CMap) (q : GExpr) :
    allocCircAt ab mb an off base cm (hCellSym q)
      = some (hCellCirc ab mb an off base q,
              slotAdd3 (slotAdd3 (slotAdd3 base)),
              rotBinds mb (slotAdd3 (slotAdd3 base))
                (rotBinds mb (slotAdd3 base) (rotBinds mb base cm))) := rfl

theorem hCellCirc_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) :
    (hCellCirc ab mb an off base q).toBaseCom aenv dim env 0
      = some (Com.useq
          (quarterRotZComEmitted dim (ab.eval env aenv) (an.eval env aenv)
            ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
            ((rotR1 mb base).eval env aenv) (off.eval env aenv + q.eval env aenv))
          (Com.useq
            (quarterRotXComFlat dim (ab.eval env aenv) (an.eval env aenv)
              ((rotRr mb (slotAdd3 base)).eval env aenv)
              ((rotR0 mb (slotAdd3 base)).eval env aenv)
              ((rotR1 mb (slotAdd3 base)).eval env aenv)
              (off.eval env aenv + q.eval env aenv))
            (quarterRotZComEmitted dim (ab.eval env aenv) (an.eval env aenv)
              ((rotRr mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              ((rotR0 mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              ((rotR1 mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              (off.eval env aenv + q.eval env aenv)))) :=
  seq_lower aenv env _ _ _ _ (quarterRotZCirc_lower aenv dim env ab mb an off base q)
    (seq_lower aenv env _ _ _ _ (quarterRotXCirc_lower aenv dim env ab mb an off (slotAdd3 base) q)
      (quarterRotZCirc_lower aenv dim env ab mb an off (slotAdd3 (slotAdd3 base)) q))

/-- ★ Re-bracketing three commands, and swapping each for a channel-equal one, ABSTRACTLY.

⚠⚠ THIS LEMMA EXISTS BECAUSE THE DIRECT `rfl` DOES NOT FIT IN THE KERNEL.  Stating the cell
identity as one `rfl` over the fully-applied 18-leaf tree gave "maximum recursion depth" and then
"(kernel) excessive memory consumption" — the same failure mode as `RotCompose` §21b, one layer up.
Over ABSTRACT `A B C` the very same facts are two `show`s and a `rw`, and the cell identity becomes
one application.  Depth is what costs; keep the goal shallow. -/
theorem useq3_congr {dim : Nat} (A A' B B' C C' : BaseCom dim)
    (hA : ∀ ρ : DensityMat dim, c_eval A ρ = c_eval A' ρ)
    (hB : ∀ ρ : DensityMat dim, c_eval B ρ = c_eval B' ρ)
    (hC : ∀ ρ : DensityMat dim, c_eval C ρ = c_eval C' ρ) (ρ : DensityMat dim) :
    c_eval (Com.useq A (Com.useq B C)) ρ = c_eval (Com.useq (Com.useq A' B') C') ρ := by
  show c_eval C (c_eval B (c_eval A ρ)) = c_eval C' (c_eval B' (c_eval A' ρ))
  rw [hA, hB, hC]

/-- ★★★★★★ **AND THE EMITTED CELL IS `hGadgetComEmitted`.**

★ The emitter right-nests the three rotations while `hGadgetComEmitted` groups the first two; but
`c_eval` collapses both to the same iterated application, so only the LEAF ORDER matters — eighteen
leaves, rotation by rotation — and it agrees.

⇒ chaining this with `RotCompose.hGadgetComEmitted_is_H` gives: the source text of `10_DJ.qppm`'s
loop body, compiled by `toCircFresh` and lowered to a `BaseCom`, is `H` on the data wire once the
records and ancillas are forgotten. -/
theorem hCellCom_is_hGadget (dim A M Q Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (ρ : DensityMat dim) :
    c_eval (Com.useq (quarterRotZComEmitted dim A M Rr0 Ra0 Rb0 Q)
        (Com.useq (quarterRotXComFlat dim A M Rr1 Ra1 Rb1 Q)
                  (quarterRotZComEmitted dim A M Rr2 Ra2 Rb2 Q))) ρ
      = c_eval (RotCompose.hGadgetComEmitted dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2
          (frameZCom dim Q) (frameXCom dim Q)) ρ :=
  useq3_congr _ _ _ _ _ _
    (quarterRotZComEmitted_c_eval dim A M Rr0 Ra0 Rb0 Q)
    (quarterRotXComFlat_c_eval dim A M Rr1 Ra1 Rb1 Q)
    (quarterRotZComEmitted_c_eval dim A M Rr2 Ra2 Rb2 Q) ρ


/-! ## §9 ★★★★★★ **AND IT IS `10_DJ.qppm`'s OWN LOOP BODY**

⚠⚠⚠ THIS IS THE STEP THAT MAKES EVERYTHING ABOVE A THEOREM ABOUT THE FILE.  §5–§8 are about
`hCellSym`, which I wrote.  A faithful-looking transcription that differed from the parse in ONE
factor would satisfy all of them and prove nothing about the artifact — which is exactly the trap
`PrimerMz.mzBody_is_mzP` exists to close for `mz`, and the reason that pin is `decide` and never a
transcription checked by eye. -/

/-- The body of the FIRST `for` in a program. -/
def firstLoopBody : PPMSymN → Option PPMSymN
  | .forRange _ _ _ b => some b
  | .app a b          => match firstLoopBody a with
                         | some r => some r
                         | none   => firstLoopBody b
  | _                 => none

/-- ★ One `Z` rotation's five statements, with the REST OF THE CHAIN as a continuation.
⚠ Continuation-passing, because the parser emits ONE FLAT right-nested `.app` chain for the whole
body — it does NOT group by rotation.  See `dj_loop_body_is_hCellSymFlat`. -/
def rotZCont (q : GExpr) (k : PPMSymN) : PPMSymN :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2LeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }]))
          (.app (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }]))
                k))))

/-- One `X` rotation's five statements, likewise. -/
def rotXCont (q : GExpr) (k : PPMSymN) : PPMSymN :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2XLeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }]))
          (.app (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }]))
                k))))

/-- ★★★★★★ **`10_DJ.qppm`'s LOOP BODY, AS THE PARSER BUILDS IT** — one flat chain, `Z ; X ; Z`.
★ The last rotation needs no continuation, so it IS `quarterRotZSym`. -/
def hCellSymFlat (q : GExpr) : PPMSymN := rotZCont q (rotXCont q (quarterRotZSym q))

/-- ★★★★★★ **AND IT IS THE FILE'S OWN LOOP BODY.**  `decide`, against the parse. -/
theorem dj_loop_body_is_hCellSymFlat :
    firstLoopBody PrimerMz.djQppm.prog = some (hCellSymFlat (.var "i")) := by decide

#print axioms firstLoopBody
#print axioms dj_loop_body_is_hCellSymFlat


/-! ## §10 ★★★★★★ **THE FLAT CELL, FOLDED — closing the gap `decide` opened**

★★★ §9 showed the file's body is `hCellSymFlat`, a FLAT chain, while §5–§8's assembly is about the
rotation-GROUPED term.  They have the same leaf order, so their channels agree — §10 writes that
out, and the whole argument is four `rfl`s over ABSTRACT commands plus one congruence.

★ Nothing here needs to know what a rotation IS.  `rotFold` says: a flat run of six commands
(reset, prep, measP2, measP1, cond, cond) followed by a tail is the same channel as that run
GROUPED as `quarterRotZCom` and then the tail.  Seven variables, one `rfl`. -/

/-- ★ Folding one rotation out of a flat chain — the grouping `quarterRotZCom` uses. -/
theorem rotFold {dim : Nat} (r p m2 m1 c0 c1 rest : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq (Com.useq r p)
        (Com.useq m2 (Com.useq m1 (Com.useq c0 (Com.useq c1 rest))))) ρ
      = c_eval (Com.useq
          (Com.useq r (Com.useq p (Com.useq (Com.useq m2 m1) (Com.useq c0 c1)))) rest) ρ := rfl

/-- ★ The last rotation has no tail. -/
theorem rotFoldEnd {dim : Nat} (r p m2 m1 c0 c1 : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq (Com.useq r p) (Com.useq m2 (Com.useq m1 (Com.useq c0 c1)))) ρ
      = c_eval (Com.useq r (Com.useq p (Com.useq (Com.useq m2 m1) (Com.useq c0 c1)))) ρ := rfl

/-- ★ Rewriting under a prefix: the tail is applied to the prefix's output. -/
theorem useq_congr_right {dim : Nat} (A B B' : BaseCom dim)
    (h : ∀ σ : DensityMat dim, c_eval B σ = c_eval B' σ) (ρ : DensityMat dim) :
    c_eval (Com.useq A B) ρ = c_eval (Com.useq A B') ρ := by
  show c_eval B (c_eval A ρ) = c_eval B' (c_eval A ρ)
  rw [h]

/-- ★ And re-bracketing the three folded rotations into `hGadgetComEmitted`'s shape. -/
theorem useq_assoc_left {dim : Nat} (a b c : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq a (Com.useq b c)) ρ = c_eval (Com.useq (Com.useq a b) c) ρ := rfl

/-- One rotation's five statements as a flat `Circ`, with the tail as a continuation. -/
def rotZCircCont (ab mb an off base q : GExpr) (k : Circ) : Circ :=
  Circ.seq (Circ.seq (Circ.mzInto (.add ab (.lit 0)) (rotRr mb base))
                     (Circ.seq (Circ.H (.add ab (.lit 0))) (sGate (.add ab (.lit 0)))))
    (Circ.seq (measP2CircAt ab an off q (rotR0 mb base))
      (Circ.seq (measP1CircAt ab an (rotR1 mb base))
        (Circ.seq (Circ.cif (rotR0 mb base) (frameZCircAt ab off q))
          (Circ.seq (Circ.cif (rotR1 mb base) (frameZCircAt ab off q)) k))))

def rotXCircCont (ab mb an off base q : GExpr) (k : Circ) : Circ :=
  Circ.seq (Circ.seq (Circ.mzInto (.add ab (.lit 0)) (rotRr mb base))
                     (Circ.seq (Circ.H (.add ab (.lit 0))) (sGate (.add ab (.lit 0)))))
    (Circ.seq (measP2XCircAt ab an off q (rotR0 mb base))
      (Circ.seq (measP1CircAt ab an (rotR1 mb base))
        (Circ.seq (Circ.cif (rotR0 mb base) (frameXCircAt ab off q))
          (Circ.seq (Circ.cif (rotR1 mb base) (frameXCircAt ab off q)) k))))

/-- The flat cell's circuit — what the allocator emits for `hCellSymFlat`. -/
def hCellCircFlat (ab mb an off base q : GExpr) : Circ :=
  rotZCircCont ab mb an off base q
    (rotXCircCont ab mb an off (slotAdd3 base) q
      (quarterRotZCirc ab mb an off (slotAdd3 (slotAdd3 base)) q))

/-- ★★★★★★ **THE FLAT CELL PIN** — nine slots, six bindings, `rfl` against the allocator. -/
theorem hCellSymFlat_alloc (ab mb an off base : GExpr) (cm : CMap) (q : GExpr) :
    allocCircAt ab mb an off base cm (hCellSymFlat q)
      = some (hCellCircFlat ab mb an off base q,
              slotAdd3 (slotAdd3 (slotAdd3 base)),
              rotBinds mb (slotAdd3 (slotAdd3 base))
                (rotBinds mb (slotAdd3 base) (rotBinds mb base cm))) := rfl

#print axioms rotFold
#print axioms useq_congr_right
#print axioms hCellSymFlat_alloc


/-! ## §11 ★★★★★★ **THE FLAT CELL LOWERS, AND FOLDS INTO `hGadgetComEmitted`** -/

/-- One `Z` rotation's `BaseCom`, flat, with the tail. -/
noncomputable def rotZComFlat (dim A M Rr R0 R1 Q : Nat) (K : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (resetCom dim A Rr) (prepCom dim A))
    (Com.useq (measP2Com dim Q A M R0)
      (Com.useq (measP1Com dim A M R1)
        (Com.useq (Com.meas R0 (frameZCom dim Q) Com.cskip)
          (Com.useq (Com.meas R1 (frameZCom dim Q) Com.cskip) K))))

noncomputable def rotXComFlat (dim A M Rr R0 R1 Q : Nat) (K : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (resetCom dim A Rr) (prepCom dim A))
    (Com.useq (XAxisCom.measP2XCom dim Q A M R0)
      (Com.useq (measP1Com dim A M R1)
        (Com.useq (Com.meas R0 (frameXCom dim Q) Com.cskip)
          (Com.useq (Com.meas R1 (frameXCom dim Q) Com.cskip) K))))

theorem rotZCircCont_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) (k : Circ) (K : BaseCom dim)
    (hk : k.toBaseCom aenv dim env 0 = some K) :
    (rotZCircCont ab mb an off base q k).toBaseCom aenv dim env 0
      = some (rotZComFlat dim (ab.eval env aenv) (an.eval env aenv)
                ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
                ((rotR1 mb base).eval env aenv) (off.eval env aenv + q.eval env aenv) K) := by
  have hab : (GExpr.add ab (GExpr.lit 0)).eval env aenv = ab.eval env aenv := by
    show ab.eval env aenv + 0 = _
    simp
  refine seq_lower aenv env _ _ _ _ (seq_lower aenv env _ _ _ _ ?_ ?_)
    (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_
      (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_ hk))))
  · rw [reset_lower, hab]
  · rw [prep_lower, hab]
  · rw [measP2At_lower]
  · rw [measP1At_lower]
  · exact cif_lower aenv env _ _ _ (frameZ_lower aenv dim env ab off q)
  · exact cif_lower aenv env _ _ _ (frameZ_lower aenv dim env ab off q)

theorem rotXCircCont_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) (k : Circ) (K : BaseCom dim)
    (hk : k.toBaseCom aenv dim env 0 = some K) :
    (rotXCircCont ab mb an off base q k).toBaseCom aenv dim env 0
      = some (rotXComFlat dim (ab.eval env aenv) (an.eval env aenv)
                ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
                ((rotR1 mb base).eval env aenv) (off.eval env aenv + q.eval env aenv) K) := by
  have hab : (GExpr.add ab (GExpr.lit 0)).eval env aenv = ab.eval env aenv := by
    show ab.eval env aenv + 0 = _
    simp
  refine seq_lower aenv env _ _ _ _ (seq_lower aenv env _ _ _ _ ?_ ?_)
    (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_
      (seq_lower aenv env _ _ _ _ ?_ (seq_lower aenv env _ _ _ _ ?_ hk))))
  · rw [reset_lower, hab]
  · rw [prep_lower, hab]
  · rw [measP2XAt_lower]
  · rw [measP1At_lower]
  · exact cif_lower aenv env _ _ _ (frameX_lower aenv dim env ab off q)
  · exact cif_lower aenv env _ _ _ (frameX_lower aenv dim env ab off q)

/-- ★★★★★ **THE FLAT CELL'S LOWERING.** -/
theorem hCellCircFlat_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb an off base q : GExpr) :
    (hCellCircFlat ab mb an off base q).toBaseCom aenv dim env 0
      = some (rotZComFlat dim (ab.eval env aenv) (an.eval env aenv)
          ((rotRr mb base).eval env aenv) ((rotR0 mb base).eval env aenv)
          ((rotR1 mb base).eval env aenv) (off.eval env aenv + q.eval env aenv)
          (rotXComFlat dim (ab.eval env aenv) (an.eval env aenv)
            ((rotRr mb (slotAdd3 base)).eval env aenv)
            ((rotR0 mb (slotAdd3 base)).eval env aenv)
            ((rotR1 mb (slotAdd3 base)).eval env aenv)
            (off.eval env aenv + q.eval env aenv)
            (quarterRotZComEmitted dim (ab.eval env aenv) (an.eval env aenv)
              ((rotRr mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              ((rotR0 mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              ((rotR1 mb (slotAdd3 (slotAdd3 base))).eval env aenv)
              (off.eval env aenv + q.eval env aenv)))) :=
  rotZCircCont_lower aenv dim env ab mb an off base q _ _
    (rotXCircCont_lower aenv dim env ab mb an off (slotAdd3 base) q _ _
      (quarterRotZCirc_lower aenv dim env ab mb an off (slotAdd3 (slotAdd3 base)) q))

/-- ★★★★★★ **AND THE FLAT CELL IS `hGadgetComEmitted` AS A CHANNEL.**

★ Three folds and one re-bracketing, every step over ABSTRACT commands.  This is the step §9's
`decide` showed was missing: the file's body is FLAT, the H theorem wants it GROUPED, and the two
agree because `c_eval` only sees the leaf order. -/
theorem hCellComFlat_is_hGadget (dim A M Q Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (ρ : DensityMat dim) :
    c_eval (rotZComFlat dim A M Rr0 Ra0 Rb0 Q
        (rotXComFlat dim A M Rr1 Ra1 Rb1 Q
          (quarterRotZComEmitted dim A M Rr2 Ra2 Rb2 Q))) ρ
      = c_eval (RotCompose.hGadgetComEmitted dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2
          (frameZCom dim Q) (frameXCom dim Q)) ρ := by
  -- ⚠ `rw [rotFold]` does NOT fire: `rotZComFlat` is a `def`, so the flat shape is not
  --   syntactically present.  Applying the lemma and letting UNIFICATION unfold it does work.
  have hinner : ∀ σ : DensityMat dim,
      c_eval (rotXComFlat dim A M Rr1 Ra1 Rb1 Q
                (quarterRotZComEmitted dim A M Rr2 Ra2 Rb2 Q)) σ
        = c_eval (Com.useq
            (RotCompose.quarterRotXComEmitted dim Q A M Rr1 Ra1 Rb1 (frameXCom dim Q))
            (QuarterRotAssembly.quarterRotZCom dim Q A M Rr2 Ra2 Rb2 (frameZCom dim Q))) σ :=
    fun σ => (rotFold _ _ _ _ _ _ _ σ).trans
      (useq_congr_right _ _ _ (quarterRotZComEmitted_c_eval dim A M Rr2 Ra2 Rb2 Q) σ)
  exact ((rotFold _ _ _ _ _ _ _ ρ).trans
    (useq_congr_right _ _ _ hinner ρ)).trans (useq_assoc_left _ _ _ ρ)

#print axioms rotZCircCont_lower
#print axioms hCellCircFlat_lower
#print axioms hCellComFlat_is_hGadget


/-! ## §12 ★★★★★★ **THE `nparH` GADGET ITSELF** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **`10_DJ.qppm`'s `nparH` GADGET IS A `for` OVER THE CELL, ON `q[base+i]`.**
⚠ THE FIFTEEN-STATEMENT BODY IS TOO BIG FOR THE DEFAULT BUDGET — `decide` and `rfl` both time out
at 200k heartbeats walking `find?` over twelve gadgets.  The pin is real; only the budget was
wrong. -/
theorem dj_nparH_body :
    (PrimerMz.djQppm.gadgets.find? (fun g => g.name == "nparH")).map (fun g => g.body)
      = some (.forRange "i" (.lit 0) (.var "n")
                (hCellSymFlat (.add (.var "base") (.var "i")))) := rfl

set_option maxHeartbeats 1000000 in
/-- ★ Nine record slots per trip.  ⚠ NOT `mWidth … = .lit 9`: `mWidth`'s `.app` arm builds
`.add (mWidth a) (mWidth b)`, so the width is a symbolic TREE of `.lit 1`s, equal to 9 only after
evaluation.  Stating it as a term equality is false; stating it at `eval` is `rfl`. -/
theorem hCellSymFlat_width (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (mWidth (hCellSymFlat q)).eval env aenv = 9 := rfl

/-! ## §13 ★★★★★★ **THE LOOP LIFT**

★ `allocCircAt`'s `.forRange` arm compiles the body ONCE, at slot `base + (v − lo)·mWidth` — the
slot index is an EXPRESSION IN THE BINDER, which is exactly why §1–§4's pins had to be
slot-parametric.  Here that pays: the body's pin instantiates at the loop's own slot expression. -/

/-- The slot the body is compiled at, on trip `i`. -/
def loopSlot (base q : GExpr) : GExpr :=
  .add base (.mul (.sub (.var "i") (.lit 0)) (mWidth (hCellSymFlat q)))

theorem nparH_alloc (ab mb an off base : GExpr) (cm : CMap) (q : GExpr) :
    allocCircAt ab mb an off base cm
        (.forRange "i" (.lit 0) (.var "n") (hCellSymFlat q))
      = some (Circ.forRange "i" (.lit 0) (.var "n")
                (hCellCircFlat ab mb an off (loopSlot base q) q),
              .add base (.mul (.sub (.var "n") (.lit 0)) (mWidth (hCellSymFlat q))), cm) := rfl

/-- ★★★★★ **A `foldl` THROUGH `Option` IS `chainCom`, WHEN EVERY TRIP LOWERS.** -/
theorem foldl_option_chain {dim : Nat} (f : Nat → Option (BaseCom dim))
    (cell : Nat → BaseCom dim) (hf : ∀ k, f k = some (cell k)) :
    ∀ (L : List Nat) (acc : BaseCom dim),
      L.foldl (fun a k => match a, f k with
                          | some x, some y => some (Com.useq x y)
                          | _, _ => none) (some acc)
        = some (L.foldl (fun a k => Com.useq a (cell k)) acc)
    := by
  intro L
  induction L with
  | nil => intro acc; rfl
  | cons k t ih =>
      intro acc
      simp only [List.foldl_cons, hf k]
      exact ih (Com.useq acc (cell k))

/-- ★★★★★★ **THE LOOP LOWERS TO `chainCom`** — the shape `RotCompose.chain_forgets` consumes. -/
theorem forRange_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (v : String)
    (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hb : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) 0 = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env 0
      = some (RotCompose.chainCom dim cell
                (List.range (hi.eval env aenv - lo.eval env aenv))) :=
  foldl_option_chain _ cell hb _ Com.cskip

#print axioms dj_nparH_body
#print axioms hCellSymFlat_width
#print axioms nparH_alloc
#print axioms forRange_lower


/-! ## §14 ★★★★★ **THE CHAIN'S PRODUCT IS THE BAND MATRIX**

★ `chainU` folds `U k * a` (later on the left) and `Ex1.bandMat` recurses
`k+1 ↦ pad_u (base+k) H * bandMat k`.  Same recursion, so the two agree by induction — and that is
what lets the loop's channel be handed to `specTriple_of_hband`'s mathematics, which is stated
about `bandMat`. -/

theorem chainU_eq_bandMat (dim base : Nat) :
    ∀ n : Nat,
      RotCompose.chainU dim (fun k => pad_u dim (base + k) hMatrix) (List.range n)
        = FormalRV.QParam.Ex1.bandMat dim base n
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, RotCompose.chainU_snoc, chainU_eq_bandMat dim base n]
      rfl

#print axioms chainU_eq_bandMat


/-! ## §15 ★★★★★ **THE `hperm` OBLIGATION, GENERICALLY**

★ `RotCompose.chain_forgets` asks, for every trip `k`, that the whole junk set SPLIT as
`S k ++ Rest`.  With one trip's records per `k` that is a statement about pulling one block out of
a `flatMap` — pure list surgery, and worth doing once rather than at each call site.

⚠ THE SHARED ANCILLA IS WHY THIS IS NOT JUST `flatMap`.  Every trip's own set contains `A`, but the
composite must contain it ONCE (`RotCompose` §8: the junk set is constant across the induction and
needs `A` only once, each `Rest_k` then having none).  So the pivot lemma is applied to the RECORDS
and `A` is carried alongside. -/

/-- ★ Pull one block out of a `flatMap`: whatever `L` is, an element `k` of it contributes a
contiguous `f k` that can be brought to the front. -/
theorem flatMap_perm_pivot {α β : Type} (f : α → List β) (L : List α) (k : α) (hk : k ∈ L) :
    ∃ Rest : List β, (L.flatMap f).Perm (f k ++ Rest) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hk
  refine ⟨s.flatMap f ++ t.flatMap f, ?_⟩
  simp only [List.flatMap_append, List.flatMap_cons]
  -- ⚠ the `~` notation for `List.Perm` is scoped and NOT in scope here; use the combinators.
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

/-- ★★★★★ **AND WITH THE SHARED ANCILLA CARRIED.**  This is exactly `chain_forgets`'s `hperm`,
for a junk set built as "every trip's records, then `A` once". -/
theorem flatMap_perm_pivot_with_ancilla {α : Type} (R : α → List Nat) (L : List α) (A : Nat)
    (k : α) (hk : k ∈ L) :
    ∃ Rest : List Nat, (L.flatMap R ++ [A]).Perm ((R k ++ [A]) ++ Rest) := by
  obtain ⟨Rest, hRest⟩ := flatMap_perm_pivot R L k hk
  refine ⟨Rest, (hRest.append_right [A]).trans ?_⟩
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

#print axioms flatMap_perm_pivot
#print axioms flatMap_perm_pivot_with_ancilla


/-! ## §16 ★★★★★★ **THE LAYOUT, AND WHY THE RESERVED BAND IS WHAT MAKES THE WIRES DISTINCT**

★★★ The artifact now says `base + 10*n + 2 ≤ dim`.  §16 spends that: place the parity ancilla at
`base+n`, the resource ancilla at `base+n+1`, and the record band from `base+n+2`, nine slots per
trip.  Every distinctness `RotWires` asks for is then ARITHMETIC — `omega`, from `k < n` alone.

⚠ THIS IS THE STEP THAT WOULD HAVE BEEN IMPOSSIBLE BEFORE THE RESERVATION.  With the old
`requires base + n ≤ dim` there is no room for `anW`, let alone `9n` records, so `hM : M < dim`
is unprovable and every one of these bundles is empty.  That is the `mz` vacuity, one layer up. -/

/-- The parity ancilla — first wire above the data band. -/
def anW (base n : Nat) : Nat := base + n
/-- The resource ancilla. -/
def abW (base n : Nat) : Nat := base + n + 1
/-- The record band's base. -/
def mbW (base n : Nat) : Nat := base + n + 2
/-- Trip `k`'s `j`-th record slot — nine per trip, exactly `mWidth`. -/
def recW (base n k j : Nat) : Nat := mbW base n + 9 * k + j

/-- ★★★★★ **TRIP `k`'s ROTATION `r` HAS SIX DISTINCT, IN-RANGE WIRES.**  Every field by `omega`. -/
theorem rotWires_at_trip (dim base n k r : Nat)
    (hk : k < n) (hr : r < 3) (hfit : base + 10 * n + 2 ≤ dim) :
    RotCompose.RotWires dim (base + k) (abW base n) (anW base n)
      (recW base n k (3 * r)) (recW base n k (3 * r + 1)) (recW base n k (3 * r + 2)) := by
  -- ⚠ `unfold` FAILS here: unfolding `recW` already brings `mbW` in, so the later `unfold mbW`
  --   finds nothing and errors.  `simp only` is idempotent and does not.
  simp only [anW, abW, mbW, recW]
  constructor <;> omega

/-- ★ And rotation `r` of trip `k` is disjoint from rotation `r'` of trip `k'` whenever the two
differ — which is what the `AvoidsRot` bundles and `chain_forgets`'s cross-trip facts need. -/
theorem recW_ne (base n k j k' j' : Nat) (hj : j < 9) (hj' : j' < 9)
    (h : k ≠ k' ∨ j ≠ j') : recW base n k j ≠ recW base n k' j' := by
  unfold recW mbW
  rcases h with h | h <;> omega

/-- ★ A record wire is never the data wire, the resource ancilla, or the parity ancilla. -/
theorem recW_off_band (base n k j i : Nat) (hk : k < n) (hj : j < 9) (hi : i < n) :
    recW base n k j ≠ base + i
    ∧ recW base n k j ≠ abW base n
    ∧ recW base n k j ≠ anW base n := by
  unfold recW mbW abW anW
  refine ⟨?_, ?_, ?_⟩ <;> omega

#print axioms rotWires_at_trip
#print axioms recW_ne
#print axioms recW_off_band


/-! ## §17 ★★★★★ **`AvoidsWire` FOR THE FLAT FORMS**

⚠⚠ `AvoidsWire` DOES NOT RIDE THE CHANNEL EQUALITY.  Everything else about a cell transfers through
`hCellComFlat_is_hGadget` — cleanliness, hermiticity, the channel itself — because those are facts
about the STATE.  `AvoidsWire` is a structural recursion on the `Com`, so it has to be walked on
the flat term itself.  That is the whole content of §17. -/

theorem avoidsWire_frameZCom (dim Q w : Nat) (hwQ : w ≠ Q) :
    AvoidsWire dim w (frameZCom dim Q) :=
  ⟨trivial, by
    intro M'
    rw [uc_eval_Rz_pad]
    exact pad_u_disjoint_comm' dim w Q M' _ hwQ⟩

theorem avoidsWire_frameXCom (dim Q w : Nat) (hwQ : w ≠ Q) :
    AvoidsWire dim w (frameXCom dim Q) :=
  ⟨trivial, by
    intro M'
    rw [MeasBridge.uc_eval_X_pad]
    exact pad_u_disjoint_comm' dim w Q M' σx hwQ⟩

/-- The `X`-basis joint measurement avoids every wire but its own four. -/
theorem avoidsWire_measP2XCom (dim Q A M R w : Nat)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwR : w ≠ R) :
    AvoidsWire dim w (XAxisCom.measP2XCom dim Q A M R) :=
  ⟨⟨⟨trivial, QuarterRotAssembly.avoidsWire_embedU_H dim Q w hwQ⟩, trivial⟩,
   ⟨⟨⟨trivial, QuarterRotAssembly.avoidsWire_embedU_CNOT dim Q M w hwQ hwM⟩,
      QuarterRotAssembly.avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
    ⟨⟨Ne.symm hwM, QuarterRotAssembly.avoidsWire_embedU_X dim R w hwR, trivial⟩,
     ⟨⟨⟨trivial, QuarterRotAssembly.avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
        QuarterRotAssembly.avoidsWire_embedU_CNOT dim Q M w hwQ hwM⟩,
      ⟨⟨trivial, QuarterRotAssembly.avoidsWire_embedU_H dim Q w hwQ⟩, trivial⟩⟩⟩⟩⟩

/-- ★★★★★ **THE FLAT `Z` ROTATION AVOIDS EVERY WIRE IT DOES NOT NAME** — tail included. -/
theorem avoidsWire_rotZComFlat (dim A M Rr R0 R1 Q w : Nat) (K : BaseCom dim)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwRr : w ≠ Rr) (hwR0 : w ≠ R0) (hwR1 : w ≠ R1)
    (hwK : AvoidsWire dim w K) :
    AvoidsWire dim w (rotZComFlat dim A M Rr R0 R1 Q K) :=
  ⟨⟨QuarterRotAssembly.avoidsWire_resetCom dim A Rr w (Ne.symm hwA) (Ne.symm hwRr),
    QuarterRotAssembly.avoidsWire_prepCom dim A w (Ne.symm hwA)⟩,
   ⟨QuarterRotAssembly.avoidsWire_measP2Com dim Q A M R0 w hwQ hwA hwM hwR0,
    ⟨QuarterRotAssembly.avoidsWire_measP1Com dim A M R1 w hwA hwM hwR1,
     ⟨⟨Ne.symm hwR0, avoidsWire_frameZCom dim Q w hwQ, trivial⟩,
      ⟨Ne.symm hwR1, avoidsWire_frameZCom dim Q w hwQ, trivial⟩, hwK⟩⟩⟩⟩

theorem avoidsWire_rotXComFlat (dim A M Rr R0 R1 Q w : Nat) (K : BaseCom dim)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwRr : w ≠ Rr) (hwR0 : w ≠ R0) (hwR1 : w ≠ R1)
    (hwK : AvoidsWire dim w K) :
    AvoidsWire dim w (rotXComFlat dim A M Rr R0 R1 Q K) :=
  ⟨⟨QuarterRotAssembly.avoidsWire_resetCom dim A Rr w (Ne.symm hwA) (Ne.symm hwRr),
    QuarterRotAssembly.avoidsWire_prepCom dim A w (Ne.symm hwA)⟩,
   ⟨avoidsWire_measP2XCom dim Q A M R0 w hwQ hwA hwM hwR0,
    ⟨QuarterRotAssembly.avoidsWire_measP1Com dim A M R1 w hwA hwM hwR1,
     ⟨⟨Ne.symm hwR0, avoidsWire_frameXCom dim Q w hwQ, trivial⟩,
      ⟨Ne.symm hwR1, avoidsWire_frameXCom dim Q w hwQ, trivial⟩, hwK⟩⟩⟩⟩

/-- ★ The no-tail `Z` rotation (the third one in a cell). -/
theorem avoidsWire_quarterRotZComEmitted (dim A M Rr R0 R1 Q w : Nat)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwRr : w ≠ Rr) (hwR0 : w ≠ R0) (hwR1 : w ≠ R1) :
    AvoidsWire dim w (quarterRotZComEmitted dim A M Rr R0 R1 Q) :=
  ⟨⟨QuarterRotAssembly.avoidsWire_resetCom dim A Rr w (Ne.symm hwA) (Ne.symm hwRr),
    QuarterRotAssembly.avoidsWire_prepCom dim A w (Ne.symm hwA)⟩,
   ⟨QuarterRotAssembly.avoidsWire_measP2Com dim Q A M R0 w hwQ hwA hwM hwR0,
    ⟨QuarterRotAssembly.avoidsWire_measP1Com dim A M R1 w hwA hwM hwR1,
     ⟨Ne.symm hwR0, avoidsWire_frameZCom dim Q w hwQ, trivial⟩,
     ⟨Ne.symm hwR1, avoidsWire_frameZCom dim Q w hwQ, trivial⟩⟩⟩⟩

#print axioms avoidsWire_frameZCom
#print axioms avoidsWire_measP2XCom
#print axioms avoidsWire_rotZComFlat
#print axioms avoidsWire_rotXComFlat
#print axioms avoidsWire_quarterRotZComEmitted


/-! ## §18 ★★★★★★ **THE CELL AT TRIP `k`, AND ITS CONTRACT**

★ Everything `hGadgetComEmitted_is_H` asks for is now arithmetic on the layout.  §18 packages it. -/

/-- ★ One `AvoidsRot` bundle, from slot arithmetic.  ⚠ The last field is an `AvoidsWire`, not an
inequality, so this cannot be closed by a blanket `<;> omega`. -/
theorem avoidsRot_slots (dim base n k j a b c : Nat)
    (hk : k < n) (hfit : base + 10 * n + 2 ≤ dim)
    (hj : j < 9) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) :
    RotCompose.AvoidsRot dim (base + k) (abW base n) (anW base n)
      (recW base n k a) (recW base n k b) (recW base n k c)
      (recW base n k j) (frameZCom dim (base + k)) := by
  have hQ : recW base n k j ≠ base + k := by simp only [recW, mbW]; omega
  exact ⟨hQ,
         by simp only [recW, mbW, abW]; omega,
         by simp only [recW, mbW, anW]; omega,
         by simp only [recW, mbW]; omega,
         by simp only [recW, mbW]; omega,
         by simp only [recW, mbW]; omega,
         avoidsWire_frameZCom dim (base + k) (recW base n k j) hQ⟩

/-- Trip `k`'s cell, at the layout of §16. -/
noncomputable def cellAt (dim base n k : Nat) : BaseCom dim :=
  rotZComFlat dim (abW base n) (anW base n)
    (recW base n k 0) (recW base n k 1) (recW base n k 2) (base + k)
    (rotXComFlat dim (abW base n) (anW base n)
      (recW base n k 3) (recW base n k 4) (recW base n k 5) (base + k)
      (quarterRotZComEmitted dim (abW base n) (anW base n)
        (recW base n k 6) (recW base n k 7) (recW base n k 8) (base + k)))

/-- Trip `k`'s own junk set, in the order `hGadgetComEmitted_is_H` states it. -/
def cellJunk (base n k : Nat) : List Nat :=
  [recW base n k 1, recW base n k 2, recW base n k 0,
   recW base n k 4, recW base n k 5, recW base n k 3,
   recW base n k 7, recW base n k 8, abW base n, recW base n k 6]

/-- ★★★★★★ **TRIP `k`'s CELL IS `H` ON `q[base+k]`.** -/
theorem cellAt_is_H (dim base n k : Nat) (hk : k < n) (hfit : base + 10 * n + 2 ≤ dim)
    (ρ : DensityMat dim) (hρh : ρᴴ = ρ)
    (hρM : CleanAt dim (anW base n) ρ)
    (hcl : ∀ j, j < 9 → CleanAt dim (recW base n k j) ρ) :
    forgetRest dim (cellJunk base n k) (c_eval (cellAt dim base n k) ρ)
      = forgetRest dim (cellJunk base n k)
          (pad_u dim (base + k) hMatrix * ρ * (pad_u dim (base + k) hMatrix)ᴴ) := by
  have hMQ : anW base n ≠ base + k := by simp only [anW]; omega
  have hbundle : ∀ (j a b c : Nat), j < 9 → j ≠ a → j ≠ b → j ≠ c →
      RotCompose.AvoidsRot dim (base + k) (abW base n) (anW base n)
        (recW base n k a) (recW base n k b) (recW base n k c)
        (recW base n k j) (frameZCom dim (base + k)) :=
    fun j a b c hj hja hjb hjc => avoidsRot_slots dim base n k j a b c hk hfit hj hja hjb hjc
  rw [show c_eval (cellAt dim base n k) ρ
        = c_eval (RotCompose.hGadgetComEmitted dim (base + k) (abW base n) (anW base n)
            (recW base n k 0) (recW base n k 1) (recW base n k 2)
            (recW base n k 3) (recW base n k 4) (recW base n k 5)
            (recW base n k 6) (recW base n k 7) (recW base n k 8)
            (frameZCom dim (base + k)) (frameXCom dim (base + k))) ρ from
      hCellComFlat_is_hGadget dim (abW base n) (anW base n) (base + k)
        (recW base n k 0) (recW base n k 1) (recW base n k 2)
        (recW base n k 3) (recW base n k 4) (recW base n k 5)
        (recW base n k 6) (recW base n k 7) (recW base n k 8) ρ]
  exact RotCompose.hGadgetComEmitted_is_H dim (base + k) (abW base n) (anW base n)
    (recW base n k 0) (recW base n k 1) (recW base n k 2)
    (recW base n k 3) (recW base n k 4) (recW base n k 5)
    (recW base n k 6) (recW base n k 7) (recW base n k 8)
    (rotWires_at_trip dim base n k 0 hk (by omega) hfit)
    (rotWires_at_trip dim base n k 1 hk (by omega) hfit)
    (rotWires_at_trip dim base n k 2 hk (by omega) hfit)
    (frameZCom dim (base + k)) (frameXCom dim (base + k))
    (avoidsWire_frameZCom dim (base + k) (anW base n) hMQ)
    (frameZ_channel dim (base + k)) (frameX_channel dim (base + k))
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h|h|h <;> subst h
        exacts [hbundle 4 0 1 2 (by omega) (by omega) (by omega) (by omega),
                hbundle 5 0 1 2 (by omega) (by omega) (by omega) (by omega),
                hbundle 3 0 1 2 (by omega) (by omega) (by omega) (by omega)])
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h|h|h <;> subst h
        exacts [hbundle 7 0 1 2 (by omega) (by omega) (by omega) (by omega),
                hbundle 8 0 1 2 (by omega) (by omega) (by omega) (by omega),
                hbundle 6 0 1 2 (by omega) (by omega) (by omega) (by omega)])
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h|h|h <;> subst h
        exacts [hbundle 7 3 4 5 (by omega) (by omega) (by omega) (by omega),
                hbundle 8 3 4 5 (by omega) (by omega) (by omega) (by omega),
                hbundle 6 3 4 5 (by omega) (by omega) (by omega) (by omega)])
    ρ hρh hρM
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h|h|h|h|h|h|h|h|h <;> subst h
        exacts [hcl 1 (by omega), hcl 2 (by omega), hcl 0 (by omega),
                hcl 4 (by omega), hcl 5 (by omega), hcl 3 (by omega),
                hcl 7 (by omega), hcl 8 (by omega), hcl 6 (by omega)])

#print axioms avoidsRot_slots
#print axioms cellAt_is_H


/-! ## §19 ★★★★★★ **THE RUNNING STATE, AND THE JUNK SET**

★ `chain_forgets` wants trip `k`'s contract at the state the earlier trips produce.  Three facts
carry across a prefix: hermiticity, the parity ancilla's cleanliness, and trip `k`'s records being
untouched.  The first two ride the channel equality; the third is §17's structural `AvoidsWire`. -/

/-- Trip `k`'s nine records, in `cellJunk`'s own order. -/
def cellRecs (base n k : Nat) : List Nat :=
  [recW base n k 1, recW base n k 2, recW base n k 0,
   recW base n k 4, recW base n k 5, recW base n k 3,
   recW base n k 7, recW base n k 8, recW base n k 6]

/-- ★ `cellJunk` puts the shared ancilla second-to-last; the chain wants it last.  One adjacent
swap. -/
theorem cellJunk_perm (base n k : Nat) :
    (cellJunk base n k).Perm (cellRecs base n k ++ [abW base n]) := by
  show ([recW base n k 1, recW base n k 2, recW base n k 0,
         recW base n k 4, recW base n k 5, recW base n k 3,
         recW base n k 7, recW base n k 8] ++ [abW base n, recW base n k 6]).Perm
       ([recW base n k 1, recW base n k 2, recW base n k 0,
         recW base n k 4, recW base n k 5, recW base n k 3,
         recW base n k 7, recW base n k 8] ++ [recW base n k 6, abW base n])
  exact List.Perm.append_left _ (List.Perm.swap _ _ [])

/-- ★ The cell avoids every wire it does not name. -/
theorem avoidsWire_cellAt (dim base n k w : Nat)
    (hwQ : w ≠ base + k) (hwA : w ≠ abW base n) (hwM : w ≠ anW base n)
    (hwR : ∀ j, j < 9 → w ≠ recW base n k j) :
    AvoidsWire dim w (cellAt dim base n k) :=
  avoidsWire_rotZComFlat dim _ _ _ _ _ _ w _ hwQ hwA hwM
    (hwR 0 (by omega)) (hwR 1 (by omega)) (hwR 2 (by omega))
    (avoidsWire_rotXComFlat dim _ _ _ _ _ _ w _ hwQ hwA hwM
      (hwR 3 (by omega)) (hwR 4 (by omega)) (hwR 5 (by omega))
      (avoidsWire_quarterRotZComEmitted dim _ _ _ _ _ _ w hwQ hwA hwM
        (hwR 6 (by omega)) (hwR 7 (by omega)) (hwR 8 (by omega))))

/-- ★★★★★ **THE CELL GIVES THE PARITY ANCILLA BACK CLEAN.**  Via the channel equality to
`hGadgetCom`, whose §9 proof of this is already done. -/
theorem cellAt_preserves_M (dim base n k : Nat) (hk : k < n) (hfit : base + 10 * n + 2 ≤ dim)
    (σ : DensityMat dim) (hσ : CleanAt dim (anW base n) σ) :
    CleanAt dim (anW base n) (c_eval (cellAt dim base n k) σ) := by
  have hMQ : anW base n ≠ base + k := by simp only [anW]; omega
  -- ⚠ `rw [hCellComFlat_is_hGadget …]` does NOT fire: `cellAt` is a `def`, so the flat shape is not
  --   syntactically present.  Naming it as a `have` lets UNIFICATION unfold it.
  have h1 : c_eval (cellAt dim base n k) σ
      = c_eval (RotCompose.hGadgetComEmitted dim (base + k) (abW base n) (anW base n)
          (recW base n k 0) (recW base n k 1) (recW base n k 2)
          (recW base n k 3) (recW base n k 4) (recW base n k 5)
          (recW base n k 6) (recW base n k 7) (recW base n k 8)
          (frameZCom dim (base + k)) (frameXCom dim (base + k))) σ :=
    hCellComFlat_is_hGadget dim (abW base n) (anW base n) (base + k)
      (recW base n k 0) (recW base n k 1) (recW base n k 2)
      (recW base n k 3) (recW base n k 4) (recW base n k 5)
      (recW base n k 6) (recW base n k 7) (recW base n k 8) σ
  rw [h1,
      RotCompose.hGadgetComEmitted_eval dim (base + k) (abW base n) (anW base n)
        (recW base n k 0) (recW base n k 1) (recW base n k 2)
        (recW base n k 3) (recW base n k 4) (recW base n k 5)
        (recW base n k 6) (recW base n k 7) (recW base n k 8)
        (by omega) (by simp only [abW]; omega) (Ne.symm hMQ)
        (by simp only [recW, mbW]; omega) (by simp only [recW, mbW]; omega)
        (by simp only [recW, mbW]; omega)
        (frameZCom dim (base + k)) (frameXCom dim (base + k))
        (frameZ_channel dim (base + k)) (frameX_channel dim (base + k)) σ]
  exact RotCompose.cleanAt_hGadgetCom dim (base + k) (abW base n) (anW base n)
    (recW base n k 0) (recW base n k 1) (recW base n k 2)
    (recW base n k 3) (recW base n k 4) (recW base n k 5)
    (recW base n k 6) (recW base n k 7) (recW base n k 8)
    (rotWires_at_trip dim base n k 0 hk (by omega) hfit)
    (rotWires_at_trip dim base n k 1 hk (by omega) hfit)
    (rotWires_at_trip dim base n k 2 hk (by omega) hfit)
    (frameZCom dim (base + k))
    (avoidsWire_frameZCom dim (base + k) (anW base n) hMQ) σ hσ

#print axioms cellJunk_perm
#print axioms avoidsWire_cellAt
#print axioms cellAt_preserves_M


/-! ## §20 ★★★★★★ **THE `nparH` LOOP IS THE BAND** -/

/-- Every record of every trip, then the shared resource ancilla once. -/
def nparHJunk (base n : Nat) : List Nat :=
  (List.range n).flatMap (cellRecs base n) ++ [abW base n]

theorem nparHJunk_mem (base n w : Nat) (hw : w ∈ nparHJunk base n) :
    w = abW base n ∨ ∃ k j, k < n ∧ j < 9 ∧ w = recW base n k j := by
  simp only [nparHJunk, List.mem_append, List.mem_flatMap, cellRecs, List.mem_cons,
             List.not_mem_nil, or_false, List.mem_range] at hw
  rcases hw with ⟨k, hk, h⟩ | h
  · rcases h with h|h|h|h|h|h|h|h|h <;> subst h
    exacts [Or.inr ⟨k, 1, hk, by omega, rfl⟩, Or.inr ⟨k, 2, hk, by omega, rfl⟩,
            Or.inr ⟨k, 0, hk, by omega, rfl⟩, Or.inr ⟨k, 4, hk, by omega, rfl⟩,
            Or.inr ⟨k, 5, hk, by omega, rfl⟩, Or.inr ⟨k, 3, hk, by omega, rfl⟩,
            Or.inr ⟨k, 7, hk, by omega, rfl⟩, Or.inr ⟨k, 8, hk, by omega, rfl⟩,
            Or.inr ⟨k, 6, hk, by omega, rfl⟩]
  · exact Or.inl h

/-- ★ Every junk wire sits ABOVE the data band, so it is never a data wire. -/
theorem nparHJunk_ne_data (base n w : Nat) (hw : w ∈ nparHJunk base n) (k : Nat) (hk : k < n) :
    w ≠ base + k := by
  rcases nparHJunk_mem base n w hw with h | ⟨j, i, hj, hi, h⟩ <;> subst h
  · simp only [abW]; omega
  · simp only [recW, mbW]; omega

/-- ★★★★★★ **`nparH`'s LOOP IMPLEMENTS THE HADAMARD BAND.** -/
theorem nparH_loop_is_band (dim base n : Nat) (hfit : base + 10 * n + 2 ≤ dim)
    (ρ : DensityMat dim) (hρh : ρᴴ = ρ)
    (hρM : CleanAt dim (anW base n) ρ)
    (hcl : ∀ k j, k < n → j < 9 → CleanAt dim (recW base n k j) ρ) :
    forgetRest dim (nparHJunk base n)
        (c_eval (RotCompose.chainCom dim (cellAt dim base n) (List.range n)) ρ)
      = forgetRest dim (nparHJunk base n)
          (FormalRV.QParam.Ex1.bandMat dim base n * ρ
            * (FormalRV.QParam.Ex1.bandMat dim base n)ᴴ) := by
  -- ★ each trip's own set splits out of the whole, with the shared ancilla carried once
  have hperm : ∀ k ∈ List.range n,
      ∃ Rest, (nparHJunk base n).Perm (cellJunk base n k ++ Rest) := by
    intro k hk
    obtain ⟨Rest, hR⟩ :=
      flatMap_perm_pivot_with_ancilla (cellRecs base n) (List.range n) (abW base n) k hk
    exact ⟨Rest, hR.trans (((cellJunk_perm base n k).symm).append_right Rest)⟩
  -- ★ the band unitary commutes with every junk wire, for every trip that runs
  have hU : ∀ w ∈ nparHJunk base n, ∀ k ∈ List.range n,
      ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
        pad_u dim w M' * pad_u dim (base + k) hMatrix
          = pad_u dim (base + k) hMatrix * pad_u dim w M' := by
    intro w hw k hk M'
    exact pad_u_disjoint_comm' dim w (base + k) M' hMatrix
      (nparHJunk_ne_data base n w hw k (List.mem_range.mp hk))
  -- ★ and each trip's contract, at the state the earlier trips leave
  have hstep : ∀ (pre : List Nat) (k : Nat), (pre ++ [k]) <+: List.range n →
      forgetRest dim (cellJunk base n k)
          (c_eval (cellAt dim base n k)
            (c_eval (RotCompose.chainCom dim (cellAt dim base n) pre) ρ))
        = forgetRest dim (cellJunk base n k)
            (pad_u dim (base + k) hMatrix
              * c_eval (RotCompose.chainCom dim (cellAt dim base n) pre) ρ
              * (pad_u dim (base + k) hMatrix)ᴴ) := by
    intro pre k hp
    -- ⚠ `<+` (Sublist) is scoped notation and NOT in scope here, though `<+:` is.
    have hsub : List.Sublist (pre ++ [k]) (List.range n) := hp.sublist
    have hkn : k < n := List.mem_range.mp (hsub.subset (by simp))
    have hnd : (pre ++ [k]).Nodup := List.nodup_range.sublist hsub
    -- ⚠ `List.Disjoint`'s element is STRICT-implicit, so `hnd.2.2 hmem` does not elaborate.
    --   Going through the `l ++ [a] ~ a :: l` permutation avoids the issue entirely.
    have hkpre : k ∉ pre :=
      (List.nodup_cons.mp (((List.perm_append_singleton k pre).nodup_iff).mp hnd)).1
    have hprej : ∀ j ∈ pre, j < n :=
      fun j hj => List.mem_range.mp (hsub.subset (List.mem_append_left _ hj))
    refine cellAt_is_H dim base n k hkn hfit _
      (RotCompose.herm_chainCom dim (cellAt dim base n) pre ρ hρh)
      (RotCompose.cleanAt_chainCom dim (cellAt dim base n) (anW base n) ρ pre
        (fun j hj σ hσ => cellAt_preserves_M dim base n j (hprej j hj) hfit σ hσ) hρM)
      (fun j hj => ?_)
    refine RotCompose.cleanAt_avoids dim (recW base n k j) _ ?_ ρ (hcl k j hkn hj)
    refine RotCompose.avoidsWire_chainCom dim (cellAt dim base n) (recW base n k j) pre
      (fun m hm => avoidsWire_cellAt dim base n m (recW base n k j) ?_ ?_ ?_ ?_)
    -- ★ `m` is a trip that actually ran, so `m < n` -- which is what puts `base + m` below the
    --   record band.  Without it `omega` has no upper bound on `m` and cannot separate them.
    · have hmn : m < n := hprej m hm
      simp only [recW, mbW]; omega
    · simp only [recW, mbW, abW]; omega
    · simp only [recW, mbW, anW]; omega
    · intro i hi
      exact recW_ne base n k j m i hj hi (Or.inl (fun h => hkpre (h ▸ hm)))
  have h := RotCompose.chain_forgets dim (cellAt dim base n)
    (fun k => pad_u dim (base + k) hMatrix) (cellJunk base n) (nparHJunk base n) ρ
    (List.range n) hperm hU hstep
  rwa [chainU_eq_bandMat dim base n] at h

#print axioms nparHJunk_mem
#print axioms nparH_loop_is_band


/-! ## §21 ★★★★★★ **TRANSPORTING `specTriple` ALONG A `forgetRest`-EQUALITY**

⚠⚠ `CorpusRail.specTriple_of_conjugation` WANTS AN EXACT CONJUGATION (`∀ ρ, c_eval C ρ = M ρ M†`),
and a MEASURING circuit is not one — it leaves a mixture on its record band.  That is exactly the
`| none =>` arm's reason for existing: it is `satisfiesKetStab`, i.e. an equality AFTER FORGETTING
the wires the `ensures` does not name.

★ So a compiled circuit inherits an ideal circuit's row as soon as the two agree AFTER FORGETTING.
No new mathematics — the arm was already the right shape. -/

theorem specTriple_transport (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (C C' : BaseCom dim) (pre post : Ket)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (heq : forgetRest dim (restWires dim (Ket.wires de F c post))
             (c_eval C (Ket.toVec de F c dim pre * (Ket.toVec de F c dim pre)ᴴ))
           = forgetRest dim (restWires dim (Ket.wires de F c post))
             (c_eval C' (Ket.toVec de F c dim pre * (Ket.toVec de F c dim pre)ᴴ)))
    (hC' : specTriple b de F c dim C') :
    specTriple b de F c dim C := by
  unfold specTriple at hC' ⊢
  rw [hbind] at hC' ⊢
  simp only [hA, hE, hpost, Assertion.toVec] at hC' ⊢
  exact heq.trans hC'

#print axioms specTriple_transport


/-! ## §22 ★★★★★ **LIFTING TO THE ARM'S OWN FORGET SET** -/

/-- ★ A `Nodup` sublist splits its superset. -/
theorem perm_of_nodup_subset {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) : ∃ Rest, l₂.Perm (l₁ ++ Rest) := by
  obtain ⟨l, hl, hs⟩ := hnd.subperm hsub
  obtain ⟨Rest, hR⟩ := hs.exists_perm_append
  exact ⟨Rest, hR.trans (hl.append_right Rest)⟩

theorem cellRecs_nodup (base n k : Nat) : (cellRecs base n k).Nodup := by
  simp [cellRecs, recW, mbW]


/-- ★★★★★ **THE JUNK SET HAS NO REPEATS.**  Records are distinct within a trip (`cellRecs_nodup`)
and across trips (nine slots per trip, so `9a + i = 9b + j` with `i, j < 9` forces `a = b`), and the
resource ancilla sits below the whole record band. -/
theorem nparHJunk_nodup (base n : Nat) : (nparHJunk base n).Nodup := by
  refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun k _ => cellRecs_nodup base n k, ?_⟩
    refine List.pairwise_lt_range.imp ?_
    intro a b hab x hx hx'
    simp only [cellRecs, List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with h|h|h|h|h|h|h|h|h <;> rcases hx' with h'|h'|h'|h'|h'|h'|h'|h'|h' <;>
      · rw [h] at h'; simp only [recW, mbW] at h'; omega
  · -- ⚠ `List.Disjoint` unfolds with the element on the OTHER side here: after `intro`, the
    --   remaining goal is `w ∈ [abW …] → recW … ≠ w`, NOT a hypothesis `w ∈ [abW …]`.
    intro x hx
    simp only [List.mem_flatMap, List.mem_range, cellRecs, List.mem_cons,
               List.not_mem_nil, or_false] at hx
    obtain ⟨k, _, h⟩ := hx
    rcases h with h|h|h|h|h|h|h|h|h <;>
      · subst h
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        simp only [recW, mbW, abW]
        omega

#print axioms perm_of_nodup_subset
#print axioms cellRecs_nodup


/-! ## §23 ★★★★★★ **THE ROW** -/

/-- ★ Every junk wire is below `dim` and outside the data band, so it survives `restWires`. -/
theorem nparHJunk_sub_restWires (dim base n : Nat) (hfit : base + 10 * n + 2 ≤ dim)
    (ws : List Nat) (hws : ∀ w ∈ ws, ∃ i, i < n ∧ w = base + i) :
    nparHJunk base n ⊆ restWires dim ws := by
  intro w hw
  have hlt : w < dim ∧ w ∉ ws := by
    rcases nparHJunk_mem base n w hw with h | ⟨k, j, hk, hj, h⟩ <;> subst h
    · refine ⟨by simp only [abW]; omega, fun hm => ?_⟩
      obtain ⟨i, hi, he⟩ := hws _ hm
      simp only [abW] at he; omega
    · refine ⟨by simp only [recW, mbW]; omega, fun hm => ?_⟩
      obtain ⟨i, hi, he⟩ := hws _ hm
      simp only [recW, mbW] at he; omega
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hlt.1, hlt.2⟩

/-- ★ `|0…0⟩` is clean at every wire — which is what the `assumes` band gives on the junk. -/
theorem cleanAt_zeroKet (dim W : Nat) (hW : W < dim) :
    CleanAt dim W (FormalRV.QParam.Ex1.zeroKet dim
      * (FormalRV.QParam.Ex1.zeroKet dim)ᴴ) := by
  refine MeasBridge.cleanAt_of_vec dim W _ ?_
  show BaseUCom.proj W dim false * f_to_vec dim (fun _ => false) = _
  rw [proj_false_on_f_to_vec dim W hW]
  simp [FormalRV.QParam.Ex1.zeroKet]

/-- ★★★★★★ **`nparH`'s COMPILED GADGET MEETS ITS SPEC.**

★ Nothing here is new mathematics.  `nparH_loop_is_band` says the compiled loop is the band;
`specTriple_transport` says a row survives a `forgetRest`-equality; and `hC'` is the ideal row,
already proved at `Corpus.Primer.Proof.nparH_correct`.  This is the join. -/
theorem nparH_compiled_specTriple (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim base n : Nat) (pre post : Ket)
    (hfit : base + 10 * n + 2 ≤ dim)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hws : ∀ w ∈ Ket.wires de F c post, ∃ i, i < n ∧ w = base + i)
    (hzero : Ket.toVec de F c dim pre = FormalRV.QParam.Ex1.zeroKet dim)
    (hC' : specTriple b de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n)) :
    specTriple b de F c dim
      (RotCompose.chainCom dim (cellAt dim base n) (List.range n)) := by
  set ρin := Ket.toVec de F c dim pre * (Ket.toVec de F c dim pre)ᴴ with hρdef
  have hρz : ρin = FormalRV.QParam.Ex1.zeroKet dim
      * (FormalRV.QParam.Ex1.zeroKet dim)ᴴ := by rw [hρdef, hzero]
  have hclean : ∀ w, w < dim → CleanAt dim w ρin := by
    intro w hw; rw [hρz]; exact cleanAt_zeroKet dim w hw
  have hρh : ρinᴴ = ρin := by
    rw [hρdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- ★ the loop is the band, at the junk set
  have hloop := nparH_loop_is_band dim base n hfit ρin hρh
    (hclean _ (by simp only [anW]; omega))
    (fun k j hk hj => hclean _ (by simp only [recW, mbW]; omega))
  -- ★ lifted to the arm's own forget set
  obtain ⟨Rest, hperm⟩ := perm_of_nodup_subset (nparHJunk base n)
    (restWires dim (Ket.wires de F c post)) (nparHJunk_nodup base n)
    (nparHJunk_sub_restWires dim base n hfit _ hws)
  refine specTriple_transport b de F c dim _ _ pre post hbind hA hE hpost ?_ hC'
  refine RotCompose.lift_to_junk dim (nparHJunk base n) Rest _ hperm _ _ ?_
  rw [hloop, FormalRV.QParam.Ex1.c_eval_hBandCom]

#print axioms nparHJunk_sub_restWires
#print axioms cleanAt_zeroKet
#print axioms nparH_compiled_specTriple


/-- ★ The `assumes` band `|0⟩_q[BE, BE+NE)` has `toVec = |0…0⟩`, whatever the band expressions are.
★ Lifted verbatim out of `CorpusRail.specTriple_of_hband`'s `hpre` step, which needed it inline;
it is generic in `BE`/`NE` and so discharges `nparH_compiled_specTriple`'s `hzero` directly. -/
theorem toVec_zeroBand (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (BE NE : SExpr) :
    Ket.toVec de F c dim (.w (.ketConst false (.range Space.q BE (BE.add NE))))
      = FormalRV.QParam.Ex1.zeroKet dim := by
  rw [toVec_of_isBasis _ _ _ _ _ rfl]
  congr 1
  simp only [basisOf]
  exact funext (foldl_setAt_false _ _ (fun _ => rfl))

#print axioms toVec_zeroBand

#print axioms useq3_congr
#print axioms hCellSym_alloc
#print axioms hCellCirc_lower
#print axioms hCellCom_is_hGadget

#print axioms measP2LeafAt_alloc
#print axioms measP2CircAt_at_zero
#print axioms measP2At_lower
#print axioms measP1LeafAt_alloc
#print axioms measP1CircAt_at_zero
#print axioms measP1At_lower

end FormalRV.PPM.Proofs.LoopSlots
