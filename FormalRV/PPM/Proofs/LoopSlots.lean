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
import FormalRV.PPM.Proofs.MeasPChannel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.LoopSlots

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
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

#print axioms measP2LeafAt_alloc
#print axioms measP2CircAt_at_zero
#print axioms measP2At_lower
#print axioms measP1LeafAt_alloc
#print axioms measP1CircAt_at_zero
#print axioms measP1At_lower

end FormalRV.PPM.Proofs.LoopSlots
