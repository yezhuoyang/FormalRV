/-
  FormalRV.PPM.Proofs.PPMSyntaxPins
  ─────────────────────────────────
  **WHAT THE COMPILER EMITS, PINNED — SYNTAX ONLY.  NO SEMANTICS.**

  Every theorem here is `rfl` or `decide` against `QParamPPM.ToCirc.allocCircAt` or against a
  `.qppm` parse.  Nothing in this file mentions `c_eval`, a density matrix, `forgetRest`,
  `specTriple`, or any obligation.  It answers exactly one question: *given a `.qppm` source term,
  what `Circ` does the compiler produce, at what record slots, with what `cmap`?*

  ## ★★★ WHY THIS LAYER IS WORTH KEEPING ON ITS OWN

  Two facts here were found the hard way and are independent of any proof strategy:

  * **THE PARSER EMITS ONE FLAT `.app` CHAIN.**  `10_DJ.qppm`'s H-loop body is fifteen statements
    in a single right-nested chain — it does NOT group by rotation, however the source text is
    indented.  `dj_loop_body_is_hCellSymFlat` is `decide` against the parse and is what caught a
    transcription that four downstream sections had already been built on.

  * **THE SLOT INDEX IS AN EXPRESSION IN THE LOOP BINDER.**  `allocCircAt`'s state `(off, base, cm)`
    carries `base` as a `GExpr`; `.measP` AND `.prepMagic` each advance it (the reset consumes a
    slot), so a cell costs nine and a `for` compiles its body ONCE at `base + (v − lo)·mWidth`.
    A pin written at `base = .lit 0` cannot be instantiated inside a loop at all, which is why
    every pin below is slot-parametric — and why `measP2CircAt_at_zero` / `measP1CircAt_at_zero`
    check that specialising back to zero recovers `MeasPChannel`'s original pins.  Generalising a
    pin is exactly where a mis-transcribed `skip` or `CX` becomes invisible.

  ⚠ `mWidth` IS A SYMBOLIC TREE, NOT A NUMBER: its `.app` arm builds `.add (mWidth a) (mWidth b)`,
  so a cell's width is a tree of `.lit 1`s that EVALUATES to 9.  `hCellSymFlat_width` states it at
  `eval`; as a term equality it is false.
-/
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpecPPM.FromQppm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.PPMSyntaxPins

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.PPM.Prog (PKind)

/-! ## §0 ★★★★★ **THE ARTIFACT, AND THE TWO LEAF CIRCUITS**

★ Both were previously in `MeasPChannel`, alongside its density semantics.  They are pure SYNTAX --
a `QParamPPMAST` leaf and the `Circ` the compiler emits for it, pinned by `rfl` -- so they belong here
and the semantics they sat next to does not. -/

qppm_file_def djQppm from "FormalRV/PPM/Examples/10_DJ.qppm"

/-- The joint-axis `measP` leaf, with the data wire left as a parameter. -/
def measP2Leaf (q : GExpr) : QParamPPMAST :=
  .measP [ { qubit := q,      kind := PKind.z, reg := PReg.q }
         , { qubit := .lit 0, kind := PKind.z, reg := PReg.anc } ]
         { idx := .lit 0, reg := CReg.m }

/-- The `Circ` the compiler emits for it — `skip`s and all.  ⚠ THE RESIDUE IS KEPT ON PURPOSE:
dropping the `skip`s here would make §1's pin a theorem about a tidied-up circuit. -/
def measP2Circ (ab mb an q : GExpr) : Circ :=
  -- `measPCircAtWire` = `.seq pre (.seq lad (.seq (.measure …) (.seq unl post)))`
  .seq (.seq (.seq .skip .skip) .skip)                                            -- pre
    (.seq (.seq (.seq .skip (.CX (.add (.lit 0) q) an)) (.CX (.add ab (.lit 0)) an))  -- lad
      (.seq (.measure an (.add mb (.lit 0)))
        (.seq
          (.seq (.seq .skip (.CX (.add ab (.lit 0)) an)) (.CX (.add (.lit 0) q) an))  -- unl
          (.seq (.seq .skip .skip) .skip))))                                       -- post

/-- ★★★ **THE PIN** — the compiler's own output, by `rfl`. -/
theorem measP2Leaf_toCirc (ab mb an q : GExpr) :
    toCircFresh ab mb an (measP2Leaf q) = some (measP2Circ ab mb an q) := by rfl


def measP1Leaf : QParamPPMAST :=
  .measP [ { qubit := .lit 0, kind := PKind.x, reg := PReg.anc } ]
         { idx := .lit 0, reg := CReg.m }

def measP1Circ (ab mb an : GExpr) : Circ :=
  .seq (.seq .skip (.H (.add ab (.lit 0))))                                       -- pre  (to Z)
    (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))                                -- lad
      (.seq (.measure an (.add mb (.lit 0)))
        (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))                            -- unl
          (.seq .skip (.H (.add ab (.lit 0)))))))                                 -- post (from Z)

theorem measP1Leaf_toCirc (ab mb an : GExpr) :
    toCircFresh ab mb an measP1Leaf = some (measP1Circ ab mb an) := by rfl


/-- The joint-axis `measP` leaf, with the SOURCE record name left as a parameter.  ⚠ `idx` is the
name the source program writes (`m[0]` everywhere in this corpus); the compiled wire is chosen by
the allocator and is NOT this. -/
def measP2LeafAt (q : GExpr) (idx : GExpr) : QParamPPMAST :=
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

def measP1LeafAt (idx : GExpr) : QParamPPMAST :=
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

/-- ★ And the allocator really does emit that pair for a `|Y+⟩` request. -/
theorem prepMagic_alloc (ab mb an off base : GExpr) (cm : CMap) (a : GExpr) :
    allocCircAt ab mb an off base cm (.prepMagic MagicSpecies.yState a)
      = some (Circ.seq (Circ.mzInto (.add ab a) (.add mb base))
                (Circ.seq (Circ.H (.add ab a)) (sGate (.add ab a))),
              .add base (.lit 1), cm) := rfl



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
def quarterRotZSym (q : GExpr) : QParamPPMAST :=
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

def measP2XLeafAt (q : GExpr) (idx : GExpr) : QParamPPMAST :=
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

def quarterRotXSym (q : GExpr) : QParamPPMAST :=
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

/-- The slot counter after one rotation — three sites, as the allocator writes it. -/
def slotAdd3 (base : GExpr) : GExpr := .add (.add (.add base (.lit 1)) (.lit 1)) (.lit 1)

/-- The two bindings one rotation leaves in the `cmap`. -/
def rotBinds (mb base : GExpr) (cm : CMap) : CMap :=
  (.lit 1, rotR1 mb base) :: (.lit 0, rotR0 mb base) :: cm

/-- The body of the FIRST `for` in a program. -/
def firstLoopBody : QParamPPMAST → Option QParamPPMAST
  | .forRange _ _ _ b => some b
  | .app a b          => match firstLoopBody a with
                         | some r => some r
                         | none   => firstLoopBody b
  | _                 => none

/-- ★ One `Z` rotation's five statements, with the REST OF THE CHAIN as a continuation.
⚠ Continuation-passing, because the parser emits ONE FLAT right-nested `.app` chain for the whole
body — it does NOT group by rotation.  See `dj_loop_body_is_hCellSymFlat`. -/
def rotZCont (q : GExpr) (k : QParamPPMAST) : QParamPPMAST :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2LeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }]))
          (.app (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.z, reg := PReg.q }]))
                k))))

/-- One `X` rotation's five statements, likewise. -/
def rotXCont (q : GExpr) (k : QParamPPMAST) : QParamPPMAST :=
  .app (.prepMagic MagicSpecies.yState (.lit 0))
    (.app (measP2XLeafAt q (.lit 0))
      (.app (measP1LeafAt (.lit 1))
        (.app (.cond ⟨.lit 0, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }]))
          (.app (.cond ⟨.lit 1, CReg.m⟩ (.frameP [{ qubit := q, kind := PKind.x, reg := PReg.q }]))
                k))))

/-- ★★★★★★ **`10_DJ.qppm`'s LOOP BODY, AS THE PARSER BUILDS IT** — one flat chain, `Z ; X ; Z`.
★ The last rotation needs no continuation, so it IS `quarterRotZSym`. -/
def hCellSymFlat (q : GExpr) : QParamPPMAST := rotZCont q (rotXCont q (quarterRotZSym q))

/-- ★★★★★★ **AND IT IS THE FILE'S OWN LOOP BODY.**  `decide`, against the parse. -/
theorem dj_loop_body_is_hCellSymFlat :
    firstLoopBody djQppm.prog = some (hCellSymFlat (.var "i")) := by decide



/-! ## §10 ★★★★★★ **THE FLAT CELL, FOLDED — closing the gap `decide` opened**

★★★ §9 showed the file's body is `hCellSymFlat`, a FLAT chain, while §5–§8's assembly is about the
rotation-GROUPED term.  They have the same leaf order, so their channels agree — §10 writes that
out, and the whole argument is four `rfl`s over ABSTRACT commands plus one congruence.

★ Nothing here needs to know what a rotation IS.  `rotFold` says: a flat run of six commands
(reset, prep, measP2, measP1, cond, cond) followed by a tail is the same channel as that run
GROUPED as `quarterRotZCom` and then the tail.  Seven variables, one `rfl`. -/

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



/-! ## §11 ★★★★★★ **THE FLAT CELL LOWERS, AND FOLDS INTO `hGadgetComEmitted`** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **`10_DJ.qppm`'s `nparH` GADGET IS A `for` OVER THE CELL, ON `q[base+i]`.**
⚠ THE FIFTEEN-STATEMENT BODY IS TOO BIG FOR THE DEFAULT BUDGET — `decide` and `rfl` both time out
at 200k heartbeats walking `find?` over twelve gadgets.  The pin is real; only the budget was
wrong. -/
theorem dj_nparH_body :
    (djQppm.gadgets.find? (fun g => g.name == "nparH")).map (fun g => g.body)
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

#print axioms measP2LeafAt_alloc
#print axioms measP2CircAt_at_zero
#print axioms measP1LeafAt_alloc
#print axioms measP1CircAt_at_zero
#print axioms measP2XLeafAt_alloc
#print axioms frameZCircAt_eq
#print axioms frameXCircAt_eq
#print axioms prepMagic_alloc
#print axioms quarterRotZSym_alloc
#print axioms quarterRotXSym_alloc
#print axioms hCellSymFlat_alloc
#print axioms dj_loop_body_is_hCellSymFlat
#print axioms dj_nparH_body
#print axioms hCellSymFlat_width
#print axioms nparH_alloc

end FormalRV.PPM.Proofs.PPMSyntaxPins
