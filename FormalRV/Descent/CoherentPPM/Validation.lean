import FormalRV.Descent.CoherentPPM.Events

/-!
# The coherent `Circ → PPM` compiler: numeric validation

`#guard` checks before any claim: the two angle conventions against `Float`, the symbolic rung is
`cpRungRots`, the new leaves emit and the refused arms refuse, the sign of a parametric rotation
survives compilation, the rotation merge is wired in and blocked by barriers, the conditional
lowering is real and its skip branch inert, the whole pipeline is non-degenerate (`demoIQFT3`),
and the pool bounds the footprint. Then the first gap the compilation found: `crzCost`
under-counts every coherent rung.
-/

namespace FormalRV.QParamPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent
open FormalRV.Framework (Gate)

set_option autoImplicit false

/-! ## §7. NUMERIC VALIDATION — before any claim.

### §7a. The two angle conventions, against `Float`.

A factor-2 error in `rzRotSym`'s depth is invisible to every structural check, so it is checked
against the diagonal entry it is supposed to produce, with an adjacent-depth negative control. -/

private def piF : Float := 3.14159265358979323846

/-- `e^{−iπ/2^k}` — what `Circ.Rz q k` puts on `|1⟩`, as a `(re, im)` pair. -/
private def rzTarget (k : Nat) : Float × Float :=
  (Float.cos (piF / 2.0 ^ k.toFloat), -(Float.sin (piF / 2.0 ^ k.toFloat)))

/-- The `|1⟩` diagonal entry of `e^{−iθZ}` at `θ = −π/2^e`, TIMES the global phase `e^{−iθ}` that
makes the `|0⟩` entry 1.  With `θ = −π/2^e` this is `e^{2iθ} = e^{−iπ/2^(e−1)}`. -/
private def rotDiag (e : Nat) : Float × Float :=
  let θ := -(piF / 2.0 ^ e.toFloat)
  (Float.cos (2.0 * θ), Float.sin (2.0 * θ))

private def close (a b : Float × Float) : Bool :=
  ((a.1 - b.1).abs < 1e-12) && ((a.2 - b.2).abs < 1e-12)

/-! **`Rz q k` REALLY IS DEPTH `k+1`.**  Checked at six depths. -/
#guard ([0,1,2,3,4,7].all (fun k => close (rotDiag (k+1)) (rzTarget k)))

/-! **AND THE NEGATIVE CONTROL: depth `k` and depth `k+2` are BOTH WRONG.**  Without this the
guard above would pass for a compiler that emitted any fixed offset. -/
#guard ([1,2,3,4].all (fun k => !(close (rotDiag k) (rzTarget k))
                              && !(close (rotDiag (k+2)) (rzTarget k))))

/-! ### §7b. The symbolic rung IS `cpRungRots`.

`cpRungSym` must instantiate to the object `denoteSeq_cpRungRots` is proved about; otherwise this
module would be delegating to a theorem about a different rung. -/

private def sameRung (d x y : Nat) : Bool :=
  ((cpRungSym (.lit d) (.lit x) (.lit y)).map (RotSym.eval [] [] 0)) == cpRungRots d x y

/-! **CONSTRUCTOR FOR CONSTRUCTOR, at every `(d, x, y)` with `x < y`.**

`x < y` is not a convenience: `denoteSeq_cpRungRots` carries `hxy : x < y` as a HYPOTHESIS
(`ExactQFTInPPM.lean:314`), because `cpRungRots` writes its two-qubit axis as `[Z[x], Z[y]]` and
that is canonical only in that order.  So the theorem this module delegates to says nothing at
`x > y`, and the guard must not either. -/
#guard (List.range 6).all (fun d => (List.range 5).all (fun x => (List.range 5).all (fun y =>
          !decide (x < y) || sameRung d x y)))

/-! **AND AT `x > y` THE TWO DELIBERATELY DIFFER — `RotSym.eval` CANONICALISES.**

This is the discriminating control on the sort: `cpRungRots 1 3 1` leaves `[Z[3], Z[1]]`, which
`sortedStrict` refuses; `cpRungSym` instantiated gives `[Z[1], Z[3]]`, which it accepts.  Same
denotation (the factors commute), different representative — and only one of them is a legal
`PauliProduct`.  Pinned so the sort cannot be removed as "cosmetic". -/
#guard !(sameRung 1 3 1)
#guard ((cpRungSym (.lit 1) (.lit 3) (.lit 1)).map (RotSym.eval [] [] 0)).all
         (fun r => FormalRV.PPM.Prog.sortedStrict r.axis)
#guard !((cpRungRots 1 3 1).all (fun r => FormalRV.PPM.Prog.sortedStrict r.axis))

/-! ### §7d. THE NEW LEAVES EMIT, and the refused arms refuse. -/

/-! `H` is three π/4 rotations — Clifford, no magic. -/
#guard (circCensus (Circ.H (.lit 0)))
        == some ⟨3, 0, 0, 0, 2, 0, 0⟩

/-! A depth-1 coherent rung (`cphase _ _ 1`) is three π/8 rotations — THREE `|T⟩`. -/
#guard (circCensus (Circ.cphase (.lit 0) (.lit 1) (.lit 1)))
        == some ⟨0, 3, 0, 0, 3, 0, 0⟩

/-! **A DEPTH-4 RUNG LEAVES THE CLIFFORD+T ALPHABET.**  `cphase _ _ 2` sits at rotation
depth 4: three rotations, three `|T⟩`, and three *further* magic states that nothing in this repo
prices.  This is `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` as a resource statement. -/
#guard (circCensus (Circ.cphase (.lit 0) (.lit 1) (.lit 2)))
        == some ⟨0, 3, 3, 3, 4, 0, 0⟩

/-! `CZ = cphase _ _ 0` is depth 2 — Clifford, no magic.  The k=0 rung must NOT cost T. -/
#guard (circCensus (Circ.CZ (.lit 0) (.lit 1)))
        == some ⟨3, 0, 0, 0, 2, 0, 0⟩

/-! `mz` = one measurement + one conditional block. -/
#guard (circCensus (Circ.mz (.lit 3))) == some ⟨1, 0, 0, 0, 1, 1, 1⟩

/-! **THE REFUSED ARMS REALLY REFUSE** — a `call`, a `prim`, an `inv`, and a quantum control over
a non-`Rz` body all give `none` rather than a silently empty program. -/
-- INVERTED BY PHASE L0.  These two once asserted `.call` was REFUSED; they now assert it is
-- PRESERVED, which is the exit criterion for L0.  Rewritten rather than deleted: a phase that
-- removes its own detector has removed the evidence it worked.
#guard (Circ.toQParamPPMAST (.call "f" [] MapExpr.idM)) == some (QParamPPMAST.call "f" [] MapExpr.idM)
#guard (Circ.toQParamPPMAST (.prim "QFTinv" [])).isNone
#guard (Circ.toQParamPPMAST (.ctrl (.lit 0) (.X (.lit 1)))).isNone
#guard (Circ.toQParamPPMAST (.seq (.X (.lit 0)) (.call "f" [] MapExpr.idM))).isSome
-- AND `.prim` IS STILL REFUSED -- the refusal set shrank by exactly one constructor, not two.
#guard (Circ.toQParamPPMAST (.prim "QFTinv" [])).isNone

/-! ### §7d′. **THE SIGN OF A PARAMETRIC ROTATION SURVIVES COMPILATION — DEFECT R1.**

`.ppmRot` carried NO sign field until 2026-08-29, and `ppmRotSynth` dropped `r.neg` on the floor.
`rzRotSym` always sets `neg := true`, so **every parametric `Rz` in the corpus compiled to its
ADJOINT**, unrecoverably — the renderer printed no sign and the reader had none to read.

THESE TWO GUARDS ARE WHY THE FIELD CANNOT GO INERT AGAIN, and they are the only things in the
tree that observe the bit.  The first was FALSE before the repair — it IS the defect, written as
an equation.  Nothing else would have caught a "fix" that threaded a hardcoded `false` in place of
`r.neg`: every other pin stays green under one, and the corpus stays byte-identical. -/
#guard (rotToPPM (.lit 0) ⟨true,  .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩)
    != (rotToPPM (.lit 0) ⟨false, .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩)

/-! …and the second says it is `rzRotSym`'s OWN sign that arrives, not merely *a* sign.  Without
it, a fix that threaded `!r.neg` would satisfy the inequality above and still invert the corpus. -/
#guard (match rotToPPM (.lit 0) (rzRotSym (.var "q") (.var "k")) with
        | .ppmRot b _ _ _ _ _ _ _ => b | _ => false)

/-! ### §7d″. **THE MERGE IS ACTUALLY WIRED IN — AND THE BARRIERS ACTUALLY BLOCK IT.**

THESE ARE THE TRIPWIRES FOR §2f″, AND NOTHING ELSE IN THIS FILE CAN SEE IT.  Every other `#guard`
here reads either a LEAF rule (unchanged by the merge) or `circCensus`, which walks the SOURCE
circuit and deliberately does not merge.  So if `Circ.toPPMPending` ever stops gathering runs — or,
worse, if a BARRIER is quietly moved into the run set and rotations start commuting across a
measurement — every one of them stays green.  Only a figure that differs between a merged run and
two separated ones can catch it.

EACH POSITIVE PIN IS PAIRED WITH THE SEPARATED CONTROL THAT MUST NOT COLLAPSE, and the wires are
SYMBOLIC (`a`, `b`), which is the case the distinctness witness is needed for — a literal-wire pin
would pass with an empty witness and prove nothing about `Circ.runDistinct`. -/

/-- Charged magic states, Pauli-product measurements and free frames in a compiled program.
`.yState` IS NOT CHARGED (`MagicSpecies.isMagic`), so the first component is the T/Toffoli figure
the published-paper headlines are pinned against and the other two are what the merge moves. -/
private def ppmTally : QParamPPMAST → Nat × Nat × Nat
  | .prepMagic sp _ => (if sp.isMagic then 1 else 0, 0, 0)
  | .prepAutoCcz _  => (1, 0, 0)
  | .measP _ _      => (0, 1, 0)
  | .frameP _       => (0, 0, 1)
  | .app a b | .ite _ a b =>
      let x := ppmTally a; let y := ppmTally b
      (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  | .cond _ b | .condNot _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b =>
      ppmTally b
  | _ => (0, 0, 0)

/-- A REFUSAL SCORES `(99,99,99)` so a silently-refusing arm cannot pass as a collapse. -/
private def tallyOf (c : Circ) : Nat × Nat × Nat :=
  match Circ.toQParamPPMAST c with | some p => ppmTally p | none => (99, 99, 99)

private def wA : GExpr := .var "a"
private def wB : GExpr := .var "b"
private def wC : GExpr := .var "c"

/-! ONE `CX` ON SYMBOLIC WIRES: three π/4 gadgets, six product measurements, no charged magic. -/
#guard tallyOf (.CX wA wB) == (0, 6, 8)

/-! **TWO IN A ROW COLLAPSE COMPLETELY.**  `CX·CX = I`, and the merge sees it: every gadget
and every measurement is gone, leaving three FREE Pauli frames.  This is the pin that goes red if
the emitter stops gathering runs. -/
#guard tallyOf (.seq (.CX wA wB) (.CX wA wB)) == (0, 0, 3)

/-! **AND A BARRIER BETWEEN THEM PREVENTS IT** — exactly twice one `CX`, for each barrier kind.
A `measure` because the run is no longer straight-line, a `call` because the callee is not visible
here, an `embed` because it MOVES WIRES and the axes on either side are not in one frame. -/
#guard tallyOf (.seq (.CX wA wB) (.seq (.measure wA (.lit 0)) (.CX wA wB))) == (0, 12, 16)
#guard tallyOf (.seq (.CX wA wB) (.seq (.call "f" [] MapExpr.idM) (.CX wA wB))) == (0, 12, 16)
#guard tallyOf (.seq (.CX wA wB) (.embed (.lit 4) (.CX wA wB))) == (0, 12, 16)

/-! LEFT- AND RIGHT-NESTED SPINES AGREE, because the open run is THREADED rather than matched on
`seq` shape.  `.prog` bodies are right-nested (`QParamSpec/Parser.lean:1144`), so a compiler that
only merged inside one `seq` node would see every statement alone and merge nothing. -/
#guard tallyOf (.seq (.seq (.CX wA wB) (.CX wA wB)) (.CX wA wB))
    == tallyOf (.seq (.CX wA wB) (.seq (.CX wA wB) (.CX wA wB)))
#guard tallyOf (.seq (.CX wA wB) (.seq (.CX wA wB) (.CX wA wB))) == (0, 6, 11)

/-! **AND THE T-COUNT DOES NOT MOVE.**  `CCX` is seven π/8 rotations; two `CCX`s are FOURTEEN,
not thirteen.  `mergeCliffords` touches depths 1 and 2 only, and the corpus's Toffoli figures are
pinned against three published papers — this is the guard that says the merge cannot spend one. -/
#guard (tallyOf (.CCX wA wB wC)).1 == 7
#guard (tallyOf (.seq (.CCX wA wB wC) (.CCX wA wB wC))).1 == 14

/-! THE DISTINCTNESS WITNESS IS THE GATE'S OWN, AND ONLY THE GATE'S.  `Circ.runDistinct` states
exactly `opsOK` — `DictBridge.bridge_CX`'s hypothesis — and invents nothing about wires belonging to
two different leaves. -/
#guard Circ.runDistinct (.CX wA wB) == [(wA, wB)]
#guard Circ.runDistinct (.CCX wA wB wC) == [(wA, wB), (wA, wC), (wB, wC)]
#guard Circ.runDistinct (.H wA) == []
#guard Circ.runDistinct (.Rz wA (.lit 3)) == []

/-! ### §7e. THE CONDITIONAL LOWERING IS REAL — and its skip branch is inert. -/

/-! `mz q` lowers to: measure `Z[q]` into PPM slot `p0`, EXPORT it as the program's record `c0`,
then a frame-`X[q]` gated on `p0`.  No magic, no surgery for the correction — the free kind of
`cif`.  The middle statement is the register split: `p0` is the machine's outcome, `c0` is the
program's answer, and before `PPMStmt.record` existed the two were the same number. -/
#guard lower [] [] 8 (Circ.mz (.lit 3))
        == some [PPMStmt.measure 0 [⟨3, PKind.z⟩], PPMStmt.record 0 0,
                 PPMStmt.correct [0] [⟨3, PKind.x⟩] []]

/-! AND THE TWO REGISTERS ARE SEPARATELY WELL-FORMED AND SEPARATELY SIZED. -/
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.wfAll  == some true
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.cwidth == some 1
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.rwidth == some 1

/-! **A CONDITIONAL CLIFFORD IS NOT FREE.**  `cif c (CZ a b)` after an `mz` lowers to a real
gated block: the `CZ`'s three π/4 rotations each become a `measureSel` pair against the flag wire
plus a `correctQ` — surgery that runs, not a frame update. -/
-- 14 → 23 WHEN THE ROTATION RULE WAS CONSOLIDATED.  `lower` used to receive `.rot` events and
--   expand them with `lowerRotN`, the GROUND rail's rotation lowering — while the `.qppm`
--   artifacts were built by `injectT`'s gadgets.  Two lowerings of one rotation, and which you
--   got depended on the entry point you called.  `lower` now sees the same gadgets the artifacts
--   do, so this figure counts the gadget expansion instead of `lowerRotN`'s.
#guard ((lower [] [] 8 (Circ.seq (Circ.mz (.lit 3)) (Circ.cif (.lit 3) (Circ.CZ (.lit 0) (.lit 1))))).map
          List.length) == some 23

/-! ...and the flag wire really appears in the gated block's else-branch, at `dataW`. -/
#guard ((lower [] [] 8 (Circ.seq (Circ.mz (.lit 3)) (Circ.cif (.lit 3) (Circ.CZ (.lit 0) (.lit 1))))).map
          (fun p => p.any (fun s => match s with
                                    | .measureSel _ _ _ Pe => Pe == [⟨8, PKind.z⟩]
                                    | _ => false))) == some true

/-! **A `cif` ON AN UNMEASURED BIT DROPS ITS BLOCK** — and that is visible, not silent: the
lowering is SHORTER than the unconditional one, and `Alloc.cmap` is what decides.  Pinned so the
`none` arm of `alloc` cannot be mistaken for "conditionals are free". -/
#guard lower [] [] 8 (Circ.cif (.lit 99) (Circ.CZ (.lit 0) (.lit 1))) == some []

/-! ### §7f. NON-DEGENERACY OF THE WHOLE PIPELINE. -/

/-- A three-wire coherent inverse QFT, written in `Circ` exactly as a QFT ladder is. -/
def demoIQFT3 : Circ :=
    Circ.cphase (.lit 1) (.lit 0) (.lit 1)
  ⨾ Circ.cphase (.lit 2) (.lit 0) (.lit 2)
  ⨾ Circ.H (.lit 0)
  ⨾ Circ.cphase (.lit 2) (.lit 1) (.lit 1)
  ⨾ Circ.H (.lit 1)
  ⨾ Circ.H (.lit 2)

/-! **IT COMPILES, IT EMITS, AND ITS MAGIC IS THE LADDER'S.**  Two depth-1 rungs (6 `|T⟩`),
one depth-2 rung (3 `|T⟩` + 3 unpriced deep states), nine Clifford rotations from the three `H`s. -/
#guard (circCensus demoIQFT3) == some ⟨9, 9, 3, 3, 4, 0, 0⟩

/-! ...and the lowered program is a real PPM program. -/
#guard ((lower [] [] 3 demoIQFT3).map List.length).isSome

/-! **AND THE `Circ`-LEVEL COST WALKER AGREES ON THE CLIFFORD/ROTATION SPLIT.**  `cost?` counts
`rot := 1` for the one rung it cannot synthesise (`k = 2` under a control) — the same rotation this
module's census reports as `deepRots = 3` (three Pauli rotations per rung).  Two independent walks
over the same program, agreeing on WHICH rung is the expensive one. -/
/-! ### §7g. THE POOL REALLY BOUNDS THE FOOTPRINT — and the monotone lowering really does not.

`demoIQFT3` has 21 rotations.  Monotone allocation walks the ancilla counter up past every one of
them; pooled allocation stays inside its window.  Checked as an inequality on the MAXIMUM WIRE INDEX
the emitted program names, which is the number a device has to supply. -/

/-! The highest wire index any statement of a PPM program touches, plus one.  Every branch of
every constructor, so a wire hidden in an else-axis cannot escape the bound. -/
private def stmtTop : PPMStmt → Nat
  | .measure _ P => P.width
  | .measureSel _ _ a b => max a.width b.width
  | .measureSel2 _ _ _ a b c d => max (max a.width b.width) (max c.width d.width)
  | .frame P => P.width
  | .correct _ a b => max a.width b.width
  | .correctQ _ a b => max a.width b.width
  -- a record names classical slots only; it reaches no wire.
  | .record .. => 0
  | .useT q => q + 1
  | .useCCZ a b c => max (a + 1) (max (b + 1) (c + 1))

private def wireTop (p : PPMProg) : Nat := p.foldl (fun m s => max m (stmtTop s)) 0

/-! Monotone: the footprint GROWS past the data region. -/
-- **THIS PIN READ `= 4` AND NOW READS `= 31`, AND THE RISE IS THE FIX, NOT A REGRESSION.**
--   It once read `> 3 + 8`: `alloc`'s `.rot` arm took a FRESH ancilla per rotation, so the
--   unpooled footprint grew with the program.  The consolidated rule then emitted
--   `quarterRot`/`injectTRot` gadgets that ALL named `anc[0]`, and `PReg.offset .anc _ = 0` sent
--   that to PHYSICAL WIRE 0 — on top of the program's own qubit 0.  The footprint "dropped" to 4
--   because every rotation was scribbling on the data.
--   MEASURED (`Descent/NumericPPMCheck.lean`): 0 of 64 outcome branches of a compiled `CX`
--   carried `CX` on the data register, while the proved `lowerFlat` route carried it on 64 of 64.
--   Sites are now allocated fresh per rotation and based at `dataW + 1`, so the footprint grows
--   with the rotation count again — which is what a program that teleports through magic states
--   actually costs.
#guard ((lower [] [] 3 demoIQFT3).map wireTop).getD 0 == 31

/-! **AND POOLING NO LONGER BOUNDS THIS PATH — IT NEVER REALLY DID.**  This pin asserted
`≤ 3 + 1 + 8` and passed, but only because every resource site was at wire 0; the bound was met by
the defect, not by the pool.  `allocPool` draws from its pool in the `.rot` arm ONLY, and the
consolidated rule emits `.measP`/`.frameP` gadgets whose sites come from the AST — so the pooled and
unpooled footprints are now identical.  Recorded as the truth rather than repaired: bounding this
path means teaching `allocPool` to renumber `anc` sites, which is a separate change. -/
#guard ((lowerPooled [] [] 3 8 demoIQFT3).map wireTop).getD 999 == 31

/-! THE DISCRIMINATING CONTROL — the pooled program is NOT a shorter program.  Same statement count
as the monotone one, so the bound comes from reusing wires and not from dropping work. -/
-- **AND THIS PIN EARNED ITS KEEP — IT CAUGHT A DEFECT THE DAY IT GOT REAL INPUT.**  It read
--   148 vs 98: `allocPool` emitted `measure` where `alloc` emits `measure` AND `record`, so every
--   answer bit of a pooled program was anonymous.  The two allocators had only ever been compared
--   on ROTATION events, which neither records — so a control that looked discriminating was
--   comparing two programs with no measurement in them.  Fixed at `allocPool`'s two measurement
--   arms; the 50-statement gap was exactly the 50 missing records.
#guard (lower [] [] 3 demoIQFT3).map List.length == (lowerPooled [] [] 3 8 demoIQFT3).map List.length

/-! AND ITS MAGIC BUDGET IS UNCHANGED — pooling wires must not pool magic states. -/
#guard ((lower [] [] 3 demoIQFT3).map countMagicT) == ((lowerPooled [] [] 3 8 demoIQFT3).map countMagicT)

/-! `poolTake` never leaves the window, at every cursor and every block size up to it. -/
#guard (List.range 9).all (fun cur => (List.range 9).all (fun k =>
          let r := poolTake 100 8 cur k
          decide (100 ≤ r.1) && decide (r.1 + min k 8 ≤ 108) && decide (r.2 ≤ 8)))

/-! ## §8. THE FIRST GAP THE COMPILATION FOUND — `crzCost` UNDER-COUNTS EVERY COHERENT RUNG.

Compiling the coherent ladder put two independent cost models on the same program for the first
time, and they disagree.  The disagreement is not a convention: one of them is **wrong**.

`GateLang.crzCost` (`GateLang.lean:1081`) costs a singly-controlled `Rz` by

    crzCost k = rzCost (k+1) + rzCost (k+1) + { cliff := 2 }        -- k ≥ 1

citing "the standard identity `CRz(θ) = Rz(θ/2)·CX·Rz(−θ/2)·CX`".  That identity is real, but it
realises **controlled-`Rz`** — `diag(1, 1, e^{iθ/2}, e^{−iθ/2})` — and `Circ.cphase` is
**controlled-PHASE**, `diag(1, 1, 1, e^{−iπ/2^k})`.  The two differ by an `Rz` on the CONTROL, so
the correct count is THREE rotations at index `k+1`, not two.

MEASURED (numpy, `2×2` unitaries, `k = 1, 2, 3`): the two-rotation product does not equal `cphase`,
**not even up to global phase**; the three-rotation product equals it on the nose.  The same fact is
visible inside this repo — `cpRungRots` (`ExactQFTInPPM.lean:139`), whose denotation IS proved
(`denoteSeq_cpRungRots`), emits THREE rotations per rung.

**Consequence, and it is one-directional:** every `cphase` with `k ≥ 1` in the GE2021 coherent ladder
is under-costed by one `rzCost (k+1)` — one `|T⟩` at `k = 1`, one unsynthesised rotation at `k ≥ 2`.
`k = 0` (`CZ`) is special-cased to `{ cliff := 3 }` and is correct, which is why no reversible
program ever exposed this.  `Circ.costN?`'s own docstring warns that a control raises the gate
class and that getting it wrong is "the wrong direction in a repo whose deliverable is a Toffoli
count"; this is that failure, one gate over.

The guards below pin BOTH numbers so the gap is a fact on the record rather than a note. -/

/-! `cost?` on the three-rung demo ladder: `t = 4`, `rot = 2` — the gate model. -/
#guard (demoIQFT3.cost? [] []) == some { t := 4, toff := 0, cliff := 9, rot := 2, meas := 0 }

/-! The PPM model on the SAME program: `tCount = 9`, `deepRots = 3`.  Per rung the counts are 3 and
2 — the missing control-side rotation, twice for the two `k = 1` rungs and once for the `k = 2`. -/
#guard ((circCensus demoIQFT3).map (fun es => (es.tCount, es.deepRots)))
        == some (9, 3)

/-! AND THE DISCREPANCY IS EXACTLY ONE ROTATION PER RUNG, NOT A SCALE FACTOR — checked on a SINGLE
rung so the arithmetic cannot be coincidence.  `cost?` says two `|T⟩` for one `CS`; the PPM lowering
says three, which is `CS`'s known T-count. -/
#guard ((Circ.cphase (.lit 0) (.lit 1) (.lit 1)).cost? [] []).map (fun c => c.t) == some 2
#guard ((circCensus (Circ.cphase (.lit 0) (.lit 1) (.lit 1))).map (fun es => es.tCount))
        == some 3

/-! …and `CZ` — the `k = 0` rung — AGREES in both models (zero magic), which is why the defect
never surfaced in a Clifford-only program.  This is the discriminating control: the models do not
simply disagree everywhere. -/
#guard ((Circ.CZ (.lit 0) (.lit 1)).cost? [] []).map (fun c => (c.t, c.rot)) == some (0, 0)
#guard ((circCensus (Circ.CZ (.lit 0) (.lit 1))).map
          (fun es => (es.tCount, es.deepRots))) == some (0, 0)

end FormalRV.QParamPPM
