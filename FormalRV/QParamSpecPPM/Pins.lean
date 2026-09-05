/-
  FormalRV.QParamSpecPPM.Pins
  ───────────────────────────
  **THE SOURCE-BOUND QParamPPM CORPUS — and the controls that make the binding mean something.**

  Each constant below IS the parse of its `.qppm` file, not a Lean term resembling it.

  ## What the controls establish, and why each is needed

  * §1 pins each program's SHAPE by `rfl` — a `qppm_def` that silently produced `.nop` would
    satisfy any theorem that never pinned it.
  * §2 pins that the RESOURCE line is checked: `specPPMCostOK` is `true` on the corpus, and the
    ⚠ negative controls below were RUN (not asserted) — perturbing `meas: 1 → 2` and
    `stmts: 2 → 5` in `20_ZZmerge.qppm` each made it `false`, and restoring made it `true`.
  * §3 pins `refusals = 0` — a resource claim about a silently-truncated program is worthless, and
    `refusals` is the counter that exists to make truncation visible.

  ⚠ **STALENESS.**  Editing a `.qppm` changes nothing Lake tracks.  The controls above were run
  with a CONTENT change to this file each time, which is the only sound way to know the binding is
  live rather than replayed.
-/
import FormalRV.QParamSpecPPM.FromQppm

namespace FormalRV.QParamSpecPPM

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog

qppm_def zzMerge from "FormalRV/Examples/QParamPPM/20_ZZmerge.qppm"

/-! ## §1. The parse has exactly the shape the file spells.

`measure Z[a] Z[b] -> c[0]` then `when c[0]: frame X[b]` — a joint measurement and its
outcome-conditioned frame, which is what a lattice-surgery merge IS. -/

theorem zzMerge_shape :
    zzMerge =
      .app (.measP [⟨.var "a", PKind.z, .q⟩, ⟨.var "b", PKind.z, .q⟩] ⟨.lit 0, .c⟩)
           (.cond ⟨.lit 0, .c⟩ (.frameP [⟨.var "b", PKind.x, .q⟩])) := rfl

/-- ★ It is not the empty program — the failure mode a silent parser would produce. -/
theorem zzMerge_is_not_nop : zzMerge ≠ .nop := by
  rw [zzMerge_shape]; exact fun h => by cases h

/-! ## §2. The resource line is CHECKED against the lowered program.

⚠ `magicCCZ: 0` in the file is EVIDENCE OF NOTHING — nothing in the `Circ → PPM` arrow emits
`.useCCZ`, so the key is refusal-satisfiable (`REFACTOR_PLAN_LOWER_LAYERS.md` §3.6 D5).  It is
written for completeness and must not be read as a claim. -/

/-! At `a = 0, b = 1` the program lowers to one measurement and one correction.
⚠ `#guard`, not `rfl`: `alloc` is `partial`, so the lowering does not reduce definitionally.
That is the honest instrument here, not a weaker one. -/
def zzBare : QppmFile := { prog := zzMerge }
#guard costOf (lowerAt zzBare [("a", 0), ("b", 1)] 4) == ⟨1, 1, 0, 0, 3⟩

/-! ★ THE THREE STATEMENTS ARE THE TWO REGISTERS.  One PPM outcome slot (`p0`), one exported
program record (`c0`), one outcome-conditioned frame — and the two widths are counted apart. -/
#guard (lowerAt zzBare [("a", 0), ("b", 1)] 4).map PPMStmt.rbinds == [0, 1, 0]
#guard PPMProg.cwidth (lowerAt zzBare [("a", 0), ("b", 1)] 4) == 1
#guard PPMProg.rwidth (lowerAt zzBare [("a", 0), ("b", 1)] 4) == 1
#guard PPMProg.wfAll  (lowerAt zzBare [("a", 0), ("b", 1)] 4) == true

/-! ★★ AND THE FILE'S OWN `resource` LINE IS SATISFIED — the whole point of the spec language.

⚠ `zzSpec` USED TO HAND-TRANSCRIBE THAT LINE into Lean (`resource? := some [("meas","1"), …]`)
because `qppm_def` binds only `f.prog`.  A hand-written obligation is not the file's obligation:
editing the `.qppm`'s `resource` line would not have changed this check by one character.  Bound
whole now, so the numbers below are READ FROM THE TEXT. -/
qppm_file_def zzSpec from "FormalRV/Examples/QParamPPM/20_ZZmerge.qppm"

#guard specPPMCostOK zzSpec [("a", 0), ("b", 1)] 4 == true
/-! ★ and the binding really carried the five keys, rather than defaulting to "claims nothing". -/
#guard resourceKeysPresent zzSpec == ["meas", "correct", "magicT", "magicCCZ", "stmts"]

/-! ⚠ AND IT FAILS ON A WRONG NUMBER — run, not asserted. Without this the check is vacuous. -/
def zzSpecWrong : QppmFile := { zzSpec with resource? := some [("meas","2")] }
#guard specPPMCostOK zzSpecWrong [("a", 0), ("b", 1)] 4 == false

/-! ## §3. Nothing was dropped.

`refusals` counts the statements the lowering would DISCARD.  A resource claim about a truncated
program is worthless, so this is the companion every count needs. -/

#guard refusalsAt zzBare [("a", 0), ("b", 1)] == 0

/-! ## §4. ⚠⚠★★★ THE GADGET PATH — WHICH NOTHING ABOVE TOUCHES.

`zzMerge` is a call-free program, so §§1–3 exercise `QParamPPMAST.events` and never once elaborate a
`.call`.  Phase L0's entire point is the `.call`, and it was checked by nothing.  Measured before
this section existed, on `40_GadgetLoop.qppm` at `n = 3`:

  | | stmts | meas | correct | `refusalsAt` |
  |---|---|---|---|---|
  | shipped `lowerAt` (via `events`) | **0** | 0 | 0 | **0** |
  | with the file's own gadgets      | 6 | 3 | 3 | 0 |

The whole program vanished — its only statement is a gadget call inside a loop — and the counter
that exists to make truncation visible reported ZERO, because `refusals` takes a `List Event` and
an unresolved call produces no events to count.  Both halves are now fixed (`Spec.lean`'s
`lowerAt`/`refusalsAt`, and `callRefusals` in `Descent/QParamPPM.lean`), and this section is what
holds them fixed.

★ THE FILE IS BOUND WHOLE (`qppm_file_def`), so the `resource` line checked below is the ONE IN
THE `.qppm`, not a copy of it transcribed into Lean. -/

qppm_file_def gadgetLoop from "FormalRV/Examples/QParamPPM/40_GadgetLoop.qppm"

/-! The `gadget` block survived the binding — the field `qppm_def` used to drop. -/
#guard gadgetLoop.gadgets.map (·.name) == ["zzm"]

/-! ★ The program is a LOOP CONTAINING A CALL, not an inlined body: the call is still in the AST.
Against an EMPTY environment the counter sees one unresolvable call PER TRIP — `n = 3` ⇒ 3.  That
it scales with the loop is itself the evidence that the call survived into the AST rather than
being inlined away at parse time. -/
#guard (FormalRV.QParamPPM.QParamPPMAST.callRefusals [] [("n", 3), ("base", 0)] []
          gadgetLoop.prog) == 3

/-! ★★ AND WITH THE FILE'S OWN GADGET ENVIRONMENT, NOTHING IS DROPPED. -/
#guard refusalsAt gadgetLoop [("n", 3), ("base", 0)] == 0

/-! ★★★ THE FILE'S OWN `resource` LINE — `meas: n, correct: n` — IS SATISFIED AT `n = 3`.
This is the first `.qppm` obligation in the tree that runs through a `.call`. -/
#guard specPPMCostOK gadgetLoop [("n", 3), ("base", 0)] 16 == true

/-! ⚠ AND IT IS NOT VACUOUS: the file WRITES the four keys it is checked on. -/
#guard resourceKeysPresent gadgetLoop == ["meas", "correct", "magicT", "magicCCZ"]

/-- ⚠⚠ THE NEGATIVE CONTROL, RUN NOT ASSERTED — with the gadget environment EMPTIED, the call no
longer resolves, the program lowers to nothing, and BOTH the refusal counter and the resource check
must say so.  Without this the two fixes above could regress to the shipped behaviour silently. -/
def gadgetLoopNoEnv : QppmFile := { gadgetLoop with gadgets := [] }
#guard refusalsAt gadgetLoopNoEnv [("n", 3), ("base", 0)] == 3
#guard specPPMCostOK gadgetLoopNoEnv [("n", 3), ("base", 0)] 16 == false

/-! ## §5. ⚠ `forRangeDown` — `eventsIn` DISAGREED WITH `events`, WITH NO `.call` INVOLVED.

`events` reverses the trip list (`for n > k >= 0:` runs `k = n-1` first); `eventsIn` did not.
Measured on a three-trip descending loop of `measure Z[k]`: `events` gave wires `[2,1,0]` and
`eventsIn` gave `[0,1,2]`.  `Shor.prog` is the file that uses `forRangeDown`.  The four
`paramPPM = groundPPM` guards in `QParamPPM.lean` ride on `events` and could not see it. -/

def descendPin : FormalRV.QParamPPM.QParamPPMAST :=
  .forRangeDown "k" (.lit 3) (.meas (.var "k") (.var "k"))

#guard (FormalRV.QParamPPM.QParamPPMAST.eventsIn [] [] [] 0 descendPin).filterMap
         (fun e => match e with
                   | FormalRV.QParamPPM.Event.meas q _ => some q
                   | _ => none) == [2, 1, 0]


/-! ## ★★ THE THREE PPM PASSES, PINNED.

`compileGates` turns a gate leaf into the Pauli rotations it IS; `synthesise` separates closed
angles (already Clifford+T) from parametric ones (which become `ppmRot`); `magicCount` prices the
π/8 rotations parametrically. -/

section PPMPasses
open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang FormalRV.Descent

/-! ★ A CNOT IS THREE π/4 ROTATIONS -- Clifford, no magic.  This is `GateDictionary.cnotGate`
symbolically, and its ground twin is verified by `gateRots_countPi8`. -/
#guard (gateRotsSym (.CX (.var "a") (.var "b"))).length == 3
#guard ((gateRotsSym (.CX (.var "a") (.var "b"))).map (fun r => r.exp.eval [] [])) == [2, 2, 2]
#guard (gateToPPM (.CX (.var "a") (.var "b"))).magicCount.eval [] [] == 0

/-! ★★ A TOFFOLI IS SEVEN π/8 ROTATIONS PLUS CLIFFORDS -- T-count 7, the figure
`Gate.tcount` gives, now VISIBLE in the artifact instead of hidden inside `gate CCX`. -/
#guard (gateToPPM (.CCX (.var "a") (.var "b") (.var "c"))).magicCount.eval [] [] == 7
#guard ((gateRotsSym (.CCX (.var "a") (.var "b") (.var "c"))).filter
          (fun r => r.exp.eval [] [] == 3)).length == 7

/-! ⚠⚠ `isPrimitive` IS BY VALUE, NOT BY CONSTRUCTOR.  `rzRotSym` builds `exp = k+1`, so a Clifford
rotation arrives as `.add (.lit 0) (.lit 2)` -- a CONSTANT that is not a `.lit`.  Matching the
constructor misclassified 495 corpus rotations as parametric. -/
#guard (⟨false, .add (.lit 0) (.lit 2), [⟨.var "q", .z, .q⟩]⟩ : RotSym).isPrimitive == true
#guard (⟨false, .lit 3, [⟨.var "q", .z, .q⟩]⟩ : RotSym).isPrimitive == true
#guard (⟨false, .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩ : RotSym).isPrimitive == false

/-! ★ SO A CLOSED ANGLE COMPILES TO ITS CONCRETE GADGET and a parametric one to a `ppmRot`.
Without both lines a rule that converted everything, or nothing, would pass.

⚠ THE FIRST LINE USED TO READ "survives `synthesise` as a `.rot`".  There is no intermediate to
survive into now — `rotToPPM` takes the leaf all the way — so the discriminating statement is the
STRONGER one: the closed π/4 is exactly the `|Y+⟩` gadget, constructor for constructor. -/
#guard (rotToPPM (.lit 0) ⟨false, .add (.lit 0) (.lit 2), [⟨.var "q", .z, .q⟩]⟩)
        == quarterRot (.lit 0) 0 1 ⟨false, .add (.lit 0) (.lit 2), [⟨.var "q", .z, .q⟩]⟩
#guard (match (rotToPPM (.lit 0) ⟨false, .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩) with
        | .ppmRot _ _ _ _ _ _ _ _ => true | _ => false)

/-! ⚠⚠ **AND THE SIGN IT WAS BUILT WITH IS THE SIGN IT CARRIES** — defect R1.  This pin bound
seven wildcards and discarded every field, so it was green while `ppmRotSynth` threw `r.neg`
away.  Binding the bit is what makes it a test of the repair rather than of the constructor. -/
#guard (match (rotToPPM (.lit 0) ⟨true, .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩) with
        | .ppmRot b _ _ _ _ _ _ _ => b | _ => false)
#guard (match (rotToPPM (.lit 0) ⟨false, .add (.var "k") (.lit 1), [⟨.var "q", .z, .q⟩]⟩) with
        | .ppmRot b _ _ _ _ _ _ _ => !b | _ => false)

/-! ★★ A LOOP'S MAGIC IS ITS TRIP COUNT TIMES ITS BODY'S -- parametric, not unrolled.  A count
that ignored the loop would read 7 here instead of `n·7`. -/
#guard ((QParamPPMAST.forRange "i" (.lit 0) (.var "n")
          (gateToPPM (.CCX (.var "a") (.var "b") (.var "c")))).magicCount).pretty
        == "n·7"   -- ★ `(n-0)·7` folded to `n·7`: the fold reaches INSIDE the trip count

/-! ⚠⚠ AND THE `call` ARM IS A KNOWN UNDER-COUNT, pinned so it cannot be mistaken for a total.
A callee consumes magic too; resolving it needs the gadget environment, and for a RECURSIVE gadget
that is a recurrence rather than a lookup. -/
#guard (QParamPPMAST.call "g" [.var "n"] MapExpr.idM).magicCount.eval [] [] == 0

end PPMPasses


/-! ## ★★ T-INJECTION: THE π/8 ROTATION CONSUMES A PREPARED STATE AT A NAMED SITE. -/

section TInjection
open FormalRV.Shor.Program.GateLang FormalRV.Descent

private def t8 : RotSym := ⟨false, .lit 3, [⟨.var "d", PKind.z, .q⟩]⟩

private def dZ : List PFactorS := [⟨.var "d", PKind.z, .q⟩]

/-! ★ THE GADGET, WRITTEN OUT.  Pinning the SHAPE (not just a count) is what stops the pass from
being "some block that mentions a magic state".

⚠⚠ THIS PIN CHANGED WHEN THE π/4 ARM WAS REPAIRED, and the OLD shape is the defect: it read
`.cond m[0] (.frameC ⟨false, 2, …⟩)`, and `events`/`eventsIn` map `.frameC _ => []`, so **half of
every T-injection lost its S-correction on the way to the ground layer**.  The correction is now
the measurement gadget `quarterRot`, every piece of which survives lowering.

★ AND THE `measure X anc` MOVED AHEAD OF THE CORRECTION.  That measurement is what FREES the
ancilla site.  Legal because the two commute on disjoint support -- validated, not asserted
(`validate_ppm_quarter_arm.py` §C 360/360, §E worst entanglement defect 8.9e-16).

⚠⚠ **THE "SO THE S-CORRECTION REUSES THE SITE" HALF OF THAT CLAIM IS WITHDRAWN (2026-08-31).**
Freeing a site makes reuse legal ONLY if the site is RE-PREPARED before its next use -- and
`events` maps `.prepMagic _ _ => []`, so on the ground rail it never is.  Reusing was therefore
not an economy, it was a wrong program: measured in `Descent/NumericPPMCheck.lean`, a compiled
`CX` carried `CX` on 0 of its 64 outcome branches.  Each injection now takes THREE distinct sites
(`rotAncSlots`): the `|T>` and one `|Y+>` per S-correction. -/
#guard (rotToPPM (.lit 0) t8) ==
  .app (.prepMagic .tState (.lit 0))
  (.app (.measP [⟨.var "d", PKind.z, .q⟩, ⟨.lit 0, PKind.z, .anc⟩] ⟨.lit 0, .m⟩)
  (.app (.measP [⟨.lit 0, PKind.x, .anc⟩] ⟨.lit 1, .m⟩)
  (.app (.cond ⟨.lit 1, .m⟩ (.frameP dZ))
        (.cond ⟨.lit 0, .m⟩ (quarterRot (.add (.lit 0) (.lit 1)) 2 3 ⟨false, .lit 2, dZ⟩)))))

/-! ⚠⚠⚠ **AND THE NEGATIVE π/8 ROTATION GETS AN EXTRA, UNCONDITIONAL `S†`.**

`|T>` is prepared whatever the sign, so the gadget performs `exp(-iπP/8)`; letting `r.neg` enter
only as the SIGN of the S-correction -- which is what the old code did -- fixes nothing, because
`cond m[0]` fires on the branch that is already `T†` and leaves the `T` branch alone.  Measured
(`validate_ppm_quarter_arm.py` §F): the old shape matched the target on **0 of 120** branches at
`neg = true`, with Born probabilities summing to exactly 1 on every one, so no normalisation check
could see it.  **108 of the corpus's 252 T-injections are negative.**

★ `exp(-iπP/8)·exp(+iπP/4) = exp(+iπP/8)`, so one unconditional `S†` after the positive injection
is the whole repair.  §F: 480/480. -/
#guard (rotToPPM (.lit 0) ⟨true, .lit 3, dZ⟩) ==
  .app (.prepMagic .tState (.lit 0))
  (.app (.measP [⟨.var "d", PKind.z, .q⟩, ⟨.lit 0, PKind.z, .anc⟩] ⟨.lit 0, .m⟩)
  (.app (.measP [⟨.lit 0, PKind.x, .anc⟩] ⟨.lit 1, .m⟩)
  (.app (.cond ⟨.lit 1, .m⟩ (.frameP dZ))
  (.app (.cond ⟨.lit 0, .m⟩ (quarterRot (.add (.lit 0) (.lit 1)) 2 3 ⟨false, .lit 2, dZ⟩))
        (quarterRot (.add (.lit 0) (.lit 2)) 4 5 ⟨true, .lit 2, dZ⟩)))))

/-! ⚠ AND THE TWO SIGNS ARE DIFFERENT PROGRAMS.  A pin that passed for both would be pinning
nothing -- this is the negative control for the one above. -/
#guard (rotToPPM (.lit 0) t8) != (rotToPPM (.lit 0) ⟨true, .lit 3, dZ⟩)

/-! ★★ A `π/2` CLIFFORD BECOMES A **PAULI FRAME UPDATE**, NOT A ROTATION.  PPM has no rotation
instruction, and at `π/2` the rotation IS the Pauli, so a frame update says exactly the right
thing and costs nothing. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 1, dZ⟩) == .frameP dZ

/-! ⚠⚠⚠ **AND `π/4` BECOMES A MEASUREMENT GADGET, NOT A `frameC` — THIS IS THE HEADLINE REPAIR.**

The arm used to read `.frameC r`.  `events`/`eventsIn` both carry `| .frameC _ => []`, so the
instruction had NO ground form and every Clifford in the corpus vanished on the way down: a `CX` is
three π/4 rotations and an `H` is three more.  Measured on DJ at `n = 3`: **12 Cliffords in, 0
out** — while `refusals` and `callRefusals` both reported CLEAN, because each takes a `List Event`
and a dropped `frameC` produces no event to count.

★ A CLIFFORD IN PPM IS A MEASUREMENT.  Every piece of the gadget below survives lowering. -/
#guard (rotToPPM (.lit 0) ⟨true, .lit 2, dZ⟩) == quarterRot (.lit 0) 0 1 ⟨true, .lit 2, dZ⟩
#guard (rotToPPM (.lit 0) ⟨true, .lit 2, dZ⟩) ==
  .app (.prepMagic .yState (.lit 0))
  (.app (.measP [⟨.var "d", PKind.z, .q⟩, ⟨.lit 0, PKind.z, .anc⟩] ⟨.lit 0, .m⟩)
  (.app (.measP [⟨.lit 0, PKind.x, .anc⟩] ⟨.lit 1, .m⟩)
  (.app (.cond ⟨.lit 0, .m⟩ (.frameP dZ))
  (.app (.cond ⟨.lit 1, .m⟩ (.frameP dZ))
        (.frameP dZ)))))          -- ⚠ the trailing unconditional frame IS the `neg` arm

/-! ⚠ THE `neg` ARM IS LOAD-BEARING: `exp(+iπP/4) ≐ exp(-iπP/4)·P`, so the positive rotation must
NOT carry that trailing frame.  380 of the corpus's 1032 S-type rotations are negative. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 2, dZ⟩) != (rotToPPM (.lit 0) ⟨true, .lit 2, dZ⟩)

/-! ⚠⚠ **NO `frameC` SURVIVES THE PASS — the property the whole repair exists to establish.**
`frameRefusals` (`QParamSpecPPM/Spec.lean`) counts exactly what the ground lowering would drop. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 1, dZ⟩).needsCliffordFrame == false
#guard (rotToPPM (.lit 0) ⟨false, .lit 2, dZ⟩).needsCliffordFrame == false
#guard (rotToPPM (.lit 0) ⟨true,  .lit 2, dZ⟩).needsCliffordFrame == false
#guard (rotToPPM (.lit 0) t8).needsCliffordFrame == false
#guard (rotToPPM (.lit 0) ⟨true, .lit 3, dZ⟩).needsCliffordFrame == false
/-! ★ and the detector is shown SEEING one, so the five `false`s above are a result and not the
answer of a check that never looks. -/
#guard (QParamPPMAST.frameC ⟨false, .lit 2, dZ⟩).needsCliffordFrame == true

/-! ⚠⚠ **`|Y+>` IS NOT MAGIC.**  The π/4 gadget consumes a `|Y+>` ancilla, which is a STABILISER
state -- a Clifford makes one from `|0>` and no factory is involved.  Charging for it would invent
magic the program never drew: the corpus has 1032 S-type rotations, so it would roughly TRIPLE
every T count.  ★ The discrimination is on the SPECIES (`MagicSpecies.isMagic`), never on the
`prepMagic` constructor. -/
#guard MagicSpecies.isMagic .tState == true
#guard MagicSpecies.isMagic .cczState == true
#guard MagicSpecies.isMagic .yState == false
#guard (QParamPPMAST.prepMagic .yState (.lit 0)).magicCount.eval [] [] == 0
#guard (QParamPPMAST.prepMagic .tState (.lit 0)).magicCount.eval [] [] == 1
#guard ((QParamPPMAST.prepMagic .yState (.lit 0)).countsWith []).magicT.eval [] [] == 0
#guard ((QParamPPMAST.prepMagic .tState (.lit 0)).countsWith []).magicT.eval [] [] == 1
/-! ★ SO A π/4 ROTATION STILL COSTS NO MAGIC -- it costs MEASUREMENTS, which is the true statement
the `frameC` erased.  ⚠ Before the repair this was 0 magic and 1 frame; it is now 0 magic and
**2 measurements**, and every `resource` line in the corpus moved accordingly. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 2, dZ⟩).magicCount.eval [] [] == 0
#guard (((rotToPPM (.lit 0) ⟨false, .lit 2, dZ⟩).countsWith []).meas).eval [] [] == 2

/-! ★ SO NOTHING THE PASS TOUCHES LEAVES A ROTATION BEHIND -- the property the emitter gates on. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 1, [⟨.var "d", PKind.z, .q⟩]⟩).strayRots.isEmpty
#guard (rotToPPM (.lit 0) ⟨true,  .lit 2, [⟨.var "d", PKind.z, .q⟩]⟩).strayRots.isEmpty
#guard (rotToPPM (.lit 0) t8).strayRots.isEmpty
#guard (QParamPPMAST.rot t8).strayRots.length == 1

/-! ★★ THE COUNT IS INVARIANT.  Before the pass the demand is carried by π/8 rotations, after it
by prepared states.  If `prepMagic` scored 0, injection would look like it REMOVED the cost. -/
#guard (QParamPPMAST.rot t8).magicCount.eval [] [] == 1
#guard (rotToPPM (.lit 0) t8).magicCount.eval [] [] == 1

/-! ⚠⚠ **THE LOAD-BEARING ONE.**  A call's `@ shift(k)` offsets every `q` site and NO `anc` site.
Put the injection ancilla in `q` and a gadget invoked under a shift moves its ancilla by `k` --
into another gadget's data.  Both halves are pinned: the data factor MOVES, the resource factor
DOES NOT. -/
#guard ((RotSym.eval [] [] 40 ⟨false, .lit 3,
          [⟨.lit 2, PKind.z, .q⟩, ⟨.lit 0, PKind.z, .anc⟩]⟩).axis.map (fun f => f.qubit))
       == [0, 42]

/-! ★ AND THE SUBSTITUTION PRESERVES THE REGISTER -- a gadget call rewrites indices, never
the register a site lives in. -/
#guard ((rotToPPM (.lit 0) t8).substE [("d", .lit 9)]).nonCliffordT.isEmpty

/-! ★ AFTER INJECTION THE PROGRAM USES THE `m` REGISTER, and a consumer that grounds it must bind
`mBase` first or the outcome bits land on top of the records. -/
#guard (rotToPPM (.lit 0) t8).needsMBase == true
/-! ⚠⚠ **AND NOW A π/4 ROTATION NEEDS IT TOO** — it did not before.  The π/4 arm used to be a
single `frameC`, which reads no outcome; it is now a measurement gadget with two `m` sites.  So
**every Clifford-bearing program in the corpus needs `mBase` bound**, where previously only the
magic-bearing ones did.  A consumer that grounds one without binding it lands the outcome bits on
top of the records. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 2, [⟨.var "d", PKind.z, .q⟩]⟩).needsMBase == true
/-! ★ THE CONTRAST IS NOW `π/2`, the only rotation depth that still lowers to a bare frame. -/
#guard (rotToPPM (.lit 0) ⟨false, .lit 1, [⟨.var "d", PKind.z, .q⟩]⟩).needsMBase == false

/-! ⚠ AND `mBase` REALLY MOVES THE BIT.  Unbound it is 0 -- the collision `needsMBase` guards. -/
#guard (⟨.lit 1, .m⟩ : CSite).eval [] [("mBase", fun _ => 64)] == 65
#guard (⟨.lit 1, .m⟩ : CSite).eval [] [] == 1
#guard (⟨.lit 1, .c⟩ : CSite).eval [] [("mBase", fun _ => 64)] == 1

end TInjection


/-! ## ★★ THE PARAMETRIC RESOURCE COUNT, AND THE TWO HOLES IT MUST REPORT. -/

section Counts
open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang FormalRV.Descent

private def gInner : PPMGadget := ⟨"inner", ["a"], QParamPPMAST.measP [⟨.var "a", PKind.z, .q⟩] ⟨.lit 0, .m⟩⟩
private def gOuter : PPMGadget :=
  ⟨"outer", ["n"], QParamPPMAST.forRange "i" (.lit 0) (.var "n") (.call "inner" [.var "i"] MapExpr.idM)⟩

/-! ★ A CALL IS RESOLVED THROUGH THE MEMO -- the callee counted once, its ARGUMENTS substituted.
Scoring a call 0 is what made `20_Grover`'s top level read `0 magic`. -/
#guard ((QParamPPMAST.call "inner" [.lit 5] MapExpr.idM).countsWith (buildMemo [gInner])).meas.pretty == "1"
#guard (((QParamPPMAST.call "outer" [.var "w"] MapExpr.idM).countsWith
          (buildMemo [gInner, gOuter])).fold).meas.pretty == "w"

/-! ⚠⚠ **A FORWARD REFERENCE NEEDS THE FIXPOINT.**  Declared in the other order, ONE pass scores
the call 0 -- a plausible number, not an error.  This is `40_Lookup`, whose whole magic count read
zero because `unaryQROMCoh` is declared before the `unaryQROMSegCoh` it calls. -/
#guard (((QParamPPMAST.call "outer" [.var "w"] MapExpr.idM).countsWith
          (buildMemo [gOuter, gInner])).fold).meas.pretty == "w"
#guard (((QParamPPMAST.call "outer" [.var "w"] MapExpr.idM).countsWith
          (memoPass [gOuter, gInner] [])).fold).meas.pretty == "0"

/-! ★★ AND RECURSION IS FOUND IN THE CALL GRAPH, NOT IN THE MEMO.  After the fixpoint a
recursive gadget IS in the memo, so no call looks unresolved -- what the memo holds for it is a
BOUNDED UNROLLING.  Both directions pinned: the recursive one is named, the plain one is not. -/
#guard recursiveGadgets [gInner, gOuter] == []
#guard recursiveGadgets
        [⟨"loopy", ["n"], QParamPPMAST.call "loopy" [.var "n"] MapExpr.idM⟩] == ["loopy"]
#guard (recursiveGadgets
        [ ⟨"a", [], QParamPPMAST.call "b" [] MapExpr.idM⟩
        , ⟨"b", [], QParamPPMAST.call "a" [] MapExpr.idM⟩ ]).length == 2   -- MUTUAL recursion too

/-! ⚠ A BRANCH IS THE **SUM**, NOT THE MAX -- this is a resource CEILING, and which arm runs is
not known until the outcome is. -/
#guard ((QParamPPMAST.ite (.isZero (.var "x"))
           (QParamPPMAST.measP [⟨.lit 0, PKind.z, .q⟩] ⟨.lit 0, .m⟩)
           (QParamPPMAST.measP [⟨.lit 1, PKind.z, .q⟩] ⟨.lit 0, .m⟩)).countsWith []).meas.pretty == "1+1"

/-! ★ A FRAME UPDATE IS COUNTED AS A FRAME AND NOT AS A MEASUREMENT: it is classical, and the
whole point of removing the rotations was that it costs no physical operation. -/
#guard ((QParamPPMAST.frameC ⟨false, .lit 2, [⟨.lit 0, PKind.z, .q⟩]⟩).countsWith []).meas.pretty == "0"
#guard ((QParamPPMAST.frameC ⟨false, .lit 2, [⟨.lit 0, PKind.z, .q⟩]⟩).countsWith []).frame.pretty == "1"

end Counts

end FormalRV.QParamSpecPPM
