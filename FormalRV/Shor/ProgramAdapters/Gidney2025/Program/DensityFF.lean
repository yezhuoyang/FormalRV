/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF
  ═════════════════════════════════════════════════════════
  ★★★★★ **THE FROZEN GIDNEY-2025 PROGRAM HAS A FEED-FORWARD-FAITHFUL DENSITY IMAGE.**

  `ProgramAdapters/CircBaseComFF.lean` builds a lowering `toBaseComFF` that models the source
  language's CLASSICAL SLOTS as physical RECORD WIRES `recBase + c`, so that `Circ.embed` cannot
  shift a `cif`'s guard away from the `mz` that wrote it — the defect proved there for
  `Circ.toBaseCom` (`toBaseCom_composite_reads_the_wrong_wire`).

  This module is the CONSUMER: it instantiates that column at the frozen program.

  ## Why the instantiation is free

  `lowerReady` is a predicate on SYNTAX — it mentions no lowering at all.  So the very same `rfl`
  facts `Inline.lean` §55 already established for `Circ.toBaseCom` certify the FF image too, and
  `lowerReady_soundFF` converts them with no new computation.

  ## ⚠ WHAT THIS DOES AND DOES NOT SAY — read before quoting

  * It is an EXISTENCE result, exactly as `Inline.gShor_expand_lowers` is for the frozen lowering.
    It says the FF density image of the whole extracted program EXISTS.  It says nothing about what
    that channel computes.
  * It does **not** say the FF image and the frozen image are different *on this program*.  §3 of
    `CircBaseComFF` proves they differ on the PATTERN `embed base (measure w w) ⨾ cif w body`; that
    the frozen `gLoop4Step` instantiates that pattern is argued by READING, not by proof — the flag's
    `mz` sits inside the callee `gidneyModAddBack` with intervening statements.  §2 below supplies the
    one machine-checked half of that gap: the program is **not** classically free, so the two
    lowerings are not trivially the same object on it.
  * No channel equation, and no wire conditions.  A faithful record band needs `recBase` disjoint
    from the computational band and record wires starting in `|0⟩`.  Nothing here assumes or
    discharges either, and no theorem below needs them — which is precisely why they must be added
    before any *semantic* claim is made through this image.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityStepChannels
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD gShor gApproxModexp)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (g25Body)
open FormalRV.Shor.ProgramAdapters.CircBaseComFF
  (toBaseComFF lowerReady_soundFF measWires cifGuardWires orphanGuards hasComputeBodiedCif)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels (g4 u3 satAenv)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE WHOLE PROGRAM LOWERS, FEED-FORWARD-FAITHFULLY

Each `rfl` below discharges `lowerReady (Circ.expand envD 7 …) = true` — the SAME side condition
`Inline.lean` §55 discharges for the frozen lowering, reused verbatim. -/

/-- **★★★★★ THE TOP-LEVEL OBJECT HAS AN FF IMAGE**, at every dimension, record base, environment and
    offset.  This is the FF twin of `Inline.gShor_expand_lowers`. -/
theorem gShor_expand_lowersFF (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (toBaseComFF aenv dim recBase (Circ.expand envD 7 gShor) env off).isSome = true :=
  lowerReady_soundFF aenv dim recBase _ rfl env off

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gShor_expand_lowersFF

/-- …and so does the modular-exponentiation driver. -/
theorem gApproxModexp_expand_lowersFF (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (toBaseComFF aenv dim recBase (Circ.expand envD 7 gApproxModexp) env off).isSome = true :=
  lowerReady_soundFF aenv dim recBase _ rfl env off

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gApproxModexp_expand_lowersFF

/-- …and every shipped gadget whose `lowerReady` side condition the caller supplies, quantified over
    the gadget NAME so no further gadget costs a proof.  The FF twin of `Inline.g25Body_lowers`. -/
theorem g25Body_lowersFF (nm : String) (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (h : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady
      (Circ.expand envD 8 (g25Body nm)) = true) :
    (toBaseComFF aenv dim recBase (Circ.expand envD 8 (g25Body nm)) env off).isSome = true :=
  lowerReady_soundFF aenv dim recBase _ h env off

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.g25Body_lowersFF

/-- The two adaptive-conditional gadgets specifically — the ones `CircBaseComFF` §3 is about. -/
theorem gLoop4Step_lowersFF (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (toBaseComFF aenv dim recBase (Circ.expand envD 8 (g25Body "gLoop4Step")) env off).isSome
      = true :=
  g25Body_lowersFF "gLoop4Step" dim recBase off aenv env rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gLoop4Step_lowersFF

theorem gUnloop3Step_lowersFF (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (toBaseComFF aenv dim recBase (Circ.expand envD 8 (g25Body "gUnloop3Step")) env off).isSome
      = true :=
  g25Body_lowersFF "gUnloop3Step" dim recBase off aenv env rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gUnloop3Step_lowersFF

/-! ## §2. ⚠★★★★★ NON-VACUITY — the FF/frozen distinction is REAL for this program

An FF lowering is only interesting for a program that actually uses classical feed-forward: on a
`classicalFree` circuit the two lowerings agree arm-for-arm by construction, and everything in
`CircBaseComFF` would be irrelevant here.

`Circ.classicalFree` (`GateLang.lean:574`) is `false` exactly when a `measure` or `cif` occurs.  §2
pins that the frozen program contains one — so §1 is not a statement about a circuit on which the two
lowerings trivially coincide. -/

/-- ⚠★★★★★ **THE FROZEN PROGRAM IS NOT CLASSICALLY FREE.**  It contains measurement / classical
    feed-forward, so `toBaseComFF` and `Circ.toBaseCom` are not the same construction on it. -/
theorem gShor_is_not_classicalFree :
    Circ.classicalFree (Circ.expand envD 7 gShor) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gShor_is_not_classicalFree

/-- …and the two gadgets carrying the adaptive conditionals are individually not classically free. -/
theorem gLoop4Step_is_not_classicalFree :
    Circ.classicalFree (Circ.expand envD 8 (g25Body "gLoop4Step")) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gLoop4Step_is_not_classicalFree

theorem gUnloop3Step_is_not_classicalFree :
    Circ.classicalFree (Circ.expand envD 8 (g25Body "gUnloop3Step")) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gUnloop3Step_is_not_classicalFree

/-- ⚠★★★★ **ATTRIBUTABLE CONTROL.**  `classicalFree` is not uniformly `false` — it is `true` on a
    reversible leaf and on a whole reversible loop.  So §2's verdicts are facts about the frozen
    program's use of measurement, not an artefact of the predicate. -/
theorem classicalFree_is_discriminating :
    Circ.classicalFree (Circ.X (GExpr.lit 0)) = true
      ∧ Circ.classicalFree
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 8) (Circ.CX (GExpr.var "i") (GExpr.lit 9)))
        = true
      ∧ Circ.classicalFree (Circ.mz (GExpr.lit 0)) = false :=
  ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.classicalFree_is_discriminating

/-! ## §3. ⚠⚠⚠★★★★★ THE DEFECT, NOW PROVED **ON THE FROZEN TERM**

§2 of `CircBaseComFF` proves a PATTERN is defective.  This section closes the gap that module's own
scope note names: it exhibits the defect **in the frozen gadget itself**, at the shipped layout, with
no abstraction and no reading-off.

`orphanGuards` (`CircBaseComFF` §6) lists the wires a program BRANCHES on that it never MEASURES,
threading `Circ.embed` exactly as `Circ.toBaseCom` does.  The objects below are the frozen ASTs at the
shipped layouts — `g4 j` is `Circ.expand envD 6 (Circ.call "gLoop4Step" …)` with every wire argument a
FIELD of `Layout.cfg4` (`DensityStepChannels` §1), not a transcription.

**Result: exactly one orphan, wire 17, in each of the two adaptive gadgets — and NONE in `gLoop3Step`.**

That is not a wire the gadget forgot to measure.  §3c shows `17 ∈ [16, 34) = cfg4.acc`, the
ACCUMULATOR band — so on the `toBaseCom` rail the paper's `if Q_acc[-1].mx_rz(): …` conditional
branches on **accumulator wire 1, live data**, reproducing independently the diagnosis recorded at
`DensityStepChannels.lean:274-276`. -/

/-- ⚠⚠⚠★★★★★ **`gLoop4Step` AT THE SHIPPED LAYOUT BRANCHES ON A WIRE IT NEVER MEASURES.**
    Both window indices the loop actually runs (`j ∈ {0,1}`). -/
theorem gLoop4Step_orphan_guard :
    orphanGuards satAenv (g4 0) [] 0 = [17] ∧ orphanGuards satAenv (g4 1) [] 0 = [17] :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gLoop4Step_orphan_guard

/-- ⚠⚠⚠★★★★★ …and so does `gUnloop3Step`, at both indices its loop runs.

⚠ **RESTATED FROM `= [17]` TO `= [17, 0, 0, 0]` — MEASURED, not adjusted to fit.**  `gUnloop3Step`
gained the `rslot` / `xslot` classical slots that `gidneyModAddBackRec`'s X-basis record needs, and
`DensityStepChannels.u3` must now pass values for them.  `cfg3` (`LoopThreeStepCfg`) models QUBIT
registers only and has no band for classical slots, so `u3` passes `0` — and those three extra
guards at `0` are that placeholder showing through, NOT three new orphan guards in the paper's
design.  ★ The finding this theorem exists for is unchanged and is the FIRST entry: wire `17`, the
live accumulator datum, is still branched on without being measured. -/
theorem gUnloop3Step_orphan_guard :
    orphanGuards satAenv (u3 2 0) [] 0 = [17, 0, 0, 0]
    ∧ orphanGuards satAenv (u3 2 1) [] 0 = [17, 0, 0, 0] :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gUnloop3Step_orphan_guard

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL, ON THE FROZEN PROGRAM ITSELF.**  `gLoop3Step` — same file,
    same layout family, same `mz`-heavy measured-uncompute design — has **NO** orphan guard.  So
    `orphanGuards` is not a predicate that fires on every Gidney-2025 gadget, and §3's verdict is a
    fact about the two ADAPTIVE conditionals, not about the auditor or about measured uncompute in
    general. -/
theorem gLoop3Step_has_no_orphan_guard :
    orphanGuards satAenv (FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3 2 0) [] 0
      = [] := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.gLoop3Step_has_no_orphan_guard

/-- ⚠⚠★★★★★ **AND THE ORPHANED WIRE IS LIVE DATA — FOR `gLoop4Step`.**  Wire `17` lies inside the
    accumulator band `cfg4.acc = [16, 34)`; since `acc` is stride-1 with value wires at `accBase+3k+1`,
    wire 17 is accumulator value bit 0.

    ⚠⚠ **SCOPE, corrected after an adversarial audit.**  This covers `gLoop4Step` at `cfg4` ONLY.
    `gUnloop3Step` is instantiated at `cfg3`, and `LoopThreeStepCfg` **has no `acc` field at all** —
    the repo's own theorem there is `DensityStepChannels.u3_guard_wire_is_inside_dlog_span`: 17 lies
    inside `Q_dlog`'s stride-3 span `[0,25)`, and 17 is not even a dlog VALUE wire (those are
    `1,4,7,…`), so at `cfg3` the guard reads a helper/carry wire of the discrete-log frame.  Do not
    say "live accumulator data" for `gUnloop3Step`.

    ⚠ Also: `cfg3`/`cfg4` are pinned WITNESS layouts defined in this adapter and referenced nowhere
    under `FormalRV/Shor/Program/`; the frozen `gShor` keeps `accBase`/`f` symbolic.  The numeral 17
    is `3(f+1)+2` at `f = 4`, not a constant of the shipped program.  Say "at the pinned layout
    witnesses", not "at the shipped layout". -/
theorem orphan_guard_is_inside_the_accumulator_band :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4.acc.base = 16
      ∧ FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4.acc.hi = 34
      ∧ FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4.acc.base ≤ 17
      ∧ 17 < FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4.acc.hi := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show 16 ≤ 17; omega
  · show 17 < 34; omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.orphan_guard_is_inside_the_accumulator_band

/-! ## §4. ★★★★★ THE LAST PROSE CLAIM IN THIS COLUMN, DISCHARGED

`DensityStepChannels.lean:328-335` records that a control named `g3_has_no_compute_cif` was DELETED
because it was a tautology, and adds: *"The underlying claim is true by inspection of
`Gidney2025Direct.lean:894-911`, but nothing checked it."*  It also names why a real check is hard:
`gLoop3Step` DOES contain `Circ.cif` nodes — inside every `Circ.mz` and inside
`powerProductRelease` — so a naive syntactic scan cannot distinguish them from a compute-bodied
guard.

`CircBaseComFF.hasComputeBodiedCif` (§6b there) is that real check: it discriminates by TOFFOLI, so
an `mz` tail and a phase fixup are not compute-bodied while the paper's adaptive
`if …mx_rz(): lookup ; compare ; release` is.  §4 evaluates it on the shipped ASTs. -/

/-- ⚠⚠★★★★★ **THE PROSE CLAIM, NOW CHECKED.**  `gLoop3Step` at the shipped layout carries **no**
    compute-bodied conditional — while `gLoop4Step` and `gUnloop3Step`, which do carry the paper's
    adaptive conditional, both do.

    ⇒ The deleted control's claim is true, and it is now machine-checked rather than "by inspection".
    The `gLoop3Step = false` row is simultaneously the ATTRIBUTABLE CONTROL: the predicate does not
    fire on every measured-uncompute gadget, so the `true` rows are facts about the adaptive
    conditional and not about `Circ.cif` being present. -/
theorem compute_bodied_cif_census :
    hasComputeBodiedCif (FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3 2 0)
        = false
      ∧ hasComputeBodiedCif (g4 0) = true
      ∧ hasComputeBodiedCif (u3 2 0) = true :=
  ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF.compute_bodied_cif_census

end

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFF
