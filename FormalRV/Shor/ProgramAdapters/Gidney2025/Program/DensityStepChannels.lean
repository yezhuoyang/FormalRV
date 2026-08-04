import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THE THREE STEP GADGETS' DENSITY CHANNELS, AT THE SHIPPED LAYOUTS

`DensityFragment` measures that all nineteen frozen gadgets are in `dFrag`.  That is one of
`dFrag_channel_dSem`'s two hypotheses.  This module discharges the OTHER one — `dSafe`, the wire
conditions — for the three step gadgets, and concludes the channel.

⇒ For `gLoop3Step`, `gLoop4Step` and `gUnloop3Step`: the fully-inlined FROZEN body lowers, and its
density channel on a computational basis state is exactly its `dSem` semantics.

## HOW `dSafe` IS DISCHARGED — reflection, not `decide`

`CircMzFragment` §7b gives `dSafeB` (a `Bool` mirror) and `dSafeB_iff` (an ordinary structural
induction).  The kernel evaluates a `Bool` program on closed data; the `Bool → Prop` step is a
theorem.  ⚠ This is NOT `by decide`, which would ask the kernel to trust a `Decidable` instance it
never checked.  And because the bridge is an `Iff`, a `false` evaluation becomes a REFUTATION —
which is what makes the negative controls below theorems rather than failed proof attempts.

## ⚠ WHY THE FUEL IS 6 AND NOT 20 — this was the difference between building and not

`Circ.expand envD n` applies `expand1` `n` TIMES over the whole tree.  The minimum fuel at which no
`Circ.call` survives is 6 for all three gadgets (measured); at 20, fourteen further passes traverse
a 150–300 node tree for nothing.  With fuel 20 the kernel `rfl` below did not complete a build; with
fuel 6 it takes seconds.  ★ The `dFrag = true` pins are self-certifying that 6 is ENOUGH, since
`dFrag (.call _ _) = false`.

## ⚠ THE `aenv` MUST SATURATE THE TABLES

`dSafe (.ite p a b)` constrains only the branch TAKEN, and an unbound array symbol evaluates to `0`
silently.  At `aenv = []` every `lookupPP` / `maskedPhaseFlips` `ite` takes the `skip` branch and the
wire conditions on those CXs are never examined.  `satAenv` sets every table bit, so every emitted
gate is checked (for output windows below 70 bits — see `satAenv`).  §4 pins that this is not
vacuous and that it does not change the width.

## ⚠ SCOPE

* `pureOf → pureOf` — the channel's computational-basis DIAGONAL.  No coherence, and no claim that
  any gadget computes a particular VALUE.
* ONE layout per gadget.  `rfl` pins an instance exactly as `decide` would; the parametric
  statement is a separate obligation (§5).
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment (inl)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Layout (cfg3 cfg4)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg (cfgPP cfgPP_hi)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def L (n : Nat) : GExpr := GExpr.lit n

/-- The table environment used to saturate the lookup predicates, so `dSafe` examines emitted gates
rather than only `skip` branches.

⚠ PRECISELY: `2 ^ 70 - 1` sets bits 0..69, NOT "every bit" as an earlier docstring said.  At
`cfg3`/`cfg4` the only `testBit` index is `jOut < W` with `W = 5`, so saturation is genuine here —
but a layout with an output window wider than 70 would silently fall back to the `skip` branch and
re-open the vacuity this exists to prevent, with no guard firing. -/
def satAenv : ArrEnv := [("Tanf", fun _ => 2 ^ 70 - 1), ("Tbar", fun _ => 2 ^ 70 - 1)]

/-! ## §1. THE OBJECTS — frozen AST, shipped layout

★ ANCHORING, both halves:
* the BODY is `Circ.expand envD 6 (Circ.call "<shipped name>" args)` — the frozen environment, not a
  transcription;
* every wire ARGUMENT is a FIELD of `Layout.cfg3` / `Layout.cfg4` — the shipped layout, not a
  hand-typed numeral that resembles it.

The only values not carried by the layouts are the modulus/truncated-modulus constant (`13`, odd and
`ell`-bit) and the classical base `cb := 0`. -/

/-- `gLoop3Step` at `cfg3`. `gLoop3` runs `j ∈ [2, numWinA) = {2}`, `k ∈ [0, numWinB) = {0,1}`. -/
def g3 (j k : Nat) : Circ :=
  inl "gLoop3Step"
    [ L cfg3.w3, L cfg3.ell, L 13, L cfg3.dlog.base, L cfg3.res.base, L cfg3.addr.base
    , L cfg3.pp.base, L cfg3.help.base, L j, L k, L cfg3.tOff, L 0 ] 6

/-- `gUnloop3Step` at `cfg3` — the same register family, plus the deferred vent's cube `ventOff`. -/
def u3 (j k : Nat) : Circ :=
  inl "gUnloop3Step"
    [ L cfg3.w3, L cfg3.ell, L 13, L cfg3.dlog.base, L cfg3.res.base, L cfg3.addr.base
    , L cfg3.pp.base, L cfg3.help.base, L j, L k, L cfg3.tOff, L 0, L 0 ] 6

/-- `gLoop4Step` at `cfg4`.  `gLoop4` runs `j ∈ [0, numWin) = {0,1}`. -/
def g4 (j : Nat) : Circ :=
  inl "gLoop4Step"
    [ L cfg4.w4, L cfg4.f, L 13, L cfg4.res.base, L cfg4.acc.base, L cfg4.addr.base
    , L cfg4.pp.base, L j, L cfg4.tOff, L 0 ] 6

/-- ★ The device widths, taken FROM the layouts rather than chosen: the top of the highest-based
register in each.  §4 shows each is EXACTLY what the wire conditions need — one less refutes. -/
def dim3 : Nat := cfg3.help.hi

def dim4 : Nat := cfg4.pp.hi

theorem dim3_eq : dim3 = 129 := rfl
theorem dim4_eq : dim4 = 45 := rfl
theorem dim3_pos : 0 < dim3 := by rw [dim3_eq]; omega
theorem dim4_pos : 0 < dim4 := by rw [dim4_eq]; omega

/-! ## §2. THE SYNTACTIC HYPOTHESIS

⚠ Each of these ALSO certifies that fuel 6 fully inlined the gadget: `dFrag (.call _ _) = false`, so
a surviving `Circ.call` would make these `false`. -/

theorem g3_dFrag_k0 : dFrag (g3 2 0) = true := by rfl
theorem g3_dFrag_k1 : dFrag (g3 2 1) = true := by rfl
theorem u3_dFrag_k0 : dFrag (u3 2 0) = true := by rfl
theorem u3_dFrag_k1 : dFrag (u3 2 1) = true := by rfl
theorem g4_dFrag_j0 : dFrag (g4 0) = true := by rfl
theorem g4_dFrag_j1 : dFrag (g4 1) = true := by rfl

/-! ## §3. THE WIRE CONDITIONS -/

theorem g3_dSafe_k0 : dSafe dim3 0 (g3 2 0) [] satAenv := dSafe_of_dSafeB (by rfl)
theorem g3_dSafe_k1 : dSafe dim3 0 (g3 2 1) [] satAenv := dSafe_of_dSafeB (by rfl)
theorem u3_dSafe_k0 : dSafe dim3 0 (u3 2 0) [] satAenv := dSafe_of_dSafeB (by rfl)
theorem u3_dSafe_k1 : dSafe dim3 0 (u3 2 1) [] satAenv := dSafe_of_dSafeB (by rfl)
theorem g4_dSafe_j0 : dSafe dim4 0 (g4 0) [] satAenv := dSafe_of_dSafeB (by rfl)
theorem g4_dSafe_j1 : dSafe dim4 0 (g4 1) [] satAenv := dSafe_of_dSafeB (by rfl)

/-! ## §4. ⚠ CONTROLS — attributable, at the shipped parameters, in this increment -/

/-- ⚠★★★★★ NEGATIVE, ATTRIBUTABLE TO THE BAND: one qubit fewer and the wire conditions are FALSE,
for each of the three gadgets at its own layout.  So neither width is slack, and §3 is not
certifying a hypothesis every device satisfies.

★ These are REFUTATIONS, not failed proofs — only possible because `dSafeB_iff` is an `Iff`. -/
theorem g3_dSafe_refuses_128 : ¬ dSafe 128 0 (g3 2 0) [] satAenv := not_dSafe_of_dSafeB (by rfl)

theorem u3_dSafe_refuses_128 : ¬ dSafe 128 0 (u3 2 0) [] satAenv := not_dSafe_of_dSafeB (by rfl)

theorem g4_dSafe_refuses_44 : ¬ dSafe 44 0 (g4 0) [] satAenv := not_dSafe_of_dSafeB (by rfl)

/-- ⚠★★★★ THE SATURATION IS NOT COSMETIC — the table predicate genuinely flips, so at `aenv = []`
the `lookupPP` conditionals would take the `skip` branch and their CX wires would go unchecked. -/
theorem table_predicate_flips :
    (GPred.testBit (GExpr.idx "Tanf" (L 0)) (L 3)).eval [] [] = false
    ∧ (GPred.testBit (GExpr.idx "Tanf" (L 0)) (L 3)).eval [] satAenv = true :=
  ⟨rfl, rfl⟩

/-! ⚠ …and closing that gap does not move the width: the saturated table needs exactly what the
empty one did.  So the discharge is not an artefact of a degenerate table — it is the same bound,
now for the right reason. -/
#guard dSafeB dim3 0 (g3 2 0) [] [] && dSafeB dim3 0 (g3 2 0) [] satAenv
#guard !dSafeB 128 0 (g3 2 0) [] [] && !dSafeB 128 0 (g3 2 0) [] satAenv

/-- ⚠★★★ THE WIDTHS ARE THE LAYOUTS' OWN FOOTPRINT TOPS.  Not an accident and not a coincidence
to lean on: it is what the parametric route (§5) predicts, and it is an independent cross-check on
the reflection above — two computations that never talk to each other agreeing. -/
theorem widths_are_layout_tops :
    dim3 = cfg3.help.hi ∧ dim4 = cfg4.pp.hi
    ∧ cfg3.help.hi = max (max cfg3.dlog.hi cfg3.res.hi)
        (max (max cfg3.addr.hi cfg3.pp.hi) cfg3.help.hi)
    ∧ cfg4.pp.hi = max (max cfg4.res.hi cfg4.acc.hi) (max cfg4.addr.hi cfg4.pp.hi) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. ★★★★★ THE CHANNELS -/

/-- ★★★★★ **`gLoop3Step`'s DENSITY CHANNEL, ON THE FROZEN AST, AT THE SHIPPED LAYOUT.** -/
theorem g3_channel_k0 (f : Nat → Bool) :
    ∃ C : BaseCom dim3, (g3 2 0).toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 (g3 2 0) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim3 dim3_pos (g3 2 0) g3_dFrag_k0 satAenv [] 0 g3_dSafe_k0
  exact ⟨C, hC, hv f⟩

/-- …and at the loop's other index; `{0,1}` is the whole shipped inner loop at `cfg3`. -/
theorem g3_channel_k1 (f : Nat → Bool) :
    ∃ C : BaseCom dim3, (g3 2 1).toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 (g3 2 1) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim3 dim3_pos (g3 2 1) g3_dFrag_k1 satAenv [] 0 g3_dSafe_k1
  exact ⟨C, hC, hv f⟩

/-- ★★★★★ **`gUnloop3Step`'s DENSITY CHANNEL.**  ⚠ This gadget carries a `Circ.cif` whose body is a
COMPUTE block, so this statement is not merely unproved but UNSTATEABLE on any `EGate`-valued
carrier — see `CircMzFragment` §7c. -/
theorem u3_channel_k0 (f : Nat → Bool) :
    ∃ C : BaseCom dim3, (u3 2 0).toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 (u3 2 0) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim3 dim3_pos (u3 2 0) u3_dFrag_k0 satAenv [] 0 u3_dSafe_k0
  exact ⟨C, hC, hv f⟩

/-- ★★★★★ **`gLoop4Step`'s DENSITY CHANNEL.**  Same remark as `u3_channel_k0`. -/
theorem g4_channel_j0 (f : Nat → Bool) :
    ∃ C : BaseCom dim4, (g4 0).toBaseCom satAenv dim4 [] 0 = some C
      ∧ c_eval C (pureOf dim4 f) = pureOf dim4 (dSem satAenv 0 (g4 0) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim4 dim4_pos (g4 0) g4_dFrag_j0 satAenv [] 0 g4_dSafe_j0
  exact ⟨C, hC, hv f⟩

/-- …and `gUnloop3Step` at the loop's other index. -/
theorem u3_channel_k1 (f : Nat → Bool) :
    ∃ C : BaseCom dim3, (u3 2 1).toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 (u3 2 1) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim3 dim3_pos (u3 2 1) u3_dFrag_k1 satAenv [] 0 u3_dSafe_k1
  exact ⟨C, hC, hv f⟩

/-- …and `gLoop4Step` at the loop's other index.  ★ With this, EVERY index the three shipped loops
actually run at `cfg3`/`cfg4` has a channel theorem: `gLoop3` runs `j=2, k∈{0,1}`; `gUnloop3` the
same; `gLoop4` runs `j∈{0,1}`. -/
theorem g4_channel_j1 (f : Nat → Bool) :
    ∃ C : BaseCom dim4, (g4 1).toBaseCom satAenv dim4 [] 0 = some C
      ∧ c_eval C (pureOf dim4 f) = pureOf dim4 (dSem satAenv 0 (g4 1) [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim4 dim4_pos (g4 1) g4_dFrag_j1 satAenv [] 0 g4_dSafe_j1
  exact ⟨C, hC, hv f⟩

/-! ## §6. ⚠ WHAT REMAINS OPEN — read before quoting any of the above

1. **ONE LAYOUT PER GADGET.**  §3 is `rfl` at `cfg3`/`cfg4`, which pins one instance exactly as
   `decide` would.  A ∀-layout statement needs an absolute width for the config structures, and that
   bridge DOES NOT EXIST: a `dim` grep over `Spec.lean`, `Layout.lean`, `Certified.lean`,
   `Ancilla.lean` and `Cost.lean` returned 0 hits, so `Valid` alone cannot supply `off + wire < dim`.
   ⚠⚠ CORRECTED: this item said the aggregate-width bridge "DOES NOT EXIST".  It was built later in
   the same session — `Spec.LoopThreeStepCfg.footprint` / `pp_hi_le` / `addr_hi_le` and the
   `LoopFourStepCfg` twin — and `DensityParametric.ppRelease_dSafe_of_valid` consumes exactly them
   to derive all three band hypotheses from `Valid` + `off + footprint ≤ dim`.  What remains
   witness-pinned HERE is only this module's own `rfl`-based reflection; the ∀-layout route lives in
   `DensityParametric`, which now closes `gLoop3Step` in full.

2. **DIAGONAL ONLY.**  `pureOf → pureOf` pins the computational-basis diagonal of the channel.  It
   does not carry coherence.  In particular it does NOT say the vent's phase correction is right —
   the vent exists to fix a PHASE, which this column cannot see by construction.

3. **NOT VALUE CORRECTNESS.**  These theorems say what each gadget's channel IS, not that it
   computes a modular product.  That is a different obligation on a different rail.

4. **Index coverage is complete in `(j,k)` at these layouts**: every `(j,k)` the three loops
   actually run at `cfg3`/`cfg4` has a theorem above.  That is completeness of the INSTANTIATION,
   not of the parameter space — see (1).
   ⚠ AND NOT IN `tOff`: `g3`/`u3`/`g4` pass `cfg3.tOff` / `cfg4.tOff` = `0`, whereas the shipped
   outer loops pass a PER-INDEX table offset (`gLoop3`: `Gidney2025Direct.lean:929-931`; `gLoop4`:
   `:1004`).  Nothing above is false — `satAenv` is a CONSTANT table function, so `dFrag`, `dSafe`
   and `dSem` coincide for every `tOff` — but the objects carrying channel theorems sit at a table
   offset the loop does not use, and that should be said rather than assumed. -/

/-! ## §7. ⚠⚠⚠ A LIVE TWO-RAIL DIVERGENCE — READ BEFORE QUOTING §5's LOOP-4 / UNLOOP-3 THEOREMS

`g4_channel_j0/j1` and `u3_channel_k0/k1` are TRUE.  They say what the density channel of those
frozen bodies IS.  ⚠ **They do not say that channel implements the paper's conditional, and at the
shipped layouts it does not.**

### The mismatch, in one line

`gLoop4Step` (`Gidney2025Direct.lean:984`) guards on the ABSOLUTE index `3(f+1)+2`.  The flag it
means to read is written by `Circ.embed accBase (gidneyModAddBack …)`, whose closing `Circ.mz` sits
at RELATIVE wire `3(f+1)+2`.

* On the `Circ.runAt` rail this is CORRECT and deliberate: `runAt` does not shift CLASSICAL SLOTS
  through `embed` (`Gidney2025Direct.lean:981-983` says so), so the `mz` writes slot `3(f+1)+2` and
  the `cif` reads slot `3(f+1)+2`.  Same slot.
* On the `Circ.toBaseCom` rail it is WRONG: `.cif c b` lowers to `Com.meas (off + c) …`
  (`GateLangLower.lean:80-83`), i.e. it branches on the QUANTUM WIRE `off + 3(f+1)+2`, while the
  measurement happened at `off + accBase + 3(f+1)+2`.  Different wires whenever `accBase ≠ 0`.

### And the wire it reads instead is LIVE DATA, not junk

At `cfg4` the guard wire is `17` and the accumulator band is `[16, 34)` — so the conditional
branches on accumulator wire 1.  At `cfg3` the guard wire is `17` and `Q_dlog`'s stride-3 span is
`[0, 25)` — so it branches inside the discrete-log frame.  Neither is the flag.

### ⚠ THE OBVIOUS REPAIR DOES NOT WORK EITHER

Re-indexing the guard to `accBase + 3(f+1)+2` would read the right WIRE and still be wrong: that
wire's own `Circ.mz` CLEARS it to `|0⟩` before the `cif` runs, so the branch would be uniformly
false.

⚠⚠ **CORRECTION TO AN EARLIER VERSION OF THIS NOTE.**  It said the fix required giving `Com` a
CLASSICAL REGISTER, because `Com.meas` "consumes its outcome at the branch".  **That is wrong, and
the correction matters because it makes the remaining gap much smaller.**

`Com.meas j A B` runs `A` exactly when wire `j` reads 1.  So `Com.meas j (embedU (X r)) cskip`
COPIES the outcome onto a record WIRE `r` — deferred feed-forward IS expressible on this rail, with
a record wire in place of a classical register.  `record_wire_copies_the_outcome` below proves it
using this module's own machinery.

⇒ The defect is therefore in the LOWERING, not the carrier: `Circ.toBaseCom`'s `.measure q _` arm
(`GateLangLower.lean:78`) DISCARDS the classical slot — it emits `Com.meas (off+q) cskip cskip`,
throwing the outcome away — and `.cif c b` then branches on a quantum wire that was never written.
A faithful lowering would allocate record wires and emit the copy above.

⚠ STILL NOT ATTEMPTED HERE, and deliberately: `Circ.toBaseCom` is frozen-layer code with consumers
across BOTH papers, so changing its measurement arm invalidates every density theorem in the repo at
once.  That is an owner's call, not a side effect of this work.  What IS settled is the diagnosis.

⇒ UNTIL THEN: §5's loop-4 and unloop-3 theorems are sound statements about the LOWERED circuit and
must NOT be read as validating the paper's conditional lookup/comparison. `gLoop3Step` is unaffected
— it has no `cif` of this kind. -/

theorem g4_guard_wire_ne_flag_wire :
    3 * (cfg4.f + 1) + 2 ≠ cfg4.acc.base + (3 * (cfg4.f + 1) + 2) := by
  show (17 : Nat) ≠ 33
  omega

/-- ⚠★★★★★ …and the wire it reads instead is INSIDE the accumulator's live band. -/
theorem g4_guard_wire_is_live_acc_data :
    cfg4.acc.base ≤ 3 * (cfg4.f + 1) + 2 ∧ 3 * (cfg4.f + 1) + 2 < cfg4.acc.base + cfg4.acc.count := by
  show (16 : Nat) ≤ 17 ∧ 17 < 34
  exact ⟨by omega, by omega⟩

theorem u3_guard_wire_ne_flag_wire :
    3 * (cfg3.ell + 1) + 2 ≠ cfg3.help.base + (3 * (cfg3.ell + 1) + 2) := by
  show (17 : Nat) ≠ 128
  omega

/-- ⚠★★★★★ …and at `cfg3` the wire it reads instead lies inside `Q_dlog`'s stride-3 span. -/
theorem u3_guard_wire_is_inside_dlog_span :
    cfg3.dlog.base ≤ 3 * (cfg3.ell + 1) + 2 ∧ 3 * (cfg3.ell + 1) + 2 < cfg3.dlog.hi := by
  show (0 : Nat) ≤ 17 ∧ 17 < 25
  exact ⟨by omega, by omega⟩

/-! ⚠⚠ A CONTROL WAS REMOVED HERE, and why matters.  `g3_has_no_compute_cif` claimed to show that
`gLoop3Step` carries no compute-bodied conditional.  It was a TAUTOLOGY — it restated `g3 2 0` on
both sides and `rfl` closed it — i.e. exactly the repo's recorded "guard oracle restates its input"
failure mode.  The underlying claim is true by inspection of `Gidney2025Direct.lean:894-911`, but
nothing checked it, so the theorem is gone rather than left to look like evidence.
⚠ A real check is not trivial either: `gLoop3Step` DOES contain `Circ.cif` nodes — inside every
`Circ.mz` and inside `powerProductRelease` — so a naive syntactic scan would not distinguish them
from a compute-bodied guard.

✅ **NOW CHECKED (2026-08-01).**  `CircBaseComFF.hasComputeBodiedCif` (§6b) is the real check: it
discriminates by TOFFOLI — reversible arithmetic emits `CCX`, the corrections a release emits (`X`
reset, `CZ`/`Rz` vent) never do — so an `mz` tail and a phase fixup are not compute-bodied while the
paper's adaptive `if …mx_rz(): lookup ; compare ; release` is.
`DensityFF.compute_bodied_cif_census` evaluates it on the shipped ASTs: `g3 = false`, `g4 = true`,
`u3 = true`, all by `rfl`.  The `g3 = false` row is simultaneously the attributable control. -/

/-- ★★★★★ **DEFERRED FEED-FORWARD IS EXPRESSIBLE ON THIS RAIL** — the constructive half of the
correction above.

`Circ.cif q (Circ.X r)` is a faithful OUTCOME COPY: its channel applies `X` to a record wire `r`
exactly when wire `q` reads 1, and `r` is never cleared, so a later `cif r …` can still read it.
⇒ the obstruction at `gLoop4Step` / `gUnloop3Step` is that `toBaseCom` throws the outcome away, NOT
that `BaseCom` is unable to keep it.

⚠ What this does NOT do is repair those gadgets: the shipped program has no record wires and the
shipped lowering emits no copy.  It bounds the fix. -/
theorem record_wire_copies_the_outcome (dim off : Nat) (q r : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hq : off + q.eval env aenv < dim) (hr : off + r.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.cif q (Circ.X r)).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (if f (off + q.eval env aenv)
            then dSem aenv off (Circ.X r) env f else f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim (by omega) (Circ.cif q (Circ.X r)) (dFrag_cif_iff q ▸ dFrag_X r)
      aenv env off ⟨hq, hr⟩
  refine ⟨C, hC, ?_⟩
  rw [hv f]
  rfl

/-- …and the ON branch really does flip the record wire, so "copies the outcome" is literal. -/
theorem dSem_X_flips_the_record (aenv : ArrEnv) (off : Nat) (r : GExpr) (env : VarEnv)
    (f : Nat → Bool) :
    dSem aenv off (Circ.X r) env f
      = FormalRV.BQAlgo.Gate.applyNat
          (FormalRV.Arithmetic.shiftGate off (Gate.X (r.eval env aenv))) f := rfl

/-- ⚠★★★★ THE COHERENCE GAP IS CONFINED TO THE MEASURED NODES.  Every REVERSIBLE leaf lowers to
`Com.embedU`, whose channel is unitary conjugation on EVERY density matrix — not just the diagonal.
⚠ See `CircMzFragment.dRev_channel_is_conjugation` for the sub-circuit version AND for what it does
NOT say: without a wire bound the witness matrix can be `0`. -/
theorem reversible_leaves_are_fully_coherent (dim : Nat) (u : BaseUCom dim)
    (rho : FormalRV.Framework.DensityMat dim) :
    c_eval (Com.embedU u) rho
      = FormalRV.Framework.uc_eval u * rho * (FormalRV.Framework.uc_eval u).conjTranspose := rfl

/-- ★★★★★ **THE DEFERRED GUARD IGNORES THE MEASUREMENT OUTCOME — proved, not argued.**

The pattern is `embed B (Circ.mz q)` … later … `Circ.cif c body`, with `c` an ABSOLUTE slot index.
On the density rail the `mz` clears wire `off + B + q`, while the guard reads wire `off + c`.  When
those differ — which `g4_guard_wire_ne_flag_wire` shows they do at every shipped layout — the guard
sees the value wire `off + c` held BEFORE the measurement.

⇒ The conditional's firing is decided by data UNRELATED to the outcome it is supposed to test.

⚠ SCOPE, stated precisely: this lemma is about the `Circ.mz` CORE.  The shipped flag release is an
X-BASIS cell `H q ⨾ Circ.mz q` (`Gidney2025Vocab.lean:207-208`) wrapped in `Circ.embed accBase`
around the WHOLE add-back (`Gidney2025Direct.lean:979`), not a bare `embed B (mz q)`.  The `H` does
not change WHICH WIRE is cleared — `isMx` and `isMz` reset the same wire — so the conclusion
transfers, but no theorem here performs that transfer. -/
theorem deferred_guard_ignores_the_outcome (aenv : ArrEnv) (off : Nat) (Bexp q c : GExpr)
    (env : VarEnv) (f : Nat → Bool)
    (hne : off + c.eval env aenv ≠ off + Bexp.eval env aenv + q.eval env aenv) :
    (dSem aenv off (Circ.embed Bexp (Circ.mz q)) env f) (off + c.eval env aenv)
      = f (off + c.eval env aenv) := by
  have h2 : dSem aenv off (Circ.embed Bexp (Circ.mz q)) env f
      = Function.update f (off + Bexp.eval env aenv + q.eval env aenv) false := by
    show dSem aenv (off + Bexp.eval env aenv) (Circ.mz q) env f = _
    exact dSem_seq_isMz aenv env (off + Bexp.eval env aenv) (isMz_mz q) f
  rw [h2]
  exact Function.update_of_ne hne _ _

/-- ⚠★★★★ …and the hypothesis is SATISFIED at the shipped loop-4 layout, so the theorem above is not
about a hypothetical placement: `cfg4`'s guard wire is 17 and its flag wire is 33. -/
theorem g4_deferred_guard_hypothesis_holds :
    (0 : Nat) + (3 * (cfg4.f + 1) + 2) ≠ 0 + cfg4.acc.base + (3 * (cfg4.f + 1) + 2) := by
  show (17 : Nat) ≠ 33
  omega

/-! ## §8. ★★★★★ THE ∀-LAYOUT WIRE CONDITIONS ARE SATISFIABLE AT THE SHIPPED LAYOUT

`DensityParametric` proves `gLoop4StepOn_dSafe` / `gUnloop3StepOn_dSafe` for EVERY layout, out of a
bundle of ~45 band and non-capture hypotheses.  ⚠ A `∀` over an UNSATISFIABLE bundle is VACUOUS and
still passes `#verify_clean` — so the bundle is discharged here at `cfg3`/`cfg4`, the shipped
parameters, with `off = 0` and the same device widths `dim3 = 129` / `dim4 = 45`.

★ This is also a CROSS-CHECK of two independent routes to the same conclusion.  `u3_dSafe_k0` and
`g4_dSafe_j0` (§3) come from KERNEL REDUCTION of the Bool mirror on the closed term; the theorems
below come from the parametric assembly, limb by limb, with no reduction of the gadget at all.  They
agree.

★ ANCHORING: the bridges are `rfl`, and `u3`/`g4` are built from `Layout.cfg3` / `Layout.cfg4`
FIELDS, so the numerals below are the shipped layout's, not numerals that resemble it. -/

open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

theorem u3_is_gUnloop3StepOn (j k : Nat) :
    u3 j k = gUnloop3StepOn (L 3) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111)
      (L j) (L k) (L 0) (L 0) (L 0) := rfl

theorem g4_is_gLoop4StepOn (j : Nat) :
    g4 j = gLoop4StepOn (L 3) (L 4) (L 13) (L 0) (L 16) (L 34) (L 37) (L j) (L 0) (L 0) := rfl

/-- ★★★★★ **`gLoop4StepOn_dSafe` INSTANTIATES at `cfg4`** — for both indices `gLoop4` runs at. -/
theorem g4_dSafe_from_forall_layout (j : Nat) (hj : j < 2) : dSafe dim4 0 (g4 j) [] satAenv := by
  rw [g4_is_gLoop4StepOn, dim4_eq]
  apply gLoop4StepOn_dSafe 45 0 3 4 34 37 16
    (L 3) (L 4) (L 13) (L 0) (L 16) (L 34) (L 37) (L j) (L 0) (L 0) [] satAenv
  all_goals
    first
      | rfl
      | omega
      | (simp [AvoidsVar, GExpr.freeVars, L, valAtE]; done)
      | (simp only [L, GExpr.eval]; omega)
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> (simp only [L, GExpr.eval]; omega))
      | (intro a ha; simp only [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; simp only [L, GExpr.eval] at *; omega)
      | (intro a ha; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (norm_num [L, GExpr.eval]; done)

/-- ★★★★★ **`gUnloop3StepOn_dSafe` INSTANTIATES at `cfg3`** — for both indices `gUnloop3` runs at. -/
theorem u3_dSafe_from_forall_layout (k : Nat) (hk : k < 2) : dSafe dim3 0 (u3 2 k) [] satAenv := by
  rw [u3_is_gUnloop3StepOn, dim3_eq]
  apply gUnloop3StepOn_dSafe 129 0 3 4 41 47 111
    (L 3) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111) (L 2) (L k) (L 0) (L 0) (L 0) [] satAenv
  all_goals
    first
      | rfl
      | omega
      | (simp [AvoidsVar, GExpr.freeVars, L, valAtE]; done)
      | (simp only [L, GExpr.eval]; omega)
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> (simp only [L, GExpr.eval]; omega))
      | (intro a ha; simp only [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; simp only [L, GExpr.eval] at *; omega)
      | (intro a ha; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (norm_num [L, GExpr.eval]; done)

/-- ★★★ …and the two routes agree, stated rather than assumed. -/
theorem forall_layout_agrees_with_kernel_route :
    dSafe dim4 0 (g4 0) [] satAenv ∧ dSafe dim3 0 (u3 2 0) [] satAenv :=
  ⟨g4_dSafe_from_forall_layout 0 (by omega), u3_dSafe_from_forall_layout 0 (by omega)⟩

/-! ## §9. ★★★★★ THE WHOLE LOOP — `gLoop4` AT `cfg4`, BOTH ROUTES

`DensityParametric` §14 closes the L4 LOOP layer ∀ layout.  Here is its witness: the frozen `gLoop4`
at `cfg4`, at fuel 7, over BOTH windows the loop runs (`numWin = 2`) — not one iteration extracted
from it.

★ The trip count is `cfg4.numWin`, a FIELD of the shipped layout, so the loop below runs exactly as
many times as the program does.
⚠ `dFrag l4 = true` by `rfl` is self-certifying that fuel 7 fully inlined the loop AND its body:
`dFrag (.call _ _) = false`. -/

def l4 : Circ :=
  inl "gLoop4"
    [ L cfg4.w4, L cfg4.numWin, L cfg4.f, L 13, L cfg4.res.base, L cfg4.acc.base
    , L cfg4.addr.base, L cfg4.pp.base, L cfg4.tOff, L 0 ] 7

theorem l4_is_gLoop4On :
    l4 = gLoop4On (L 3) (L 2) (L 4) (L 13) (L 0) (L 16) (L 34) (L 37) (L 0) (L 0) := rfl

theorem l4_dFrag : dFrag l4 = true := by rfl

/-- The KERNEL route: the Bool mirror, on the closed loop, at the shipped width. -/
theorem l4_dSafe : dSafe dim4 0 l4 [] satAenv := dSafe_of_dSafeB (by rfl)

/-- ⚠★★★★★ NEGATIVE, ATTRIBUTABLE: one qubit fewer and the whole loop's wire conditions are FALSE.
So `dim4 = 45` is not slack at the loop layer either. -/
theorem l4_dSafe_refuses_44 : ¬ dSafe 44 0 l4 [] satAenv := not_dSafe_of_dSafeB (by rfl)

/-- ★★★★★ **THE PARAMETRIC ROUTE, AT THE SHIPPED LAYOUT** — `gLoop4On_dSafe`'s ~45-hypothesis
bundle, including the per-iteration `hcas` over `k < cfg4.numWin`, is SATISFIABLE at `cfg4`.  Same
conclusion as `l4_dSafe`, reached without reducing the loop at all. -/
theorem l4_dSafe_from_forall_layout : dSafe dim4 0 l4 [] satAenv := by
  rw [l4_is_gLoop4On, dim4_eq]
  apply gLoop4On_dSafe 45 0 3 2 4 0 34 37 16
    (L 3) (L 2) (L 4) (L 13) (L 0) (L 16) (L 34) (L 37) (L 0) (L 0) [] satAenv
  all_goals
    first
      | rfl
      | omega
      | (simp [AvoidsVar, GExpr.freeVars, L, valAtE]; done)
      | (simp only [L, GExpr.eval]; omega)
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> (simp only [L, GExpr.eval]; omega))
      | (intro a ha; simp only [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; simp only [L, GExpr.eval] at *; omega)
      | (intro a ha b hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a ha; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; norm_num [L, GExpr.eval] at *; omega)
      | (intro a b ha hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (norm_num [L, GExpr.eval]; done)

/-- ★★★★★ **THE WHOLE LOOP'S DENSITY CHANNEL AT `cfg4`.**  ⚠ Carries §7's caveat: the step's `cif`
guards an absolute slot while its flag was measured inside `embed`, so this states what the LOWERED
loop's channel IS, not that it implements the paper's conditional. -/
theorem l4_channel (f : Nat → Bool) :
    ∃ C : BaseCom dim4, l4.toBaseCom satAenv dim4 [] 0 = some C
      ∧ c_eval C (pureOf dim4 f) = pureOf dim4 (dSem satAenv 0 l4 [] f) := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim4 dim4_pos l4 l4_dFrag satAenv [] 0 l4_dSafe
  exact ⟨C, hC, hv f⟩

/-- ★★★ The loop layer's two routes agree too. -/
theorem loop4_forall_layout_agrees_with_kernel_route :
    dSafe dim4 0 l4 [] satAenv := l4_dSafe_from_forall_layout

/-! ## §10. ★★★★★ THE L3 LOOPS AT `cfg3` — `gLoop3` AND `gUnloop3`, WHOLE

`DensityParametric` §16/§17 close both L3 loops ∀ layout, out of bundles of ~55 and ~70 hypotheses.
Here they are discharged at `cfg3`: the outer round loop runs `numWinA − 2 = 1` round, the inner
step loop `numWinB = 2` steps, and `gUnloop3` runs BOTH passes of that round — all at `dim3 = 129`.
Trip counts are `cfg3` FIELDS, so these run exactly as many times as the program does. -/

def l3 : Circ :=
  inl "gLoop3"
    [ L cfg3.w3, L cfg3.numWinA, L cfg3.numWinB, L cfg3.ell, L 13, L cfg3.dlog.base
    , L cfg3.res.base, L cfg3.addr.base, L cfg3.pp.base, L cfg3.help.base, L cfg3.tOff, L 0 ] 7

def u3L : Circ :=
  inl "gUnloop3"
    [ L cfg3.w3, L cfg3.numWinA, L cfg3.numWinB, L cfg3.ell, L 13, L cfg3.dlog.base
    , L cfg3.res.base, L cfg3.addr.base, L cfg3.pp.base, L cfg3.help.base, L cfg3.tOff
    , L 0, L 0, L 0 ] 7

theorem l3_is_gLoop3On :
    l3 = gLoop3On (L 3) (L 3) (L 2) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111)
      (L 0) (L 0) := rfl

theorem u3L_is_gUnloop3On :
    u3L = gUnloop3On (L 3) (L 3) (L 2) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111)
      (L 0) (L 0) (L 0) (L 0) := rfl

/-- ⚠ Self-certifying that fuel 7 fully inlined BOTH nesting levels: `dFrag (.call _ _) = false`. -/
theorem l3_dFrag : dFrag l3 = true := by rfl
theorem u3L_dFrag : dFrag u3L = true := by rfl

/-- ★★★★★ **THE PARAMETRIC ROUTE AT THE SHIPPED LAYOUT** — `gLoop3On_dSafe`'s bundle, including
`hcas1` over the round `2 ≤ jj < 3` and `hcas2` over the step `kk < 2`, is SATISFIABLE at `cfg3`. -/
theorem l3_dSafe : dSafe dim3 0 l3 [] satAenv := by
  rw [l3_is_gLoop3On, dim3_eq]
  apply gLoop3On_dSafe 129 0 3 3 2 4 0 25 41 47 111
    (L 3) (L 3) (L 2) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111) (L 0) (L 0) [] satAenv
  all_goals
    first
      | rfl
      | omega
      | (simp [AvoidsVar, GExpr.freeVars, L, valAtE]; done)
      | (intro a ha b hb c hc; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a ha b hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a b ha hb; norm_num [L, GExpr.eval] at *; omega)
      | (intro a ha; norm_num [L, GExpr.eval] at *; omega)
      | (norm_num [L, GExpr.eval]; done)

/-- ★★★★★ …and the same for `gUnloop3`, both passes of the round. -/
theorem u3L_dSafe : dSafe dim3 0 u3L [] satAenv := by
  rw [u3L_is_gUnloop3On, dim3_eq]
  apply gUnloop3On_dSafe 129 0 3 3 2 4 0 25 41 47 111
    (L 3) (L 3) (L 2) (L 4) (L 13) (L 0) (L 25) (L 41) (L 47) (L 111) (L 0) (L 0) (L 0) (L 0)
    [] satAenv
  all_goals
    first
      | rfl
      | omega
      | (simp [AvoidsVar, GExpr.freeVars, L, valAtE]; done)
      | (intro a ha b hb c hc; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a ha b hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a b ha hb; refine ⟨?_, ?_, ?_⟩ <;> (norm_num [L, GExpr.eval] at *; omega))
      | (intro a b ha hb; norm_num [L, GExpr.eval] at *; omega)
      | (intro a ha; norm_num [L, GExpr.eval] at *; omega)
      | (norm_num [L, GExpr.eval]; done)

/-- ★★★★★ **THE WHOLE L3 LOOPS' DENSITY CHANNELS AT `cfg3`.**  ⚠ `gUnloop3`'s carries §7's caveat
via its step; and neither says anything about the DESCENDING order — see §17's header. -/
theorem l3_channel (f : Nat → Bool) :
    ∃ C : BaseCom dim3, l3.toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 l3 [] f) := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim3 dim3_pos l3 l3_dFrag satAenv [] 0 l3_dSafe
  exact ⟨C, hC, hv f⟩

theorem u3L_channel (f : Nat → Bool) :
    ∃ C : BaseCom dim3, u3L.toBaseCom satAenv dim3 [] 0 = some C
      ∧ c_eval C (pureOf dim3 f) = pureOf dim3 (dSem satAenv 0 u3L [] f) := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim3 dim3_pos u3L u3L_dFrag satAenv [] 0 u3L_dSafe
  exact ⟨C, hC, hv f⟩

/-! ## §11. ⚠⚠★★★★★ A LAYOUT FINDING THE WIRE CONDITIONS PROVABLY CANNOT SEE

Found while checking §9/§10's arithmetic.  This is NOT a gap in anything above — every `dSafe` in
this file is stated in the program's OWN wire arithmetic and is true.  It is a mismatch between the
program's read wires and the `Spec`/`Layout` model of the register they are supposed to belong to.

**The program reads VALUE wires.**  `valAt b k = b + (3k + 1)` (`Gidney2025Direct.lean:765`), and
`cxCascade`'s control is `CB + CS·i`, so window `j` position `i` is read at

    resBase + (3·(j·w) + 1) + 3·i

— the `+1` being the stride-3 frame's VALUE wire, exactly as the frozen file's own comment says
("writes Q_result's VALUE wires: base `resBase+1`, stride 3", `:920`).

**The spec models FRAME-BASE wires.**  `SReg.window r w j = ⟨r.base + j·w·r.stride, w, r.stride⟩`
(`Spec.lean:199`) — no `+1` anywhere.  So `cfg4_windows_contained` / `cfg3`'s analogues certify
containment of a wire set the program never touches.

**And at both shipped layouts the top read wire lands on the NEXT register's base**, because
`SReg.span = (count−1)·stride + 1` measures from the frame base and therefore stops one short of the
top value wire.  ⚠ No span-disjointness or membership check can see this: `res.Disj acc` holds
*precisely because* `res.hi = acc.base`.  Same family as the last-writer defect the frozen file
records at `:1104-1110`.

⇒ This is the layout WITNESSES' packing (and `SReg.span`'s convention), not the frozen program.
Repairing it means either declaring the residue register at `base + 1`, or making `Valid`'s window
clause STRICT (`numWin * w4 < resLogical` — at `cfg4` it currently holds with EQUALITY, which
`cfg4_is_tight` pins). Owner's call; the diagnosis is settled and machine-checked below. -/

/-- ⚠★★★★★ At `cfg4` the last window's last read wire IS `cfg4.acc.base`, and that is also exactly
`cfg4.res.hi` — so the read sits one past the residue register's declared top, on the accumulator's
lowest wire. -/
theorem cfg4_top_residue_read_is_accBase :
    cfg4.res.base + (3 * ((cfg4.numWin - 1) * cfg4.w4) + 1) + 3 * (cfg4.w4 - 1) = cfg4.acc.base
    ∧ cfg4.res.hi = cfg4.acc.base := ⟨rfl, rfl⟩

/-- ⚠★★★★★ The same shape at `cfg3`: the inner loop's last residue read IS `cfg3.addr.base`. -/
theorem cfg3_top_residue_read_is_addrBase :
    cfg3.res.base + (3 * ((cfg3.numWinB - 1) * cfg3.w3) + 1) + 3 * (cfg3.w3 - 1)
      = cfg3.addr.base
    ∧ cfg3.res.hi = cfg3.addr.base := ⟨rfl, rfl⟩

/-- ⚠★★★★★ THE `+1` IS THE WHOLE GAP: `SReg.window`'s top element and the program's top read wire
differ by exactly one, so a containment theorem about `window` is about a different wire. -/
theorem window_model_is_one_below_the_read_wire :
    (cfg4.res.window cfg4.w4 (cfg4.numWin - 1)).base
        + (cfg4.w4 - 1) * (cfg4.res.window cfg4.w4 (cfg4.numWin - 1)).stride = 15
    ∧ cfg4.res.base + (3 * ((cfg4.numWin - 1) * cfg4.w4) + 1) + 3 * (cfg4.w4 - 1) = 16 :=
  ⟨rfl, rfl⟩

/-- ★★★ …and this is why `dSafe` is blind to it: the wire conditions ask for IN-RANGE and
CONTROL ≠ TARGET, and both hold.  `16 ≠ 36` is true; that the control belongs to the accumulator
rather than the residue register is not a question `dSafe` is able to pose. -/
theorem dSafe_cannot_pose_the_question :
    cfg4.res.base + (3 * ((cfg4.numWin - 1) * cfg4.w4) + 1) + 3 * (cfg4.w4 - 1)
      ≠ cfg4.addr.base + (cfg4.w4 - 1) := by
  show (16 : Nat) ≠ 36
  omega

/-! ## §12. ⚠⚠★★★★★ THE PER-PRIME BODY NEEDS A LAYOUT NEITHER `cfg3` NOR `cfg4` CAN GIVE

`gOnePrimeOn_dSafe` is a ∀ over ~90 hypotheses.  A ∀ over an UNSATISFIABLE bundle is VACUOUS and
still passes `#verify_clean`, so it needs a witness — and the shipped witnesses CANNOT supply one.

**Why.**  `gOnePrime` (`Gidney2025Direct.lean:1315-1330`) passes ONE `resBase`, ONE `addrBase` and
ONE `ppBase` to BOTH `gLoop3` and `gLoop4`.  But `cfg3` says `res=25, addr=41, pp=47` and `cfg4`
says `res=0, addr=34, pp=37`.  **They disagree on all three.**  `cfg3` and `cfg4` are per-STEP
witnesses for their own loops; they cannot co-describe a single run of the per-prime body, and
`Layout.lean` contains no combined configuration (`LoopThreeStepCfg` and `LoopFourStepCfg` are
separate structures with no shared-register clause between them).

⇒ So a fresh witness is built here.  ⚠ IT IS A SATISFIABILITY WITNESS, NOT THE PAPER'S LAYOUT: the
bases are chosen far apart to make the separation conditions obvious, and the widths are the
smallest the gadgets admit.  Its only job is to prove the bundle is INHABITED, which is exactly what
`gOnePrimeOn_dSafe` needs and what no existing `cfg` could provide.

★ A COMBINED `LoopPerPrimeCfg` — with the shared-register clauses this exposes — is the natural
follow-up in `Spec.lean`.  It does not exist today, and that absence is what this section records. -/

/-- ★★★★★ THE ENVIRONMENT IS READ OFF `cfgPP` — every wire base and every width
is a FIELD of a config proved `Valid`, not a hand-typed numeral.  `demoEnv_is_cfgPP` is the anchor.
★ And `cfgPP` is the FIRST object in this development that can even state the sharing: `gOnePrime`
passes ONE `resBase`/`addrBase`/`ppBase` to loop3 and loop4, which `cfg3`/`cfg4` provably cannot
agree on (`cfg3_cfg4_cannot_co_describe_one_prime`). -/
def demoEnv : VarEnv :=
  let c := cfgPP
  [("W1", c.numWin1), ("w1", c.w1), ("D", c.dlogW), ("expBase", c.exp.base),
   ("dlogBase", c.dlog.base), ("addrBase", c.addr.base), ("ppBase", c.pp.base),
   ("cl", c.cl), ("w3", c.w3), ("W3a", c.numWin3a), ("W3b", c.numWin3b), ("ell", c.ell),
   ("resBase", c.res.base), ("helpBase", c.help.base), ("w4", c.w4), ("W4", c.numWin4),
   ("f", c.f), ("accBase", c.acc.base), ("trunc", 13), ("cb", 0)]

/-- ★ The anchor: the environment really is `cfgPP`'s fields. -/
theorem demoEnv_is_cfgPP :
    demoEnv =
      [("W1", 1), ("w1", 1), ("D", 2), ("expBase", 0), ("dlogBase", 40), ("addrBase", 10),
       ("ppBase", 20), ("cl", 1), ("w3", 1), ("W3a", 3), ("W3b", 1), ("ell", 1),
       ("resBase", 60), ("helpBase", 80), ("w4", 2), ("W4", 1), ("f", 1), ("accBase", 100),
       ("trunc", 13), ("cb", 0)] := rfl

/-- ★ …and the device width is the config's own footprint top, not a number I chose. -/
theorem ppDim_eq : cfgPP.hi = 109 := cfgPP_hi

/-- ★★★★★★ **THE PER-PRIME BUNDLE IS SATISFIABLE, AT A `Valid` CONFIG'S OWN FOOTPRINT** — so
`gOnePrimeOn_dSafe` is not vacuous, and neither is `gOnePrimeOn_channel` that rests on it. -/
theorem gOnePrimeOn_dSafe_witness (iE : GExpr) (aenv : ArrEnv) :
    dSafe cfgPP.hi 0 (gOnePrimeOn iE) demoEnv aenv := by
  rw [ppDim_eq]
  apply gOnePrimeOn_dSafe 109 0 1 1 2 0 40 10 20 1 1 3 1 1 60 80 2 1 1 100 iE demoEnv aenv
  all_goals
    first
      | rfl
      | ((try norm_num) <;> omega)
      | (intro a ha; ((try norm_num at *) <;> omega))
      | (intro a ha; refine ⟨?_, ?_, ?_⟩ <;> ((try norm_num at *) <;> omega))
      | (intro a b ha hb; ((try norm_num at *) <;> omega))
      | (intro a b ha hb; refine ⟨?_, ?_, ?_⟩ <;> ((try norm_num at *) <;> omega))
      | (intro a ha b hb; refine ⟨?_, ?_, ?_⟩ <;> ((try norm_num at *) <;> omega))
      | (intro a ha b hb c hc; refine ⟨?_, ?_, ?_⟩ <;> ((try norm_num at *) <;> omega))

/-- ★★★★★★ **AND HENCE THE CHANNEL, ON A CONCRETE DEVICE.**  The frozen six-loop modexp body lowers
and its channel is its `dSem` semantics — with every hypothesis discharged, nothing quantified away.

⚠ Scope, unchanged: this is the computational-basis DIAGONAL of the channel.  It makes no claim that
the body computes a modular product, and none about phase. -/
theorem gOnePrimeOn_channel_witness (iE : GExpr) (aenv : ArrEnv) (f : Nat → Bool) :
    ∃ C : BaseCom 109, (gOnePrimeOn iE).toBaseCom aenv 109 demoEnv 0 = some C
      ∧ c_eval C (pureOf 109 f) = pureOf 109 (dSem aenv 0 (gOnePrimeOn iE) demoEnv f) := by
  have hs : dSafe 109 0 (gOnePrimeOn iE) demoEnv aenv := by
    have := gOnePrimeOn_dSafe_witness iE aenv; rwa [ppDim_eq] at this
  obtain ⟨C, hC, hv⟩ := gOnePrimeOn_channel 109 0 (by omega) iE demoEnv aenv hs
  exact ⟨C, hC, hv f⟩

/-- ⚠★★★★ THE INCOMPATIBILITY, AS A THEOREM rather than a remark: `cfg3` and `cfg4` disagree on all
three registers `gOnePrime` shares between `gLoop3` and `gLoop4`. -/
theorem cfg3_cfg4_cannot_co_describe_one_prime :
    cfg3.res.base ≠ cfg4.res.base ∧ cfg3.addr.base ≠ cfg4.addr.base
    ∧ cfg3.pp.base ≠ cfg4.pp.base := by
  refine ⟨?_, ?_, ?_⟩
  · show (25 : Nat) ≠ 0; omega
  · show (41 : Nat) ≠ 34; omega
  · show (47 : Nat) ≠ 37; omega

/-! ## §13. ⚠⚠⚠★★★★★ THE VALUE RAIL IS STRUCTURALLY UNAVAILABLE FOR THESE OBJECTS

The obvious next question is "so prove it computes a modular product" — i.e. state a `Represents`
(`ProgramAdapters/Equiv.lean:45`), the repo's value-level vocabulary:

    Represents env c g := ∀ f, Circ.applyNat env c f = Gate.applyNat g f

**That statement would be VACUOUS for every gadget in this file, and here is the proof.**
`Circ.applyNat` (`GateLang.lean:238-249`) sends `.H`, `.measure`, `.cif`, `.prim`, `.call` and
`.inv` to the IDENTITY — its own comments say so ("classical bits are not in this state space; use
`denote`").  So on a measured circuit `applyNat` is the action of the measurement-free skeleton, and
a `Represents` about it is a theorem about that skeleton, not about the circuit.

`Circ.applyNatDefined := basisDefined && classicalFree && arrSyms.isEmpty` is the guard that says
`applyNat` is honest.  Below it is `false` for the shipped gadgets, and each of the THREE conjuncts
is refuted separately so the reason is attributable, not just the verdict:
* not `basisDefined` — the `mx_rz` release cells contain `H`;
* not `classicalFree` — every `mz` is `measure ⨾ cif`, which is the whole measured-uncompute design;
* `arrSyms` non-empty — the lookups read `Tanf`/`Tbar`.

⇒ **A Gidney-2025 semantic-correctness theorem CANNOT be stated on the `applyNat`/`Represents`
rail.** It has to be stated on the `denote` rail, which carries the classical register. That column
does not exist for this program today; this section records why, so nobody spends a week producing a
`Represents` theorem that is secretly about `skip`. Same shape as the recorded `toEGate` trap. -/

theorem g3_applyNatDefined_false : Circ.applyNatDefined (g3 2 0) = false := by rfl
theorem u3_applyNatDefined_false : Circ.applyNatDefined (u3 2 0) = false := by rfl
theorem g4_applyNatDefined_false : Circ.applyNatDefined (g4 0) = false := by rfl
theorem l4_applyNatDefined_false : Circ.applyNatDefined l4 = false := by rfl
theorem l3_applyNatDefined_false : Circ.applyNatDefined l3 = false := by rfl
theorem u3L_applyNatDefined_false : Circ.applyNatDefined u3L = false := by rfl

/-- ⚠★★★★★ ATTRIBUTION: all three conjuncts fail, and each for its own design reason. -/
theorem g3_value_rail_fails_three_ways :
    (g3 2 0).basisDefined = false ∧ (g3 2 0).classicalFree = false
    ∧ (g3 2 0).arrSyms.isEmpty = false := ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ …and the same at the whole per-prime body, so this is not an artefact of one gadget. -/
theorem l3_value_rail_fails_three_ways :
    l3.basisDefined = false ∧ l3.classicalFree = false ∧ l3.arrSyms.isEmpty = false :=
  ⟨rfl, rfl, rfl⟩

/-- ★★★ THE CONTRAST, so the refutations above are not vacuous themselves: a plain reversible
cascade IS `applyNatDefined`.  So the guard genuinely discriminates, and what it rejects is the
MEASUREMENT and the TABLES — exactly the features Gidney's algorithm is built out of. -/
theorem reversible_cascade_is_value_rail_ready :
    Circ.applyNatDefined (Circ.CX (L 0) (L 1)) = true := by rfl

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.dim3_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.dim4_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_dFrag_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_dFrag_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dFrag_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dFrag_j0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_dSafe_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_dSafe_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dSafe_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dSafe_j0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_dSafe_refuses_128
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dSafe_refuses_128
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dSafe_refuses_44
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.table_predicate_flips
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.widths_are_layout_tops
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_channel_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_channel_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_channel_k0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_channel_j0
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dFrag_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dFrag_j1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dSafe_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dSafe_j1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_channel_k1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_channel_j1
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_guard_wire_ne_flag_wire
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_guard_wire_is_live_acc_data
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_guard_wire_ne_flag_wire
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_guard_wire_is_inside_dlog_span
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.record_wire_copies_the_outcome
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.dSem_X_flips_the_record
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.reversible_leaves_are_fully_coherent
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.deferred_guard_ignores_the_outcome
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_deferred_guard_hypothesis_holds
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_is_gUnloop3StepOn
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_is_gLoop4StepOn
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g4_dSafe_from_forall_layout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3_dSafe_from_forall_layout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.forall_layout_agrees_with_kernel_route
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_is_gLoop4On
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_dSafe_refuses_44
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_dSafe_from_forall_layout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l4_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_is_gLoop3On
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3L_is_gUnloop3On
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3L_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3L_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.u3L_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.cfg4_top_residue_read_is_accBase
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.cfg3_top_residue_read_is_addrBase
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.window_model_is_one_below_the_read_wire
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.dSafe_cannot_pose_the_question
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.gOnePrimeOn_dSafe_witness
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.gOnePrimeOn_channel_witness
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.cfg3_cfg4_cannot_co_describe_one_prime
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.demoEnv_is_cfgPP
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPP_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPP_hi
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.value_wire_interior
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.res_value_interior
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.addr_covers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.pp_covers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPPNarrowAddr_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPPSmallPP_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPPResTooNarrow_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Spec.LoopPerPrimeCfg.cfgPPOverlap_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_applyNatDefined_false
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_applyNatDefined_false
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.g3_value_rail_fails_three_ways
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.l3_value_rail_fails_three_ways
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels.reversible_cascade_is_value_rail_ready
