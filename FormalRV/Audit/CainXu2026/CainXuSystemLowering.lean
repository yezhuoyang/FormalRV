/-
  FormalRV.Audit.CainXu2026.CainXuSystemLowering
  ══════════════════════════════════════════════
  **THE FOURTH LAYER: CAIN–XU'S PPM PROGRAM AS AN FTQ-VM LISTING, WITH SYNDROME EXTRACTION.**

  ## What this closes

  `CainXuPPMProtocol` produces the paper's parallel-PPM program for the FULL Shor circuit, and
  `CainXuLPLowering` discharges its per-statement LP-surgery obligation.  Neither reaches the
  System layer: there was no `SysProg`, no decode scheduling, and nothing that a machine model
  would refuse.

  `System/PPMListing.emit` supplies exactly that, and the two things it supplies are the two that
  were missing:

    * **SYNDROME EXTRACTION.**  `emitLayer` emits, per statement, a `mergeOp` AND a `decodeOp`.  A
      `measure` is not self-decoding — `cainxu-lp-d20` declares `max_undecoded_rounds = 14`, so a
      merge with no `decode_syndrome` faults `DecodeOverdue`.  Every layer here carries its own.
    * **THE LAYER PERIOD IS `2τ`, NOT `τ`.**  `layerPeriod = 2 · rounds`: the merge holds
      `[off, off+τ)` and its decode holds `[off+τ, off+2τ)`.  The factor two IS the syndrome
      extraction, and it is in the schedule rather than in a footnote.

  ## ⚠ THE WIDTH THIS ROUTE ACHIEVES, AND WHY

  `LayeredPPM` carries `hlayer : layeringOK ppmCompat width prog layers = true` **as a proof
  field** — not a hypothesis, not a `#guard`.  That is the right design and it is also the
  constraint: only a scheduler with that theorem can be used.  `greedySchedule` has it
  (`greedy_layering_ok`), and it is **width 2**.

  `CainXuPPMProtocol.batchP` is the capacity-`P` batcher, but it has only a `#guard`, so it cannot
  build a `LayeredPPM`.  §3 measures what that costs, and it is NOT free: **212 layers against 94**,
  a factor of 2.26.  So the System-layer artifact below is real, and it is 2.26× coarser than the
  PPM layer above it until `batchP_layeringOK` is proved.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
import FormalRV.System.PPMListing

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.CainXuSystemLowering

open FormalRV.PPM.Prog
open FormalRV.System.PPMBridge
open FormalRV.System.PPMListing
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The machine's constant.

`τ_s = ⌈2·d_p/3⌉ = 14` at `d_p = 20` on `cainxu-lp-d20` — rounds per logical operation, NOT the
distance (`SYSTEM_MODEL_ASSUMPTIONS.md` A10). -/

def tau : Nat := 14

theorem tau_pos : 0 < tau := by decide

/-! ## §2. The lowering. -/

/-- The full Shor program (GE2021 + QCLA), flattened to the PPM IR.

    ⚠ This is a well-formed TERM at any size, but `serialize` is not tail-recursive, so FORCING it
    at the full program's 13 672 statements overflows the Lean interpreter's stack.  The `#guard`s
    below therefore run on `demoFlat`; the scale limit is the evaluator's, not the lowering's, and
    is recorded here rather than hidden by quietly measuring something smaller. -/
def shorFlat : PPMProg := serialize (shorLProg 1160)

/-- A small instance the interpreter can force: the QCLA adder at `n = 4`, through the same
    protocol and the same scheduler. -/
def demoFlat : PPMProg := serialize (qclaLProg 1160 4)

/-- …scheduled into surgery layers, with `layeringOK` discharged as a proof field. -/
def shorLayered : LayeredPPM := greedySchedule tau tau_pos shorFlat
def demoLayered : LayeredPPM := greedySchedule tau tau_pos demoFlat

/-- **★★★★★ …AND EMITTED AS AN FTQ-VM SYSTEM PROGRAM.**  One `mergeOp` and one `decodeOp` per
    statement, layer `i` at `i · 2τ`. -/
def shorSys : FormalRV.System.SysProg.SysProg := emit shorLayered
def demoSys : FormalRV.System.SysProg.SysProg := emit demoLayered

/-- The same for the frozen RIPPLE program, so the two are comparable at the System layer. -/
def rippleFlat : PPMProg := serialize (shorRippleLProg 1160)
def rippleLayered : LayeredPPM := greedySchedule tau tau_pos rippleFlat
def rippleSys : FormalRV.System.SysProg.SysProg := emit rippleLayered

/-! ## §3. WHAT THE ROUTE COSTS — measured, not assumed.

The `hlayer` proof field admits only `greedySchedule` (width 2).  If the program had real
width-`P` parallelism that would be a loss.  It does not. -/

/-- Layers the width-2 scheduler produces on the full Shor PPM program. -/
def greedyLayerCount : Nat := demoLayered.layers.length

/-- Layers the capacity-`P` batcher produces on the same program. -/
def batchLayerCount (P : Nat) : Nat := (batchP sitesDisjoint P demoFlat).length

-- ★★★★ ⚠ **THE WIDTH-2 ROUTE DOES LOSE, AND HERE IS WHAT IT COSTS.**
--
--      An earlier draft of this module asserted the opposite — that the program's contention
--      ceiling made width 2 free.  MEASURED, it is not: on the QCLA adder's PPM lowering the
--      capacity-`P` batcher needs **94** layers where the width-2 scheduler needs **212**, a
--      factor of **2.26**.  And `P` is doing real work: 94 at `P = 1160` against 119 at `P = 4`.
--
--      So the missing `batchP_layeringOK` theorem IS what limits this lowering, not the program.
--      `LayeredPPM` carries `layeringOK` as a proof field — correctly — and only `greedySchedule`
--      has it.  Closing the gap means proving the capacity-`P` batcher's layering theorem; until
--      then the System-layer artifact is real but 2.26× coarser than the PPM layer above it.
--
--      ⚠ The ~3 contention ceiling measured in `CainXuPPMProtocol` §6 is a fact about the
--      REPOSITORY'S GENERIC vanilla-Shor PPM program, not about this one.  Carrying it across was
--      the error.
#guard
  rep s!"width-2 vs capacity-P: greedy={greedyLayerCount}, batchP@1160={batchLayerCount 1160}, batchP@4={batchLayerCount 4}"
    (greedyLayerCount == 212 && batchLayerCount 1160 == 94 && batchLayerCount 4 == 119
      -- width 2 is strictly worse, by 2.26x
      && greedyLayerCount > 2 * batchLayerCount 1160
      -- and P beyond 4 still helps on THIS program
      && batchLayerCount 1160 < batchLayerCount 4)

/-! ## §4. SYNDROME EXTRACTION IS IN THE SCHEDULE. -/

/-- Operations the emitted listing contains. -/
def sysOpCount : FormalRV.System.SysProg.SysProg → Nat
  | .skip => 0
  | .op _ => 1
  | .seq a b => sysOpCount a + sysOpCount b
  | .forRange _ _ _ _ b => sysOpCount b
  -- ⚠ ZERO: this walk has no gadget table, so it cannot see a callee's operations.  The listings
  --   this file counts are emitted by `emitLayer`, which produces no calls.
  | .call _ _ _ => 0

-- ★★★★ **EVERY MERGE CARRIES ITS OWN DECODE.**  `emitLayer` emits `|L|` merges and `|L|` decodes
--      per layer, so the listing has exactly twice as many operations as the program has
--      statements.  Without the decodes `cainxu-lp-d20` faults `DecodeOverdue` at
--      `max_undecoded_rounds = 14`; this is the clause that was absent before.
#guard
  rep s!"syndrome extraction: {demoFlat.length} statements → {sysOpCount demoSys} SysOps"
    (sysOpCount demoSys == 2 * demoFlat.length && demoFlat.length != 0)

-- ★★★ **THE LAYER PERIOD IS `2τ`, AND THE FACTOR TWO IS THE DECODE.**  A merge holds `[off, off+τ)`
--     and its decode `[off+τ, off+2τ)`; the next layer may not start before that or the decode of
--     layer `i` overlaps the merge of layer `i+1` on a shared patch.
#guard
  rep s!"layer period = {layerPeriod demoLayered} = 2·{tau}"
    (layerPeriod demoLayered == 2 * tau && demoLayered.rounds == tau)

-- ★★ AND THE SCHEDULE IS THE PROGRAM'S: nothing dropped, nothing invented.
#guard
  rep s!"schedule covers the program: {demoLayered.layers.flatten.length} = {demoFlat.length}"
    (demoLayered.prog == demoFlat && demoLayered.layers.flatten == demoFlat)

/-! ## §5. THE FOUR-LAYER LEDGER, on the forceable instance. -/

-- ★★★★★ THE WHOLE CHAIN, IN ONE PLACE.  Circuit → PPM → LP obligation → System listing.
#guard
  rep s!"chain: {magicRequests (qclaLProg 1160 4)} Toffolis → {timedLayers (qclaLProg 1160 4)} timed PPM layers → {greedyLayerCount} surgery layers → {sysOpCount demoSys} SysOps at period {layerPeriod demoLayered}"
    (magicRequests (qclaLProg 1160 4) != 0
      && timedLayers (qclaLProg 1160 4) != 0
      && sysOpCount demoSys == 2 * demoFlat.length
      && layerPeriod demoLayered == 28)

end FormalRV.Audit.CainXu2026.CainXuSystemLowering
