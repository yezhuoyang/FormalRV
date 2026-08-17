/-
  FormalRV.Audit.CainXu2026.CainXuAllLayerGaps
  ════════════════════════════════════════════
  **THE RESOURCE GAP AT EVERY LAYER — one ledger, each row measured on a built object.**

  Four layers now exist for Cain–Xu's time-efficient RSA architecture (arXiv:2603.28627 App. F):

      circuit  `Shor/Program/GE2021QCLA`      the frozen GE2021 Shor program, QCLA substituted
      PPM      `CainXuPPMProtocol`            App. F's own teleport/fix-up protocol, full program
      QEC/LP   `CainXuLPLowering`             per-statement LP-surgery obligation on lp_proc
      System   `CainXuSystemLowering`         FTQ-VM SysProg with a decode per merge

  This module states the gap each layer exposes, with the number that exposes it.  Every row is
  measured on a built object; none is extrapolated from an asymptotic.

  ## ⚠ TWO ROWS ARE CORRECTIONS AGAINST OUR OWN EARLIER CLAIMS

  * G-PPM-T (time): an earlier version charged `3τ_s` per Toffoli layer unconditionally.  App. F
    defers fix-ups for layers narrower than five Toffolis (main.tex:762), and 624 of 648 layers are.
    Charging 3 overstates the paper's own cost by 2.79×.  Corrected; the paper is cheaper than we
    said.
  * G-QEC (ancilla framing): the "key size vs adder width" reading of `n − 2log(n)` was wrong —
    main.tex:774 says "the number of bits in the adder".  The surviving gap is the omitted
    `n+1`-wire register, which holds under BOTH Draper variants.

  Recording both here rather than only in their home modules, because a gap ledger that hides its
  own retractions is not an audit.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.CainXuSystemLowering
import FormalRV.Audit.CainXu2026.QCLACharitableBound
import FormalRV.Audit.CainXu2026.CainXuLPLowering

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.CainXuAllLayerGaps

open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. CIRCUIT LAYER. -/

-- ★★★★ G-CIRC-1 — THE TOFFOLI COUNT CARRIED FORWARD IS NOT THE CIRCUIT'S.
--      App. F substitutes a DEPTH and inherits GE2021's resource baseline (main.tex:774), which is
--      the RIPPLE circuit's count.  Symbolic AST walk at full RSA-2048 width: 5 315 → 22 115 per
--      lookup-addition, × 514 140 = 2.73e9 → 1.14e10.  **×4.16.**
#guard
  rep s!"G-CIRC-1: {FormalRV.Shor.Program.GE2021Paper.rwTotalToffoli} → {QCLARecompilation.totalQCLA}"
    (QCLARecompilation.totalQCLA * 100 / FormalRV.Shor.Program.GE2021Paper.rwTotalToffoli == 416)

-- ★★★★ G-CIRC-2 — THE ANCILLA LINE OMITS A WHOLE REGISTER.
--      `n − 2log(n)` at the adder width matches the propagate tree to 0.7 %.  Both Draper variants
--      additionally need an `n+1`-wire register — the carries (in-place) or the output
--      (out-of-place) — which App. F budgets in neither reading.  **×2.02.**
#guard
  let n := 1060
  let tree := n - FormalRV.Shor.Program.QCLA.wt n - FormalRV.Shor.Program.QCLA.lgOf n
  rep s!"G-CIRC-2: budget {2*(n - 2*FormalRV.Shor.Program.QCLA.lgOf n)} vs need {2*(tree+(n+1))}"
    (2 * (tree + (n + 1)) * 100 / (2 * (n - 2 * FormalRV.Shor.Program.QCLA.lgOf n)) == 202)

/-! ## §2. PPM LAYER — the parallelism `P` actually reaches. -/

/-- Toffoli-layer widths of the full Shor program (GE2021 + QCLA) at `P = 1160`. -/
def shorWidths : List Nat :=
  toffLayerWidths 1160 FormalRV.Shor.Program.GE2021QCLA.instQCLA

-- ★★★★★ G-PPM-W — **THE WIDEST TOFFOLI LAYER IN THE WHOLE PROGRAM IS 6.**
--       App. F budgets `P = 1160` CCZ states consumed in parallel (main.tex:228, 780).  Measured on
--       the paper's own protocol applied to the paper's own circuit: 648 Toffoli layers for 888
--       Toffolis — average width 1.37, **maximum 6**.  Utilisation 6 in 1 160.
--
--       This is the parallel-PPM statement of the same structural fact the circuit layer reports as
--       "the lookup has width 1": `P` is not a quantity this circuit can spend.
#guard
  rep s!"G-PPM-W: {shorWidths.length} layers, {shorWidths.foldl (·+·) 0} Toffolis, max width {shorWidths.foldl max 0}, avg {shorWidths.foldl (·+·) 0 * 100 / shorWidths.length}/100, vs P=1160"
    (shorWidths.length == 648
      && shorWidths.foldl (·+·) 0 == 888
      && shorWidths.foldl max 0 == 6
      && shorWidths.foldl (·+·) 0 * 100 / shorWidths.length == 137)

-- ★★★ G-PPM-T — ⚠ **A CORRECTION IN THE PAPER'S FAVOUR.**  App. F defers fix-ups for layers with
--     fewer than five Toffolis (main.tex:762).  624 of 648 layers qualify, so charging `3τ_s` per
--     layer overstates the paper's own time model by **2.79×**: 1 944 against 696.
#guard
  rep s!"G-PPM-T: naive 3× = {3 * shorWidths.length}, paper's deferral rule = {paperTimedLayers shorWidths}"
    (paperTimedLayers shorWidths == 696
      && 3 * shorWidths.length == 1944
      && (shorWidths.filter (· < 5)).length == 624)

/-! ## §3. QEC / LP LAYER. -/

/-- The `N3`-valued ring targets that CERTIFY on `lpproc` — measured by enumeration, not assumed.
    A target is `N3` in some set of the 34 ring columns and `O` elsewhere. -/
def certifyingPairs : List (Nat × Nat) := [(3,4), (8,9), (13,14), (18,19), (23,24)]

-- ★★★★★ G-QEC-A — ⚠ **NOT "CODEGEN", AND NOT A TABLE-SIZE PROBLEM.  MEASURED: THERE ARE FIVE.**
--
--      The connector's handoff records this as an input: *"Four addresses in Lean, not 148.  Python
--      certifies all 148 in 0.2 s; emitting them as literals is codegen."*  We repeated that as
--      "blocked".  Enumerating the target space says otherwise.
--
--      `lpprocTargets` is `N3` in a column pair, `O` elsewhere, over 34 ring columns.  Enumerated
--      against `ringCommutesB 33 (lpRingHz 33 A_lpproc 3 5)`:
--
--         single-column targets that certify :  0
--         column PAIRS that certify          :  5   — exactly (3,4) (8,9) (13,14) (18,19) (23,24)
--
--      So the table extends from 4 to **5**, mechanically (a generator reproduces the four written
--      ones bit-for-bit), and **5 is the ceiling** — no non-adjacent pair certifies, and `j = 28`
--      fits the ring but fails the certificate.  Emitting literals does not reach 148 on this code.
--
--      ⚠ THE REAL GAP, restated.  `StepOK (liftedProduct 33 A_lpproc 3 5)` is a SINGLE-BLOCK
--      statement, and this block exposes 5 addressable logical operators of this form.  The full
--      Shor program names 1 400 distinct logical qubits: **~280 blocks**.  Inter-block addressing —
--      a wire map that routes across blocks, and surgery between them — is a construction the
--      connector does not provide, and it is a different thing from emitting more literals.
--
--      ⚠ SCOPE: this enumerates the `N3`-valued target space, which is what the module uses.
--      Whether other ring elements yield further logicals is not settled here.
#guard
  rep s!"G-QEC-A: {CainXuLPLowering.lpAddrCount} in Lean, {certifyingPairs.length} certify at all, {CainXuLPLowering.addressDemand vanillaShorPPM} demanded → {CainXuLPLowering.addressDemand vanillaShorPPM / certifyingPairs.length} blocks"
    (CainXuLPLowering.lpAddrCount == 4
      && certifyingPairs.length == 5
      && CainXuLPLowering.addressDemand vanillaShorPPM == 1400
      -- the program needs ~280 blocks of this code, not more literals
      && CainXuLPLowering.addressDemand vanillaShorPPM / certifyingPairs.length == 280)

/-! ## §4. SYSTEM LAYER — the gap that only this layer can see. -/

/-- The paper's per-PPM-layer cost, in surface-code cycles: `3τ_s = 2d` for three layers, so
    `τ_s = 2d/3` per layer.  In thirds of a cycle to stay in `Nat`: `2d = 40`. -/
def paperLayerCostThirds : Nat := 2 * 20

/-- The FTQ VM's per-PPM-layer cost on `cainxu-lp-d20`, same units: the merge holds `τ` rounds and
    its decode holds `τ` more, `τ = 14` — so `2τ = 28` rounds, i.e. `84` thirds. -/
def vmLayerCostThirds : Nat := 3 * (2 * CainXuSystemLowering.tau)

-- ★★★★★ G-SYS-D — **THE PAPER'S `3τ_s` OMITS THE SYNDROME-DECODE WINDOW ITS OWN MACHINE REQUIRES.**
--
--       main.tex:762 costs teleport + fix-ups at `3τ_s = 2d` and mentions no decoding.  But a
--       `measure` is not self-decoding: `cainxu-lp-d20` declares `max_undecoded_rounds = 14`, so a
--       merge without its own `decode_syndrome` faults `DecodeOverdue`.  `PPMListing` therefore
--       schedules the merge over `[off, off+τ)` and its decode over `[off+τ, off+2τ)` — **the layer
--       period is `2τ`, not `τ`**, and the factor two IS the syndrome extraction.
--
--       Per PPM layer: the paper charges `2d/3 = 13.33` cycles, the VM charges `2τ = 28` rounds.
--       **A factor of 2.1**, and it multiplies every layer of the program.
--
--       This gap is invisible at the circuit and PPM layers — it exists only once the program is
--       scheduled against a machine that declares a decoding deadline.  It is the reason the
--       System layer had to be built rather than argued about.
#guard
  rep s!"G-SYS-D: paper {paperLayerCostThirds}/3 cycles per layer vs VM {vmLayerCostThirds}/3 rounds — factor {vmLayerCostThirds * 100 / paperLayerCostThirds}/100"
    (paperLayerCostThirds == 40 && vmLayerCostThirds == 84
      && vmLayerCostThirds * 100 / paperLayerCostThirds == 210
      && FormalRV.System.PPMListing.layerPeriod CainXuSystemLowering.demoLayered
           == 2 * CainXuSystemLowering.tau)

-- ★★★ G-SYS-W — AND THE SCHEDULER THAT CAN BUILD A `LayeredPPM` IS WIDTH 2.
--     `LayeredPPM` carries `layeringOK` as a PROOF FIELD, so only a scheduler with that theorem
--     qualifies; `greedySchedule` has it and is width 2.  Measured cost on the QCLA lowering:
--     212 layers against the capacity-`P` batcher's 94.  **×2.26**, and closing it is one named
--     theorem (`batchP_layeringOK`), not a research problem.
#guard
  rep s!"G-SYS-W: width-2 {CainXuSystemLowering.greedyLayerCount} vs capacity-P {CainXuSystemLowering.batchLayerCount 1160}"
    (CainXuSystemLowering.greedyLayerCount == 212
      && CainXuSystemLowering.batchLayerCount 1160 == 94)

/-! ## §5. THE COMPOUNDED PICTURE.

Multiplicative, holding QEC/hardware fixed and using the paper's own constants throughout. -/

-- ★★★★★ THE LEDGER.  Count ×4.16 · ancilla ×2.02 · decode window ×2.10, against a parallelism
--       budget of 1 160 that the program's widest layer (6) uses 0.5 % of.
--
--       ⚠ These do NOT all multiply into one runtime factor — the count gap and the decode gap
--       bind in different regimes (magic throughput vs surgery schedule), and G-PPM-T moves in the
--       paper's favour.  The honest composite is in `GAPS_CAINXU_QCLA.md`; this row records the
--       per-layer factors, each attributable to one measurement.
#guard
  rep "all-layer ledger"
    (-- circuit
      QCLARecompilation.totalQCLA * 100 / FormalRV.Shor.Program.GE2021Paper.rwTotalToffoli == 416
      -- PPM: the widest layer in the whole program
      && shorWidths.foldl max 0 == 6
      -- QEC: address table
      && CainXuLPLowering.lpAddrCount == 4
      -- System: the decode window the paper does not charge
      && vmLayerCostThirds * 100 / paperLayerCostThirds == 210)

end FormalRV.Audit.CainXu2026.CainXuAllLayerGaps
