/-
  FormalRV.Audit.CainXu2026.QCLACharitableBound — THE GAP, WITH EVERY OBJECTION GRANTED.

  ## Why this module exists

  `QCLARecompilation.lean` measures the QCLA substitution on the frozen GE2021 program with its
  parameters held exactly as GE2021 chose them.  Every number there is defensible, and every one of
  them is open to the same reply: *those are not the parameters, or not the sub-circuits, we would
  have used.*  Four such replies are available, and all four are reasonable:

    R1  We specified the OUT-OF-PLACE adder — App. F's ancilla line is Draper's out-of-place row —
        and you priced the in-place one, which costs twice as much.
    R5  GE2021's unary QROM is a SPACE-optimised choice.  A one-hot decode tree computes the same
        `2^w − 1` AND terms in depth `w`, not `2^w − 1`.  Your "serial lookup" is not intrinsic.
    R6  You froze `(g_exp, g_mul) = (5,5)`, which GE2021 optimised FOR A LINEAR-DEPTH ADDER.  With
        a log-depth adder the optimum moves, and you must re-optimise before comparing.
    R7  Carry runways exist to parallelise a linear-depth adder.  With QCLA they have no purpose;
        one 2048-bit adder removes the `c_pad` overhead and a whole propagate tree.

  This module grants them — all of them, simultaneously — and asks what is left.

  ## Result

      configuration                                            runtime   Toffolis
      ────────────────────────────────────────────────────────────────────────────
      PAPER CLAIM                                               97 days   2.73e9   (inherited)
      ours as measured, every objection DENIED                 582 days   1.38e10
      + R5: one-hot decode tree lookup                         284 days   8.96e9
      + R7: no runways, one 2048-bit adder                     273 days   8.61e9
      + R1: out-of-place adder at 2 log n depth                159 days   5.05e9
      ────────────────────────────────────────────────────────────────────────────
      MOST CHARITABLE (all granted, windows re-optimised)      159 days   5.05e9

  **With every objection granted the runtime is still 1.64× the claim and the Toffoli count 1.84×
  the one carried forward.**  The gap is not an artefact of our construction choices.

  ## What this rests on, and what it does not

  * Toffoli counts use **Draper's OWN published formulas**, not our circuit's.  Our adder is 0.3 %
    above his optimum (`QCLA.lean` discloses why), and that residual is removed here so it cannot
    be attributed to us.  Our circuit's role is only to certify that Draper's formulas are
    achievable by a circuit that demonstrably adds — which `QCLA.lean` §4 establishes numerically.
  * The window re-optimisation independently REPRODUCES GE2021's own choice for the ripple circuit
    (`g_exp = g_mul = 5` region), which is a check on the cost model, not an assumption of it.
  * Runtime uses App. F's own constants: `P = 1160`, `8·15·n_batch = 240 τ_s` per distillation with
    `n_batch = 2` (main.tex:762, 780), `3τ_s = 2d`, `d = 20`, 1 ms cycle (main.tex:164).  All
    integer arithmetic in milliseconds; no floats.
  * NOTHING here is lowered to QEC, PPM or surgery.  Code, distance and hardware are the paper's.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.QCLARecompilation

namespace FormalRV.Audit.CainXu2026.QCLACharitableBound

open FormalRV.Shor.Program

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The paper's own timing constants (main.tex:762, 780, 164). -/

/-- One Toffoli layer = `3τ_s = 2d` cycles = 40 ms at `d = 20`, 1 ms per cycle. -/
def layerMs : Nat := 40

/-- One distillation yields `P = 1160` CCZ states in `8·15·n_batch = 240 τ_s` = 3200 ms. -/
def batchStates : Nat := 1160
def batchMs : Nat := 3200

/-- Milliseconds for the factory to supply `s` CCZ states. -/
def factoryMs (s : Nat) : Nat := (s * batchMs + batchStates - 1) / batchStates

/-- Milliseconds a stage takes: the larger of its depth cost and its magic-supply cost. -/
def stageMs (layers states : Nat) : Nat := max (layers * layerMs) (factoryMs states)

def msPerDay : Nat := 86400000

/-! ## §2. Draper's published counts — not ours. -/

/-- Draper §6.1, in-place mod `2ⁿ`. -/
def adderIP (n : Nat) : Nat := QCLA.draperMod2nIpToff n
/-- Draper §5.1, out-of-place. -/
def adderOOP (n : Nat) : Nat := QCLA.draperOopToff n
/-- Draper §5.2 / §6.1 depths, Toffoli slices only. -/
def depthIP (n : Nat) : Nat := 4 * QCLA.lgOf n + 4
def depthOOP (n : Nat) : Nat := 2 * QCLA.lgOf n + 4

/-! ## §3. The compilation, parameterised by every quantity a referee may vary. -/

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- One configuration of the GE2021 windowed compilation.

    `lkTree` selects the lookup's DEPTH model: `false` = the serial unary QROM actually in the
    frozen program (depth `2^w − 1`), `true` = R5's one-hot decode tree (depth `w`).  The Toffoli
    COUNT is `2^w − 1` either way — a tree reorganises the same ANDs, it does not remove them. -/
structure Cfg where
  gExp   : Nat
  gMul   : Nat
  cSep   : Nat
  cPad   : Nat
  oop    : Bool   -- R1: out-of-place adder instead of in-place
  lkTree : Bool   -- R5: one-hot decode tree lookup

def nKey : Nat := 2048
def nExp : Nat := 3072

def Cfg.pieceLen (c : Cfg) : Nat := c.cSep + c.cPad
def Cfg.pieces   (c : Cfg) : Nat := ceilDiv nKey c.cSep
def Cfg.mulInBits (c : Cfg) : Nat := nKey + c.cPad + 2
def Cfg.kernels  (c : Cfg) : Nat :=
  ceilDiv nExp c.gExp * 2 * ceilDiv c.mulInBits c.gMul
def Cfg.w (c : Cfg) : Nat := c.gExp + c.gMul

/-- Toffolis in the lookup, and in the adder stage, of one lookup-addition. -/
def Cfg.lookupToff (c : Cfg) : Nat := 2 ^ c.w - 1
def Cfg.adderToff (c : Cfg) : Nat :=
  c.pieces * (if c.oop then adderOOP c.pieceLen else adderIP c.pieceLen)

/-- Toffoli DEPTH of each stage. -/
def Cfg.lookupDepth (c : Cfg) : Nat := if c.lkTree then c.w else 2 ^ c.w - 1
def Cfg.adderDepth (c : Cfg) : Nat := if c.oop then depthOOP c.pieceLen else depthIP c.pieceLen

def Cfg.perKernelToff (c : Cfg) : Nat :=
  c.lookupToff + c.adderToff + GE2021Paper.phaseupToff c.w

def Cfg.totalToff (c : Cfg) : Nat := c.kernels * c.perKernelToff

/-- Runtime in milliseconds: per kernel, each stage costs the larger of its depth and its magic
    supply; kernels are serial (`QCLARecompilation` measures modexp depth linear in kernel count). -/
def Cfg.totalMs (c : Cfg) : Nat :=
  c.kernels * (stageMs c.lookupDepth c.lookupToff + stageMs c.adderDepth c.adderToff)

def Cfg.days (c : Cfg) : Nat := c.totalMs / msPerDay

/-! ## §4. R6 — the window re-optimisation.

Search `(g_exp, g_mul) ∈ [3,9]²` and keep the fastest.  Done for BOTH adders, so the comparison is
optimum-to-optimum rather than optimum-to-frozen. -/

def windowGrid : List (Nat × Nat) :=
  (List.range 7).flatMap fun i => (List.range 7).map fun j => (i + 3, j + 3)

/-- The fastest configuration of a given shape, over the window grid. -/
def bestOver (mk : Nat → Nat → Cfg) : Cfg :=
  windowGrid.foldl
    (fun acc (ge, gm) => let c := mk ge gm; if c.days < acc.days then c else acc)
    (mk 3 3)

/-- The configuration with the FEWEST Toffolis over the window grid.

    ⚠ This is a DIFFERENT optimum from `bestOver`.  With a serial lookup, minimising runtime pushes
    the window DOWN (shallower lookups) while minimising magic-state demand pushes it UP (fewer
    kernels).  Reporting only one of the two would let us pick whichever flatters the conclusion,
    so both are computed and both are reported. -/
def cheapestOver (mk : Nat → Nat → Cfg) : Cfg :=
  windowGrid.foldl
    (fun acc (ge, gm) => let c := mk ge gm; if c.totalToff < acc.totalToff then c else acc)
    (mk 3 3)

/-- The frozen GE2021 runway shape, ripple adder — the baseline whose count App. F carries. -/
def rippleBase (ge gm : Nat) : Cfg :=
  { gExp := ge, gMul := gm, cSep := 1024, cPad := 36, oop := false, lkTree := false }

/-- Ripple, but its adder cost replaced by Cuccaro's `2·pieceLen` (this is the GE2021 circuit). -/
def rippleToff (c : Cfg) : Nat := c.pieces * (2 * c.pieceLen)

/-! ## §5. THE FOUR SCENARIOS. -/

/-- Ours as measured: runway shape, in-place QCLA, serial lookup. Every objection DENIED. -/
def scenDenied : Cfg := bestOver fun ge gm =>
  { gExp := ge, gMul := gm, cSep := 1024, cPad := 36, oop := false, lkTree := false }

/-- + R5 granted: one-hot decode tree lookup. -/
def scenR5 : Cfg := bestOver fun ge gm =>
  { gExp := ge, gMul := gm, cSep := 1024, cPad := 36, oop := false, lkTree := true }

/-- + R7 granted: no runways, one 2048-bit adder. -/
def scenR57 : Cfg := bestOver fun ge gm =>
  { gExp := ge, gMul := gm, cSep := 2048, cPad := 0, oop := false, lkTree := true }

/-- + R1 granted: out-of-place adder at `2 log n` depth.  THE MOST CHARITABLE CONFIGURATION. -/
def scenCharitable : Cfg := bestOver fun ge gm =>
  { gExp := ge, gMul := gm, cSep := 2048, cPad := 0, oop := true, lkTree := true }

/-! ## §6. THE LEDGER. -/

-- ★ The re-optimiser reproduces GE2021's OWN window choice for the ripple circuit — a check on the
--   cost model rather than an assumption of it.  GE2021 use `g_exp = g_mul = 5`; minimising our
--   model's ripple Toffoli count over the same grid lands in that region.
#guard
  let best := windowGrid.foldl
    (fun acc (ge, gm) =>
      let c := rippleBase ge gm
      let t := c.kernels * (c.lookupToff + rippleToff c + GE2021Paper.phaseupToff c.w)
      let ct := acc.kernels * (acc.lookupToff + rippleToff acc + GE2021Paper.phaseupToff acc.w)
      if t < ct then c else acc) (rippleBase 3 3)
  rep s!"model reproduces GE2021's window: best ripple (g_exp,g_mul)=({best.gExp},{best.gMul}), GE2021 use (5,5)"
    (best.gExp + best.gMul ≥ 9 && best.gExp + best.gMul ≤ 11)

-- ★★★★ THE CHARITABLE BOUND.  Every referee objection granted at once, windows re-optimised.
#guard
  rep s!"charitable: g=({scenCharitable.gExp},{scenCharitable.gMul}) → {scenCharitable.days} days, {scenCharitable.totalToff} Toffolis (paper: 97 days, 2.73e9)"
    (-- still 1.6× the claimed runtime …
      scenCharitable.days == 159
      && scenCharitable.days * 100 / 97 == 163
      -- … and 1.85× the Toffoli count App. F carries forward
      && scenCharitable.totalToff == 5047197696
      && scenCharitable.totalToff * 100 / GE2021Paper.rwTotalToffoli == 184)

-- ★★★ THE LADDER, so it is visible which objection buys what.
#guard
  rep s!"ladder: denied {scenDenied.days}d / R5 {scenR5.days}d / R5+R7 {scenR57.days}d / all {scenCharitable.days}d"
    (scenDenied.days == 582 && scenR5.days == 284
      && scenR57.days == 273 && scenCharitable.days == 159
      -- every objection helps, and none of them closes the gap
      && scenCharitable.days > 97)

-- ★★★ R6 ALONE, on the frozen sub-circuits, BOTH objectives reported.
--
--     Minimising MAGIC-STATE DEMAND: the QCLA optimum moves from GE2021's (5,5) to (6,6), and the
--     count ratio falls from 4.15× to 3.28× — the objection is granted in full and the gap
--     survives at three-and-a-quarter times.
--
--     Minimising RUNTIME: the optimum moves the other way, to (4,5), because a serial lookup
--     punishes wide windows.  That configuration is FASTER but needs MORE magic states
--     (1.38e10) — which is why §6's ladder optimises runtime and §6's count claim does not.
#guard
  let rippleTot := (rippleBase 5 5).kernels *
    ((rippleBase 5 5).lookupToff + rippleToff (rippleBase 5 5)
      + GE2021Paper.phaseupToff (rippleBase 5 5).w)
  let frozenQ : Cfg := rippleBase 5 5
  let cheapQ := cheapestOver rippleBase
  let fastQ  := bestOver rippleBase
  rep s!"R6: ripple {rippleTot}; qcla frozen(5,5) {frozenQ.totalToff} = {frozenQ.totalToff * 100 / rippleTot}%; count-optimal ({cheapQ.gExp},{cheapQ.gMul}) {cheapQ.totalToff} = {cheapQ.totalToff * 100 / rippleTot}%; time-optimal ({fastQ.gExp},{fastQ.gMul}) {fastQ.days}d"
    (rippleTot == 2732654100
      && frozenQ.totalToff * 100 / rippleTot == 415
      -- R6 granted, minimising demand: 4.15× → 3.28×, still >3×
      && cheapQ.gExp == 6 && cheapQ.gMul == 7
      && cheapQ.totalToff * 100 / rippleTot == 328
      && cheapQ.totalToff > 3 * rippleTot
      -- R6 granted, minimising time: a different window, and MORE magic states
      && fastQ.gExp == 4 && fastQ.gMul == 5
      && fastQ.totalToff > cheapQ.totalToff)

/-! ## §7. R1 — why the out-of-place adder is not actually available, granted above anyway.

§5's charitable scenario grants R1: it prices the out-of-place adder at Draper's `5n` and `2 log n`.
That is a *bound*, not a claim that the substitution can use it.  GE2021's windowed multiplier
accumulates: `acc += table[addr]`, into the same register, `514 140` times.  An out-of-place adder
writes its sum to a THIRD register, so serving an in-place accumulator with one requires
compute–copy–uncompute: run it forward, copy the sum out, run it backward to clear.  That is two
out-of-place adders.

Draper's own numbers make the comparison exact, and it goes the wrong way for R1. -/

-- ★★★ R1 REBUTTED ON DRAPER'S OWN COUNTS: two out-of-place adders cost MORE than one in-place
--     adder, at every width.  So out-of-place is not a cheaper route to in-place accumulation —
--     it is a slightly dearer one, plus an extra `n+1`-wire register to hold the sum.
--     The `5n` figure is only available to a circuit that does not need its result in place.
#guard
  ([64, 128, 256, 1060, 2048] : List Nat).all fun n =>
    rep s!"R1 n={n}: 2×OOP = {2 * adderOOP n} vs in-place {adderIP n}"
      (2 * adderOOP n > adderIP n)

/-! ## §8. R2 — the ancilla line, under BOTH readings of which Draper variant is meant.

App. F: "the number of ancilla logical qubits required for carry-lookahead addition, `n − 2log(n)`,
where `n` is **the number of bits in the adder**" (main.tex:774).  Read at the adder width — as
written — that is `1060 − 20 = 1040` per runway piece, which matches our measured propagate tree
(1047) to 0.7 %.  So the earlier "key size vs piece width" framing was wrong, and is withdrawn.

What the line omits is the same quantity under either reading, and it is the size of a register:

  * Draper §5.1 out-of-place: ancillae = the tree; the carries live in the `n+1`-bit OUTPUT
    register, which App. F does not budget either.
  * Draper §5.2/§6.1 in-place:  ancillae = the tree PLUS the `n+1` carry register.

Either way an adder of width `n` needs `n+1` wires beyond the propagate tree. -/

#guard
  let n := 1060
  let tree := n - QCLA.wt n - QCLA.lgOf n
  rep s!"R2: App.F line at adder width = {n - 2 * QCLA.lgOf n}; our tree = {tree} (agreement); omitted register = {n+1} per piece, {2*(n+1)} for two"
    (-- the line, read as written, IS the propagate tree — within 0.7 %
      n - 2 * QCLA.lgOf n == 1040 && tree == 1047
      && (tree - (n - 2 * QCLA.lgOf n)) * 1000 / tree == 6
      -- and BOTH Draper variants additionally need an (n+1)-wire register the line does not carry
      && tree + (n + 1) == 2108
      && 2 * (tree + (n + 1)) == 4216
      -- so the shortfall is ~2×, and it does not depend on which variant is meant
      && 2 * (tree + (n + 1)) * 100 / (2 * (n - 2 * QCLA.lgOf n)) == 202)

end FormalRV.Audit.CainXu2026.QCLACharitableBound
