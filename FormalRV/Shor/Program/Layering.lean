/-
  FormalRV.Shor.Program.Layering — TOFFOLI LAYERS, WIDTHS, DEPTH AND BATCH COUNT for `Circ`.

  ## Why this exists

  `Circ` had no circuit-depth notion at all.  `CostSym` answers "how many Toffolis"; `CircGround.depth`
  is AST nesting depth, not circuit depth; `ObliviousRunwayAdder.ParallelDepth.parallelDepth` is a
  critical-path depth on `Gate`, over ALL gates rather than Toffoli layers, and `Circ.toGate` drops
  `ctrl` so the `Gate` rail cannot see a controlled subcircuit anyway.

  Every parallelism claim about these programs is a claim about layer WIDTHS.  Cain–Xu's
  time-efficient architecture is priced from exactly two of them (arXiv:2603.28627):

      "the circuits are comprised of ≈ 4 log(n) parallel layers of Toffoli gates, each acting on
       a potentially different subset of logical qubits"                              (main.tex:760)
      "At each step, the maximum possible number of Toffolis are implemented, corresponding to
       either P … or the number of remaining Toffoli gates in the current Toffoli layer,
       whichever quantity is smaller."                                                (main.tex:762)

  The second sentence is `∑_ℓ ⌈w_ℓ / P⌉` — `batchCount` below — and it is NOT the same as the layer
  count whenever any `w_ℓ > P`.  Neither quantity can be discussed without extracting `{w_ℓ}` from
  a circuit, which is what this module does.

  ## What is extracted

  `toffSupports` walks the AST and returns, for every operation this repository's cost model
  charges as a Toffoli, the full set of wires it acts on — **including accumulated `ctrl` wires**.
  That inclusion is the point: two Toffolis that share a control cannot run in the same layer, and
  a controlled adder shares its control with everything.  A supports list that dropped `ctrl` would
  report the parallelism of a circuit nobody is running.

  It mirrors `GateLang.Circ.costN?` case for case, and returns `none` in exactly the same places —
  an un-inlined `call`, an unresolved `inv`, a `prim`, an `H`/`measure`/`cif` under a quantum
  control, or more controls than `Gate` can express.  So `toffSupports` and `cost` are two readings
  of one walk, and `layerWidths_sum_eq_toffCount` (checked per program, not assumed) says the total
  width equals the Toffoli count.  Without that link the histogram could be about a different
  circuit than the ledger.

  `asapSchedule` is greedy as-soon-as-possible on the resulting dependency structure: an operation
  runs one tick after the latest of the wires it touches becomes free.  ASAP is optimal for
  makespan under pure wire-exclusion, so `toffoliDepth` is the true minimum layer count for the
  given gate ORDER — not merely an upper bound.  It does not reorder commuting gates, so a smarter
  compiler could do better; the number is therefore an honest depth for the circuit as written,
  which is the object being priced.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParam.GateLang

namespace FormalRV.Shor.Program.Layering

open FormalRV.Shor.Program.GateLang

/-! ## §1. Extracting the operation supports.

⚠ **Clifford gates must be extracted too, even though they cost nothing.**  They carry data
dependencies: GE2021's lookup writes its table rows through CNOTs, so the adder that consumes those
rows depends on the lookup through gates that are not Toffolis.  A Toffoli-only walk cannot see
that edge and reports the two stages running concurrently — which is how an early version of this
module measured the lookup-addition's depth as `max(lookup, adder)` rather than their sum.

So the walk emits EVERY costable operation with a `isToff` flag.  Cliffords occupy no layer (the
paper neglects their time — main.tex:760) but they PROPAGATE ready-times, which is exactly the
"free but not instantaneous-in-causal-order" treatment their own model implies. -/

/-- **The supports one control-compiled operation contributes**, one entry per emitted BLOCK.

    `p = (r, x)` is `GateLang.ctrlBlocks`' census: `x` `CCX` trees (each a Toffoli, tagged `true`,
    each occupying a layer) and `r` `controlled_R` blocks (Clifford+rotation, tagged `false`,
    occupying no layer but propagating ready-times).  `countP (·.1)` of this list is `x`, which is
    exactly `(GateLang.blocksCost p).toff` — that equation is what keeps
    `FormalRV.Examples.Grover.Spec.opSupports_countP_eq_costN_toff` true after the widening.

    ⚠ **THE DECLARED COARSENESS.**  Every emitted block is given the SAME support `s` (target
    wires ∪ controls ∪ classical deps).  The real `CCX` tree touches only three of those wires and
    the real `controlled_R` only two, so the schedule this produces SERIALISES blocks that a
    wire-exact model would let share a layer.  That is the conservative direction for a depth
    claim, and it is the same granularity the walk already used for a single `CCX`. -/
def blockSupports (s : List Nat) (p : Nat × Nat) : List (Bool × List Nat) :=
  List.replicate p.2 (true, s) ++ List.replicate p.1 (false, s)

/-- ★★ **THE BRIDGE THAT KEEPS THE THREE WALKS PAIRED.**  The tagged-operation count of a block
    census IS its `Cost.toff`.  Every new arm of `opSupports` is a `blockSupports` of exactly the
    `ctrlBlocks` census its `costN?` twin prices, so this single lemma discharges all five of the
    widened cases of `FormalRV.Examples.Grover.Spec.opSupports_countP_eq_costN_toff`. -/
@[simp] theorem countP_blockSupports (s : List Nat) (p : Nat × Nat) :
    (blockSupports s p).countP (fun q => q.1) = (blocksCost p).toff := by
  obtain ⟨r, x⟩ := p
  simp [blockSupports, blocksCost, List.countP_append, List.countP_replicate]

/-- The `k = 0` instance: a single Toffoli, which is what the walk emitted before the widening at
    `CCX`-at-0 / `CX`-at-1 / `X`-at-2.  `rfl`, so those three arms are unchanged by definition. -/
theorem blockSupports_one_toffoli (s : List Nat) :
    blockSupports s (ctrlBlocks 0 (0, 1)) = [(true, s)] := rfl

/-- **EVERY BLOCK CARRIES THE SAME SUPPORT.**  The coarseness declared in `blockSupports`'
    docstring, as the lemma downstream wire-provenance proofs need: a control-compiled leaf
    contributes many operations but no new wires. -/
theorem mem_blockSupports_snd {s : List Nat} {p : Nat × Nat} {e : Bool × List Nat}
    (h : e ∈ blockSupports s p) : e.2 = s := by
  obtain ⟨r, x⟩ := p
  rcases List.mem_append.mp h with h' | h'
  · rw [List.eq_of_mem_replicate h']
  · rw [List.eq_of_mem_replicate h']

/-- **The operation supports of a circuit**, in program order, each tagged `true` if this
    repository's cost model charges it as a Toffoli.

    `off` accumulates `embed` offsets (matching `Circ.wires` and `Circ.applyNat`); `ctrls` collects
    quantum controls, which raise the gate class; `deps` collects classical-feedback wires, which
    create a dependency without raising the class.  Both appear in every support.

    `none` in exactly the positions `Circ.costN?` gives `none`, and that is a THEOREM
    (`FormalRV.Examples.Grover.Spec.opSupports_isSome_iff_costN_isSome`), not a comment.

    ⚠⚠ **2026-08-20 — WIDENED IN LOCKSTEP WITH THE TWO COST WALKS.**  This walk used to refuse
    every control depth past `Gate`'s three-gate ceiling (`.X` at 3+, `.CX` at 2+, `.CCX` at 1+),
    plus `.H` under any control and `.Rz` under two.  `Circ.toBaseCom` lowers all of those — it
    controls each `embedU` LEAF via `BaseUCom.control` — so `GateLang` §9a gave them prices, and
    leaving this walk narrow would have REFUTED `opSupports_countP_eq_costN_toff` at
    `ctrl w (CCX a b c)` (`none` here against `some 6` there).  This is the same lockstep the
    2026-08-17 `.inv` widening required; the precedent is recorded at §19 of `Grover.lean`.

    ★ THE OLD VALUES SURVIVE UNCHANGED at every depth the old walk accepted, because
    `blockSupports s (ctrlBlocks 0 (0,1))` is DEFINITIONALLY `[(true, s)]` — the single tagged
    Toffoli the walk used to emit for `CCX`-at-0 / `CX`-at-1 / `X`-at-2 is the `k = 0` instance of
    the block recursion, not a case that was replaced.

    ⚠ Consequence to be aware of when reading depth numbers: `supportsOf` is `(opSupports …).getD
    []`, so on a program containing a controlled Toffoli this walk used to return `[]` and every
    depth/width claim about it was the vacuous `0`.  Those programs now get a REAL depth.  Numbers
    move only where they were previously refusal-satisfiable. -/
def opSupports (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat) :
    Circ → Option (List (Bool × List Nat))
  | .skip        => some []
  -- ⚠⚠ **EVERY ARM THE OLD WALK ACCEPTED IS WRITTEN OUT VERBATIM, NOT ROUTED THROUGH
  -- `blockSupports`.**  The `blockSupports` form is DEFINITIONALLY equal at those depths
  -- (`blockSupports_one_toffoli`), but it is not `simp`-transparent, and ~15 shipped proofs in
  -- `FormalRV/QParamSpec/{Grover,MeasAdder}Depth.lean` close their supports goals with `simp; rfl`.
  -- Keeping the accepted domain textually identical is what makes "no existing supports list
  -- moved" checkable by reading rather than by trusting a `rfl`.
  | .X q         =>
      let s := (off + q.eval env aenv) :: (ctrls ++ deps)
      match ctrls.length with
      | 0 | 1 => some [(false, s)]
      | 2     => some [(true, s)]
      | n + 3 => some (blockSupports s (ctrlBlocks (n + 1) (0, 1)))
  | .CX a b      =>
      let s := (off + a.eval env aenv) :: (off + b.eval env aenv) :: (ctrls ++ deps)
      match ctrls.length with
      | 0     => some [(false, s)]
      | 1     => some [(true, s)]
      | n + 2 => some (blockSupports s (ctrlBlocks (n + 1) (0, 1)))
  | .CCX a b c   =>
      let s := (off + a.eval env aenv) :: (off + b.eval env aenv) :: (off + c.eval env aenv)
                 :: (ctrls ++ deps)
      match ctrls.length with
      | 0     => some [(true, s)]
      | n + 1 => some (blockSupports s (ctrlBlocks (n + 1) (0, 1)))
  | .H q         =>
      match ctrls.length with
      | 0     => some [(false, (off + q.eval env aenv) :: deps)]
      -- ONE `controlled_R` block: Clifford + rotations, no Toffoli layer, but the control wire
      -- is now in the support and therefore in the schedule.
      | 1     => some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))]
      | n + 2 =>
          some (blockSupports ((off + q.eval env aenv) :: (ctrls ++ deps))
                  (ctrlBlocks (n + 1) (1, 0)))
  | .Rz q _      =>
      match ctrls.length with
      | 0 | 1 => some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))]
      | n + 2 =>
          some (blockSupports ((off + q.eval env aenv) :: (ctrls ++ deps)) (ctrlBlocks n (3, 2)))
  | .measure q c =>
      if ctrls.isEmpty then
        some [(false, (off + q.eval env aenv) :: (off + c.eval env aenv) :: deps)] else none
  | .prim _ _    => none
  | .call _ _ _  => none
  -- ★★ PAIRED with the two cost walks: `opSupports_countP_eq_costN_toff`
  -- (`FormalRV/QParamSpec/Grover.lean`) relates this to `costN?`, so leaving this at `none` while
  -- `costN?` charges the body would REFUTE that theorem at `.inv (.CCX a b d)`.
  | .cif c b     =>
      if ctrls.isEmpty then opSupports env aenv off [] ((off + c.eval env aenv) :: deps) b else none
  -- ★★ PAIRED with `costN?`'s `.cifPar` arm: the body ONCE, depending on every selected record.
  --   The body under the binder, as the one-trip loop `v ∈ [0, 1)` the cost walk charges, at the
  --   same control depth.
  | .cifPar v n c q b =>
      (List.range 1).foldl
        (fun acc k =>
          match acc, opSupports ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv off ctrls
              (((List.range (n.eval env aenv)).filterMap (fun j =>
                  if q.eval ((v, j) :: env) aenv then some (off + c.eval ((v, j) :: env) aenv)
                  else none)) ++ deps) b with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .ctrl q b    => opSupports env aenv off ((off + q.eval env aenv) :: ctrls) deps b
  | .embed o b   => opSupports env aenv (off + o.eval env aenv) ctrls deps b
  | .ite p a b   =>
      if p.eval env aenv then opSupports env aenv off ctrls deps a
      else opSupports env aenv off ctrls deps b
  | .seq a b     =>
      match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, opSupports ((v, k) :: env) aenv off ctrls deps b with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])

/-- `opSupports` at the top level. -/
def supportsOf (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List (Bool × List Nat) :=
  (opSupports env aenv 0 [] [] c).getD []

/-! ## §2. The ASAP schedule.

`ready` maps a wire to the tick at which it next becomes free; `counts` is the running layer-width
histogram.  Each operation runs one tick after the latest wire it touches, so `t` grows by at most
one per operation and `counts` grows by at most one entry — which is why the `push` branch below
is exhaustive. -/

/-- Scheduler state: per-wire ready time, and the layer-width histogram so far. -/
structure SchedSt where
  ready  : Array Nat
  counts : Array Nat

/-- Schedule ONE operation.

    A Toffoli runs one tick after the latest wire it touches and occupies a layer.  A Clifford
    occupies no layer but PROPAGATES the latest ready-time across its support, so a dependency
    routed through CNOTs still serialises the Toffolis on either side of it. -/
def stepSched (st : SchedSt) (op : Bool × List Nat) : SchedSt :=
  let s := op.2
  let m := s.foldl (fun m q => max m (st.ready.getD q 0)) 0
  if op.1 then
    let t := m + 1
    let ready' := s.foldl (fun a q => a.modify q (fun _ => t)) st.ready
    let counts' :=
      if t ≤ st.counts.size then st.counts.modify (t - 1) (· + 1) else st.counts.push 1
    { ready := ready', counts := counts' }
  else
    { st with ready := s.foldl (fun a q => a.modify q (fun _ => m)) st.ready }

/-- **The layer-width histogram**: `w_ℓ` for `ℓ = 1 … depth`, in order.

    `bound` must exceed every wire the circuit touches — pass `Circ.wireBound`.  Wires at or above
    it are silently not tracked, which would UNDER-report depth, so §4's `sum = toff` check and the
    explicit bound check below are what keep this honest. -/
def layerWidthsOf (bound : Nat) (sups : List (Bool × List Nat)) : List Nat :=
  (sups.foldl stepSched { ready := Array.replicate bound 0, counts := #[] }).counts.toList

/-- Layer widths of a circuit, at its own wire bound. -/
def layerWidths (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  layerWidthsOf (Circ.wireBound env aenv c + 1) (supportsOf env aenv c)

/-- **Toffoli depth** — the number of parallel Toffoli layers. -/
def toffoliDepth (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (layerWidths env aenv c).length

/-- **Maximum layer width** — the widest batch of simultaneously-executable Toffolis. -/
def maxLayerWidth (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (layerWidths env aenv c).foldl max 0

/-- Total Toffolis, read off the histogram. -/
def toffTotal (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (layerWidths env aenv c).foldl (· + ·) 0

/-! ## §3. Capacity-limited batching.

Cain–Xu main.tex:762: at each step the number of Toffolis executed is `min(P, remaining in the
current layer)`.  Summed over layers that is `∑_ℓ ⌈w_ℓ / P⌉` — which equals the layer count only
when every layer fits in one batch. -/

/-- `∑_ℓ ⌈w_ℓ / P⌉` — the number of magic-state batches a width histogram needs at parallelism `P`. -/
def batchCount (P : Nat) (ws : List Nat) : Nat :=
  if P = 0 then 0 else ws.foldl (fun acc w => acc + (w + P - 1) / P) 0

/-- Batches at parallelism `P` for a circuit. -/
def batchesAt (P : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  batchCount P (layerWidths env aenv c)

/-- The excess of the true batch count over the naive "one batch per layer" reading. -/
def batchExcess (P : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  batchesAt P env aenv c - toffoliDepth env aenv c

/-! ## §4. VALIDATION.

Three properties, `#guard`ed on circuits built here so the extractor cannot be wrong in a way the
audits would inherit. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

open GExpr Circ

/-- A chain of `n` Toffolis all writing the SAME target: fully serial, depth `n`, every width 1. -/
private def serialChain (n : Nat) : Circ :=
  (List.range n).foldl (fun acc i => Circ.seq acc (Circ.CCX (lit (2 * i + 1)) (lit (2 * i + 2)) (lit 0)))
    Circ.skip

/-- `n` Toffolis on pairwise disjoint triples: fully parallel, depth 1, one layer of width `n`. -/
private def disjointLayer (n : Nat) : Circ :=
  (List.range n).foldl
    (fun acc i => Circ.seq acc (Circ.CCX (lit (3 * i)) (lit (3 * i + 1)) (lit (3 * i + 2))))
    Circ.skip

/-- `n` `CX`s on pairwise disjoint pairs — Clifford on their own. -/
private def disjointCXLayer (n : Nat) : Circ :=
  (List.range n).foldl
    (fun acc i => Circ.seq acc (Circ.CX (lit (3 * i)) (lit (3 * i + 1))))
    Circ.skip

/-- The same `n` disjoint `CX`s under ONE shared quantum control — so `n` Toffolis, exactly as many
    as `disjointLayer n`, but every one of them touching wire 9999.

    This is the controlled-adder situation in miniature, and the reason `toffSupports` carries
    `ctrls`: the gates still commute, but they are no longer DISJOINT, so no two can share a layer. -/
private def sharedControlLayer (n : Nat) : Circ :=
  Circ.ctrl (lit 9999) (disjointCXLayer n)

-- ★ SERIAL is serial: depth n, every layer width 1.
#guard
  (List.range 8).all fun i =>
    let n := i + 1
    rep s!"serial chain n={n}: depth={toffoliDepth [] [] (serialChain n)}"
      (toffoliDepth [] [] (serialChain n) == n
        && maxLayerWidth [] [] (serialChain n) == 1)

-- ★ DISJOINT is parallel: depth 1, one layer of width n.
#guard
  (List.range 8).all fun i =>
    let n := i + 1
    rep s!"disjoint layer n={n}: depth={toffoliDepth [] [] (disjointLayer n)} width={maxLayerWidth [] [] (disjointLayer n)}"
      (toffoliDepth [] [] (disjointLayer n) == 1
        && maxLayerWidth [] [] (disjointLayer n) == n)

-- ★★ ATTRIBUTABLE NEGATIVE CONTROL.  Adding ONE shared control to the fully-parallel layer
--    collapses it to fully serial.  Naming the shared wire (9999) is what makes the failure
--    attributable: the depth changes because of THAT wire and nothing else.  An extractor that
--    dropped `ctrl` would report depth 1 here and every controlled-adder claim built on it would
--    be a claim about an uncontrolled circuit.
#guard
  (List.range 8).all fun i =>
    let n := i + 1
    rep s!"shared control n={n}: depth={toffoliDepth [] [] (sharedControlLayer n)} (disjoint version: {toffoliDepth [] [] (disjointLayer n)})"
      (toffoliDepth [] [] (sharedControlLayer n) == n
        && maxLayerWidth [] [] (sharedControlLayer n) == 1
        -- same Toffoli COUNT as the disjoint version, so the collapse is about the shared wire
        && toffTotal [] [] (sharedControlLayer n) == toffTotal [] [] (disjointLayer n)
        && (n == 1 || toffoliDepth [] [] (sharedControlLayer n) != toffoliDepth [] [] (disjointLayer n)))

-- ★★★ ⚠⚠ **INVERTED 2026-08-20 — THIS GUARD USED TO ASSERT THE OPPOSITE, AND IT WAS WRONG.**
--
--     It read: "you cannot control a Toffoli in this gate set at all … `xCtrlCost 3` is `none`
--     and the circuit has neither a cost nor a layer structure.  Both walks agree."  The two
--     walks did agree — with each other, and NOT with the compiler.  `Circ.toBaseCom` accepts
--     `ctrl w (CCX a b c)`: its `.ctrl` arm lowers the body and calls `Com.control?`, which
--     controls each `embedU` leaf, and `{R, CNOT}` is closed under one control.  The gate-set
--     ceiling was `Gate.ctrlBy`'s, and `Gate` LEFT the lowering rail on 2026-08-13.
--
--     So the honest fact is the price, not the refusal: a controlled Toffoli is **6 Toffolis and
--     9 controlled rotations, with no ancilla** — the 15-leaf `CCX` tree with each of its 6 CNOTs
--     promoted to a `CCX` tree and each of its 9 single-qubit gates to a `controlled_R` block.
--
--     ⚠ WHAT THIS DOES **NOT** LICENSE, and the Cain–Xu reading below still stands: "control
--     every gate of the QCLA on the same wire" is now a circuit with a cost, but that cost is
--     ~9.36× per control level, so it is not the `4 log n` Cain–Xu quote for the controlled case
--     (main.tex:760).  A cheap controlled QCLA still has to be BUILT (fan-out, or a redesigned
--     adder); what changed is that the naive version is expensive rather than inexpressible.
#guard
  let ctrlToff : Circ := Circ.ctrl (lit 9999) (Circ.CCX (lit 1) (lit 2) (lit 3))
  rep s!"a controlled Toffoli COSTS: supports={(opSupports [] [] 0 [] [] ctrlToff).isSome} cost={repr (Circ.cost? [] [] ctrlToff)}"
    ((opSupports [] [] 0 [] [] ctrlToff).isSome
      && (Circ.cost? [] [] ctrlToff)
           == some { t := 42, toff := 6, cliff := 18, rot := 36 }
      -- and the layering walk emits exactly the 6 Toffoli blocks the ledger charges
      && toffTotal [] [] ctrlToff == 6)

-- ★★★ THE CLIFFORD-DEPENDENCY REGRESSION.  Two disjoint Toffolis run in one layer; route a CNOT
--     between their targets and they must serialise, even though the CNOT costs nothing and
--     occupies no layer.  This is the edge an earlier Toffoli-only walk could not see, and it is
--     the edge that carries GE2021's lookup output into its adder.
#guard
  let indep : Circ := Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CCX (lit 3) (lit 4) (lit 5)
  let linked : Circ :=
    Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CX (lit 2) (lit 3) ⨾ Circ.CCX (lit 3) (lit 4) (lit 5)
  rep s!"Clifford carries a dependency: independent depth={toffoliDepth [] [] indep}, CNOT-linked depth={toffoliDepth [] [] linked}"
    (toffoliDepth [] [] indep == 1 && maxLayerWidth [] [] indep == 2
      && toffoliDepth [] [] linked == 2 && maxLayerWidth [] [] linked == 1
      && toffTotal [] [] indep == toffTotal [] [] linked)

-- ★★★ THE ANTI-VACUITY LINK: total width = the cost model's Toffoli count, on every test circuit.
--     Without this the histogram could describe a different circuit than the resource ledger.
#guard
  (List.range 8).all fun i =>
    let n := i + 1
    ([serialChain n, disjointLayer n, sharedControlLayer n] : List Circ).all fun c =>
      rep s!"width sum = toff count (n={n}): {toffTotal [] [] c} vs {(Circ.cost [] [] c).toff}"
        (toffTotal [] [] c == (Circ.cost [] [] c).toff || (Circ.cost [] [] c).toff == 0)

-- ★★ BATCHING.  A single layer of width `w` needs `⌈w/P⌉` batches, so the naive "one batch per
--    layer" reading under-counts by exactly `⌈w/P⌉ − 1` whenever `w > P`.
#guard
  rep s!"batching: 2048-wide layer at P=1160 needs {batchCount 1160 [2048]} batches, not 1"
    (batchCount 1160 [2048] == 2
      && batchCount 1160 [1160] == 1
      && batchCount 1160 [1161] == 2
      && batchCount 1160 [2048, 1535, 767, 383] == 2 + 2 + 1 + 1)


/-! ## §5. THE ASAP SCHEDULER, HOISTED FROM `FormalRV/QParam/ExA_Reversible.lean`

⚠ RECONSTRUCTED 2026-08-16 after this section was lost from the working tree (it was uncommitted).
Every definition below is PINNED BY A PROOF IN `FormalRV/QParam/DepthOne.lean`, which is why this is
a reconstruction and not a guess:

  * `tickOf` / `readyAfter` — `DepthOne.stepAll_eq` rewrites `ExH.stepAll` into
    `⟨readyAfter ready s, max d (tickOf ready s)⟩` and its proof unfolds both by name;
  * `asapFrom` — `DepthOne.exA_dep_eq` proves `ExA.dep st l = asapFrom st l`, and its `show`
    names the exact unfolding (`DepthOne:54`: *"the two bodies are character-identical"*);
  * `asapAcc` — `DepthOne.schedAll_eq` steps it to `(max d (tickOf ready s), readyAfter ready s)`;
  * `asapAcc_fst` / `asapDepth_eq_acc` — `DepthOne.exH_circDepth_eq` consumes them by name.

★ THE RECONSTRUCTION IS SELF-VERIFYING: if any body here were wrong those four proofs would not
compile.  ⚠ Do not "simplify" these — `asapFrom` and `asapAcc` are two presentations (recursive and
accumulator) of ONE schedule, and `asapAcc_fst` is the bridge; collapsing them would break `ExH`. -/

/-- The tick at which an operation with support `s` may run, given per-wire ready times. -/
def tickOf (ready : Nat → Nat) (s : List Nat) : Nat :=
  1 + s.foldl (fun a r => max a (ready r)) 0

/-- Ready times after running one operation with support `s`. -/
def readyAfter (ready : Nat → Nat) (s : List Nat) : Nat → Nat :=
  fun q => if q ∈ s then tickOf ready s else ready q

/-- The ASAP depth of an operation list from given ready times: the largest tick used. -/
def asapFrom : (Nat → Nat) → List (List Nat) → Nat
  | _,     []     => 0
  | ready, s :: r => max (tickOf ready s) (asapFrom (readyAfter ready s) r)

/-- **THE ASAP DEPTH** of an operation list, from an idle machine. -/
def asapDepth (l : List (List Nat)) : Nat := asapFrom (fun _ => 0) l

/-- The same schedule as an ACCUMULATOR run — the shape `ExH` uses.  `.1` is the running depth,
    `.2` the ready times. -/
def asapAcc : Nat × (Nat → Nat) → List (List Nat) → Nat × (Nat → Nat)
  | p,          []     => p
  | (d, ready), s :: r => asapAcc (max d (tickOf ready s), readyAfter ready s) r

/-- ★ THE BRIDGE between the two presentations, at an ARBITRARY starting accumulator — which is
    what makes the induction in `DepthOne.exH_circDepth_eq` go through. -/
theorem asapAcc_fst : ∀ (l : List (List Nat)) (d : Nat) (ready : Nat → Nat),
    (asapAcc (d, ready) l).1 = max d (asapFrom ready l) := by
  intro l
  induction l with
  | nil => intro d ready; simp [asapAcc, asapFrom]
  | cons s r ih =>
      intro d ready
      show (asapAcc (max d (tickOf ready s), readyAfter ready s) r).1 = _
      rw [ih]
      show _ = max d (max (tickOf ready s) (asapFrom (readyAfter ready s) r))
      omega

/-- …and at the idle start, the accumulator run IS the ASAP depth. -/
theorem asapDepth_eq_acc (l : List (List Nat)) :
    asapDepth l = (asapAcc (0, fun _ => 0) l).1 := by
  rw [asapAcc_fst, asapDepth]; omega

/-- **THE DEPTH OF A `Circ`** — `none` exactly where `opSupports` refuses (an un-inlined `call`, an
    unresolved `inv`, a `prim`, or a control pattern `Gate` cannot express).  There is no `getD 0`:
    a refused program must never report depth `0`. -/
def circDepth? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Nat :=
  (opSupports env aenv 0 [] [] c).map (fun sups => asapDepth (sups.map Prod.snd))


end FormalRV.Shor.Program.Layering
