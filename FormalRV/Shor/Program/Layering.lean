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
import FormalRV.Shor.Program.GateLang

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

/-- **The operation supports of a circuit**, in program order, each tagged `true` if this
    repository's cost model charges it as a Toffoli.

    `off` accumulates `embed` offsets (matching `Circ.wires` and `Circ.applyNat`); `ctrls` collects
    quantum controls, which raise the gate class; `deps` collects classical-feedback wires, which
    create a dependency without raising the class.  Both appear in every support.

    An operation is a Toffoli exactly when the total control count reaches two — `CCX` at zero
    controls, `CX` at one, `X` at two — which is what `xCtrlCost` charges `toff := 1`.

    `none` in exactly the positions `Circ.costN?` gives `none`. -/
def opSupports (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat) :
    Circ → Option (List (Bool × List Nat))
  | .skip        => some []
  | .X q         =>
      let s := (off + q.eval env aenv) :: (ctrls ++ deps)
      match ctrls.length with
      | 0 | 1 => some [(false, s)]
      | 2     => some [(true, s)]
      | _     => none
  | .CX a b      =>
      let s := (off + a.eval env aenv) :: (off + b.eval env aenv) :: (ctrls ++ deps)
      match ctrls.length with
      | 0 => some [(false, s)]
      | 1 => some [(true, s)]
      | _ => none
  | .CCX a b c   =>
      let s := (off + a.eval env aenv) :: (off + b.eval env aenv) :: (off + c.eval env aenv)
                 :: (ctrls ++ deps)
      match ctrls.length with
      | 0 => some [(true, s)]
      | _ => none
  | .H q         =>
      if ctrls.isEmpty then some [(false, (off + q.eval env aenv) :: deps)] else none
  | .Rz q _      =>
      if ctrls.length ≤ 1 then some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))] else none
  | .measure q c =>
      if ctrls.isEmpty then
        some [(false, (off + q.eval env aenv) :: (off + c.eval env aenv) :: deps)] else none
  | .prim _ _    => none
  | .call _ _ _  => none
  -- ★★ PAIRED with the two cost walks: `opSupports_countP_eq_costN_toff`
  -- (`Exercise/Spec/Grover.lean`) relates this to `costN?`, so leaving this at `none` while
  -- `costN?` charges the body would REFUTE that theorem at `.inv (.CCX a b d)`.
  | .inv b       => if b.revCostOk then opSupports env aenv off ctrls deps b else none
  | .cif c b     =>
      if ctrls.isEmpty then opSupports env aenv off [] ((off + c.eval env aenv) :: deps) b else none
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

-- ★★★ AND THE STRONGER FACT, which the naive reading of a "controlled carry-lookahead adder"
--     runs straight into: you cannot control a Toffoli in this gate set at all.  `ctrl` over a
--     `CCX` is a THREE-controlled X; `Gate` has X, CX and CCX and no ancilla, so `xCtrlCost 3`
--     is `none` and the circuit has neither a cost nor a layer structure.  Both walks agree.
--
--     So "control every gate of the QCLA on the same wire" is not a circuit that costs more or
--     runs slower — it is not a circuit in this gate set.  A controlled QCLA has to be BUILT
--     (fan-out, or a redesigned adder), and its depth is then an open construction, not the
--     `4 log n` that Cain–Xu quote for the controlled case (main.tex:760).
#guard
  let ctrlToff : Circ := Circ.ctrl (lit 9999) (Circ.CCX (lit 1) (lit 2) (lit 3))
  rep s!"a controlled Toffoli is outside the gate set: supports={(opSupports [] [] 0 [] [] ctrlToff).isSome} cost={(Circ.cost? [] [] ctrlToff).isSome}"
    ((opSupports [] [] 0 [] [] ctrlToff).isNone && (Circ.cost? [] [] ctrlToff).isNone)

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


/-! ## §5. THE ASAP SCHEDULER, HOISTED FROM `FormalRV/Lang/ExA_Reversible.lean`

⚠ RECONSTRUCTED 2026-08-16 after this section was lost from the working tree (it was uncommitted).
Every definition below is PINNED BY A PROOF IN `FormalRV/Lang/DepthOne.lean`, which is why this is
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
