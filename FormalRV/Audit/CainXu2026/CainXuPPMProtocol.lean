/-
  FormalRV.Audit.CainXu2026.CainXuPPMProtocol
  ═══════════════════════════════════════════
  **CAIN–XU'S OWN PARALLEL-PPM PROTOCOL, BUILT — AND THE WIDTH IT ACTUALLY ACHIEVES.**

  ## Why this module exists

  `PPMEndToEnd.lean` records, in its own header, that the repository's PPM surrogate "is not
  Cain–Xu's CCZ plus four-PPM-per-Toffoli subcircuit teleportation protocol".  Every parallel-PPM
  figure the repository has quoted therefore describes the repo's *generic* `Gate → PPM` compiler,
  in which every Clifford `CX`/`X` also becomes a measurement.  That is not the paper's model:
  App. F applies PPMs only to MAGIC INJECTION and treats Cliffords as frame updates it neglects.

  This module builds the paper's protocol as written.

  ## The protocol, transcribed (main.tex:762)

  > "The carry-lookahead circuit proceeds by first generating a group of `P` magic states using the
  > high-rate distillation … The resulting magic states are teleported into the computation using
  > **a single layer of parallel `ZZ` PPMs** between the factory codes and the processor codes.
  > Subsequent `CZ` fix-ups on the processor codes are performed using **two layers of parallel
  > `ZZ` or `ZX` measurements** with the assistance of **up to `3P` ancilla logical qubits**.
  > … the total time cost of gate teleportation and fixups is therefore `3τ_s = 2d`."

  So one layer of `k ≤ P` Toffolis lowers to exactly **three** PPM layers:

      layer 1   3k parallel ZZ  — one per CCZ leg, data ↔ magic          (teleport)
      layer 2   3k parallel ZZ  — data ↔ fixup ancilla                   (CZ fix-up, part 1)
      layer 3   3k parallel ZX  — data ↔ fixup ancilla                   (CZ fix-up, part 2)

  with `3k ≤ 3P` fixup ancillas — the paper's own figure.  `frame`/`correct` statements carry the
  outcome-dependent Pauli corrections and occupy no layer, exactly as "we neglect Cliffords" says.

  ## What is measured here

  §4  The lowering is STRUCTURALLY SOUND: every emitted layer is pairwise site-disjoint, so it
      passes `layeringOK` at width `3k` — the paper's "parallel" is achievable for the layer.
  §5  A capacity-`P` batcher (`batchP`), the missing scheduler: the repository's shipped
      `greedyLayers` is **width-2 only**, so `P = 1160` was not expressible before.
  §6  **THE CEILING.**  On the repository's vanilla-Shor PPM program the busiest logical qubit
      carries 1 464 of the 4 998 statements.  Under site-disjointness no two statements on one
      qubit share a layer, so ≥ 1 464 layers are needed BY ANY SCHEDULER, with unlimited
      reordering — an average width ceiling of 3.4.  Our greedy batcher achieves 2 812 layers at
      width 3 and stops improving at `P = 4`.  **Raising `P` from 8 to 1 160 changes nothing.**

  ⚠ SCOPE.  §6's program is the repository's generic compilation, so its width bound is a statement
  about THAT program, not about the paper's protocol.  The paper-faithful statement is §4 + the
  Toffoli-layer widths measured at the circuit level in `QCLARecompilation` (lookup = 1, QCLA adder
  = 1060): under this protocol those ARE the PPM batch widths, since one Toffoli layer of width `k`
  becomes three PPM layers of width `3k`.

  No semantic theorem is claimed.  These are `#guard`s.  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Descent.Parametric
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.System.PPMBridge
import FormalRV.PPM.Syntax.Layered
import FormalRV.QEC.LogicalLayout.Labeling
import FormalRV.Shor.Program.QCLA
import FormalRV.Shor.Program.Layering
import FormalRV.Shor.Program.GE2021QCLA

namespace FormalRV.Audit.CainXu2026.CainXuPPMProtocol

open FormalRV.PPM.Prog
open FormalRV.QEC.Semantics.Sched
open FormalRV.System.PPMBridge (sitesDisjoint)

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. No new language.

Everything below is written in the repository's OWN syntax:

  * `PPMStmt` / `PPMProg`            — the flat PPM IR                    (`PPM/Syntax/Program`)
  * `LStmt` / `LProg`                — the LAYERED PPM IR                 (`PPM/Syntax/Layered`)
  * `LProg.wf`                       — layer well-formedness, whose clause IS pairwise disjoint
                                        support: the physics, not a side condition we invented
  * `LStmt.layerWidth` / `maxLayer`  — the achieved parallelism
  * `serialize`                      — the layered IR's own serial reading
  * `Labeling.stmtQubits` (which already names FULL support), `sitesDisjoint`, `Sched.pairable`, `layeringOK`

⚠ ONE CONSTRUCTOR WAS ADDED, to `LStmt`, rather than a second language being written beside it:
`parMeasureSel`, a parallel layer of SELECTIVE measurements.  `parMeasure` cannot express a layer of
CONDITIONAL merges, and Cain–Xu's `CZ` fix-ups are exactly that — merges performed only when the
teleportation outcome says so.  Its well-formedness demands disjointness over BOTH branches of every
entry, since either may be the one performed. -/

open FormalRV.QEC.LogicalLayout (stmtQubits)

/-! ## §2. The paper's per-Toffoli-layer lowering. -/

/-- A two-body `ZZ` product on `p ≠ q`, in the canonical increasing order `sortedStrict` demands. -/
def zz (p q : Nat) : PauliProduct :=
  if p < q then [⟨p, .z⟩, ⟨q, .z⟩] else [⟨q, .z⟩, ⟨p, .z⟩]

/-- A two-body `ZX` product: `Z` on the data qubit, `X` on the ancilla. -/
def zx (dat anc : Nat) : PauliProduct :=
  if dat < anc then [⟨dat, .z⟩, ⟨anc, .x⟩] else [⟨anc, .x⟩, ⟨dat, .z⟩]

/-- Single-qubit `Z`, and the idle read used as a conditional merge's else-branch (`measureSel`
    requires BOTH branches non-empty, so "do not merge" is a one-body read of the ancilla). -/
def zAt (q : Nat) : PauliProduct := [⟨q, .z⟩]

/-! ### The correction set, derived rather than assumed

Teleporting `|CCZ⟩` onto data `|x,y,z⟩` and measuring the magic register with outcomes `(s₁,s₂,s₃)`
leaves the phase `(−1)^{(x⊕s₁)(y⊕s₂)(z⊕s₃)}`, where `(−1)^{xyz}` was wanted.  Expanding the
difference over GF(2):

    (x⊕s₁)(y⊕s₂)(z⊕s₃) ⊕ xyz
      = xy·s₃ ⊕ xz·s₂ ⊕ yz·s₁            → CZ_ab on s₃, CZ_ac on s₂, CZ_bc on s₁
      ⊕ x·s₂s₃ ⊕ y·s₁s₃ ⊕ z·s₁s₂          → Z_a on s₂∧s₃, Z_b on s₁∧s₃, Z_c on s₁∧s₂
      ⊕ s₁s₂s₃                            → global phase, unobservable

The second line is **degree 2 in the outcomes**, which is exactly why `PPMStmt.correctQ` exists:
its own docstring says "the CCZ-block's residual Pauli fires on `bᵢ ^^ (mⱼ ∧ mₖ)`, and no
outcome-affine (XOR-only) frame can express it".  §2b `#guard`s the identity on all 64 cases. -/

/-- The CCZ teleportation residual as a Boolean phase, for the exhaustive check in §2b. -/
def residualPhase (x y z s1 s2 s3 : Nat) : Nat :=
  (x*y*s3 + x*z*s2 + y*z*s1 + x*s2*s3 + y*s1*s3 + z*s1*s2 + s1*s2*s3) % 2

/-- What teleportation actually leaves on `|x,y,z⟩` with outcomes `(s₁,s₂,s₃)`. -/
def teleportPhase (x y z s1 s2 s3 : Nat) : Nat := ((x^^^s1) * (y^^^s2) * (z^^^s3)) % 2

/-- **THE PROTOCOL, IN THE REPOSITORY'S LAYERED IR.**  One Toffoli layer — `k` triples, pairwise
    disjoint — as an `LProg`: three `LStmt` layers plus the classical feedback as `seqStmt`s.

    Registers per Toffoli `i`: magic `m₁m₂m₃ = magicBase+3i…`, fix-up ancillas `n₁n₂n₃ = ancBase+3i…`.
    Slots bind sequentially from `slot0`, `3k` per layer — which `LProg.wf` checks.

    The three `CZ` fix-ups of one Toffoli pairwise SHARE a data qubit (`ab`, `ac`, `bc`), so
    "two layers" and "3 ancillas per Toffoli" are not obviously compatible.  They are: the six
    merges edge-colour into two site-disjoint layers,

        layer 2:  (a,n₁)|s₃   (b,n₃)|s₁   (c,n₂)|s₂
        layer 3:  (b,n₁)|s₃   (c,n₃)|s₁   (a,n₂)|s₂

    which is exactly main.tex:762's "two layers … with up to `3P` ancilla logical qubits".  That the
    paper's two figures are jointly realisable is a fact about `K₃`, and `LProg.wf` checks it. -/
def toffoliLayerLProg (magicBase ancBase slot0 : Nat) (tofs : List (Nat × Nat × Nat)) : LProg :=
  let k := tofs.length
  let teleport : List PauliProduct := (tofs.zipIdx).flatMap fun (t, i) =>
    let m := magicBase + 3 * i
    [zz t.1 m, zz t.2.1 (m+1), zz t.2.2 (m+2)]
  let merge1 : List (List CVar × PauliProduct × PauliProduct) := (tofs.zipIdx).flatMap fun (t, i) =>
    let n := ancBase + 3 * i
    let s1 := slot0 + 3*i; let s2 := slot0 + 3*i + 1; let s3 := slot0 + 3*i + 2
    [ ([s3], zz t.1    n,     zAt n)
    , ([s1], zz t.2.1 (n+2),  zAt (n+2))
    , ([s2], zz t.2.2 (n+1),  zAt (n+1)) ]
  let merge2 : List (List CVar × PauliProduct × PauliProduct) := (tofs.zipIdx).flatMap fun (t, i) =>
    let n := ancBase + 3 * i
    let s1 := slot0 + 3*i; let s2 := slot0 + 3*i + 1; let s3 := slot0 + 3*i + 2
    [ ([s3], zx t.2.1  n,     zAt n)
    , ([s1], zx t.2.2 (n+2),  zAt (n+2))
    , ([s2], zx t.1   (n+1),  zAt (n+1)) ]
  let frames : List LStmt := (tofs.zipIdx).flatMap fun (t, i) =>
    let s1 := slot0 + 3*i; let s2 := slot0 + 3*i + 1; let s3 := slot0 + 3*i + 2
    -- surgery byproducts of the six merges (degree 1) …
    [ .seqStmt (.correct [slot0 + 3*k + 3*i]     (zAt t.1)   [])
    , .seqStmt (.correct [slot0 + 3*k + 3*i + 1] (zAt t.2.1) [])
    , .seqStmt (.correct [slot0 + 3*k + 3*i + 2] (zAt t.2.2) [])
    , .seqStmt (.correct [slot0 + 6*k + 3*i]     (zAt t.2.1) [])
    , .seqStmt (.correct [slot0 + 6*k + 3*i + 1] (zAt t.2.2) [])
    , .seqStmt (.correct [slot0 + 6*k + 3*i + 2] (zAt t.1)   [])
    -- … and THE DEGREE-2 CCZ RESIDUAL, which no XOR-only frame can express.
    , .seqStmt (.correctQ [[s2, s3]] (zAt t.1)   [])
    , .seqStmt (.correctQ [[s1, s3]] (zAt t.2.1) [])
    , .seqStmt (.correctQ [[s1, s2]] (zAt t.2.2) []) ]
  -- ⚠ PROVISION THE RESOURCE FIRST.  An earlier version measured `ZZ` against wires it merely
  -- CALLED a magic register, with nothing having put a |CCZ⟩ there — the teleportation's whole
  -- premise asserted by a naming convention.  `useCCZ` is the flat IR's own request for one
  -- distilled CCZ state on the three magic wires; without it the layer below measures a resource
  -- that was never asked for.
  let provision : List LStmt := (tofs.zipIdx).map fun (_, i) =>
    let m := magicBase + 3 * i
    LStmt.seqStmt (.useCCZ m (m+1) (m+2))
  provision ++
  [ .parMeasure    slot0            teleport
  , .parMeasureSel (slot0 + 3*k)    merge1
  , .parMeasureSel (slot0 + 6*k)    merge2 ] ++ frames

/-- Fix-up ancillas the protocol claims for a layer of `k` Toffolis: `3k` (the paper's `3P`). -/
def fixupAncilla (k : Nat) : Nat := 3 * k

/-! ### Real input: the Toffoli layers of an actual circuit.

`Layering.opSupports` walks a `Circ` and returns every operation the cost model charges as a
Toffoli, tagged, with its FULL support.  Batching those into site-disjoint groups gives the Toffoli
layers the protocol consumes — so the input below is a real circuit's, not a hand-made list. -/

/-- The Toffoli triples of an instantiated `Circ`, in program order. -/
def toffTriples (c : FormalRV.Shor.Program.GateLang.Circ) : List (Nat × Nat × Nat) :=
  (FormalRV.Shor.Program.Layering.supportsOf [] [] c).filterMap fun (isToff, sup) =>
    if isToff then
      match sup with
      | [a, b, t] => some (a, b, t)
      | _         => none
    else none

/-- Greedy contiguous grouping of Toffoli triples into pairwise-disjoint layers, capped at `P`.
    Same discipline as `batchP` below, on triples. -/
def toffLayers (P : Nat) (ts : List (Nat × Nat × Nat)) : List (List (Nat × Nat × Nat)) :=
  let dis := fun (x y : Nat × Nat × Nat) =>
    ([x.1, x.2.1, x.2.2].all fun q => !([y.1, y.2.1, y.2.2].contains q))
  let step := fun (acc : List (List (Nat × Nat × Nat)) × List (Nat × Nat × Nat)) t =>
    if acc.2.length < P && acc.2.all (fun u => dis u t)
    then (acc.1, t :: acc.2) else (acc.2.reverse :: acc.1, [t])
  let fin := ts.foldl step ([], [])
  ((if fin.2.isEmpty then fin.1 else fin.2.reverse :: fin.1)).reverse

/-- A Clifford's frame update, on the wires it touches.

    ⚠ WHAT THIS DOES AND DOES NOT CLAIM.  App. F treats Cliffords as Pauli-frame updates and
    neglects their time (main.tex:760).  This records each Clifford's PRESENCE and POSITION in the
    program — which is what fixes the layer structure, and hence the parallelism — as a `frame`
    statement on its support.  It does NOT claim the frame's Pauli conjugation content; that is the
    Clifford bookkeeping the paper neglects and this module does not reconstruct. -/
def frameOn (qs : List Nat) : PauliProduct :=
  (qs.eraseDups.mergeSort (· ≤ ·)).map fun q => (⟨q, .z⟩ : PFactor)

/-- **THE WHOLE-PROGRAM LOWERING.**  Walks a circuit's operations IN ORDER: Cliffords become
    `frame` statements (no timed layer), and maximal runs of site-disjoint Toffolis become one
    Toffoli layer, each lowered through the paper's three-layer protocol.  A global slot counter
    and non-overlapping magic / fix-up registers are threaded throughout.

    The result is the WHOLE circuit as an `LProg`, not only its magic injections. -/
def circuitToCainXuLProg (P magicBase ancBase : Nat) (c : FormalRV.Shor.Program.GateLang.Circ) :
    LProg :=
  let dis := fun (x y : Nat × Nat × Nat) =>
    ([x.1, x.2.1, x.2.2].all fun q => !([y.1, y.2.1, y.2.2].contains q))
  -- fold state: (emitted, pending Toffoli layer (reversed), next slot, next register offset)
  let flush := fun (acc : LProg × List (Nat × Nat × Nat) × Nat × Nat) =>
    if acc.2.1.isEmpty then acc
    else
      let l := acc.2.1.reverse
      (acc.1 ++ toffoliLayerLProg (magicBase + acc.2.2.2) (ancBase + acc.2.2.2) acc.2.2.1 l,
       [], acc.2.2.1 + 9 * l.length, acc.2.2.2 + 3 * l.length)
  let step := fun (acc : LProg × List (Nat × Nat × Nat) × Nat × Nat)
                  (op : Bool × List Nat) =>
    if op.1 then
      match op.2 with
      | a :: b :: t :: _ =>
          let tri := (a, b, t)
          if acc.2.1.length < P && acc.2.1.all (fun u => dis u tri)
          then (acc.1, tri :: acc.2.1, acc.2.2)
          else let f := flush acc; (f.1, [tri], f.2.2)
      | _ => acc
    else
      -- a Clifford: flush nothing, just record the frame update in program order
      let pr := frameOn op.2
      if pr.isEmpty then acc else (acc.1 ++ [LStmt.seqStmt (.frame pr)], acc.2)
  let fin := (FormalRV.Shor.Program.Layering.supportsOf [] [] c).foldl step ([], [], 0, 0)
  (flush fin).1

/-! ## §3. The objects measured. -/

/-- The QCLA in-place adder at width `n` — a REAL circuit, the one App. F's protocol is about. -/
def qclaCirc (n : Nat) : FormalRV.Shor.Program.GateLang.Circ := FormalRV.Shor.Program.QCLA.inPlaceAt n

/-- Its Cain–Xu lowering at parallelism `P`. -/
def qclaLProg (P n : Nat) : LProg := circuitToCainXuLProg P 1000000 2000000 (qclaCirc n)

/-- **THE FULL SHOR PROGRAM.**  `GE2021QCLA.instQCLA` is the frozen GE2021 windowed Shor circuit
    with the QCLA substituted — instantiated at the repository's `fullEnvG`.  Lowering THAT, rather
    than the adder alone, is what makes this a Shor program at the PPM layer. -/
def shorLProg (P : Nat) : LProg :=
  circuitToCainXuLProg P 1000000 2000000 FormalRV.Shor.Program.GE2021QCLA.instQCLA

/-- And the frozen RIPPLE program, for the same treatment — so the two are comparable at the PPM
    layer as well as at the circuit layer. -/
def shorRippleLProg (P : Nat) : LProg :=
  circuitToCainXuLProg P 1000000 2000000 FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst

/-! ## §4. SOUNDNESS of the lowering — in the repository's own well-formedness. -/

-- ★★★★ THE WHOLE LOWERED PROGRAM IS `LProg.wf`.  That single check carries the physics: `LStmt.wfAt`
--      demands each layer bind the next `k` slots, have canonical products, and — the clause that
--      matters — **pairwise disjoint support**, over BOTH branches for the conditional merges.
--      So "these measurements really can be done in one surgery layer" is checked, not asserted,
--      and it is checked on the layers of a REAL circuit rather than a hand-made list.
#guard
  ([2, 3, 4, 6, 8] : List Nat).all fun n =>
    rep s!"LProg.wf, QCLA n={n}: stmts={(qclaLProg 1160 n).length} maxLayer={LProg.maxLayer (qclaLProg 1160 n)}"
      (LProg.wf (qclaLProg 1160 n))

-- ★★★ AND ITS SERIALISATION IS A WELL-FORMED FLAT PROGRAM, so the layered and flat readings agree
--     on the classical trace's shape (`serialize` is the layered IR's own serial reading).
#guard
  ([2, 3, 4, 6] : List Nat).all fun n =>
    rep s!"serialize wf, QCLA n={n}: {(serialize (qclaLProg 1160 n)).length} flat statements"
      (PPMProg.wf (serialize (qclaLProg 1160 n)))

-- ★★★ THE SHAPE IS THE PAPER'S: per Toffoli layer, exactly three timed `LStmt` layers of width
--     `3k`, plus `9k` frame statements that consume no surgery time, and `3k` fix-up ancillas.
#guard
  ([1, 2, 5, 16, 64] : List Nat).all fun k =>
    let lp := toffoliLayerLProg 100000 200000 0 ((List.range k).map fun i => (3*i, 3*i+1, 3*i+2))
    let timed := lp.filter fun st => match st with | .seqStmt _ => false | _ => true
    let frames := lp.filter fun st => match st with
      | .seqStmt (.correct ..) => true | .seqStmt (.correctQ ..) => true | _ => false
    let magic := lp.filter fun st => match st with | .seqStmt (.useCCZ ..) => true | _ => false
    rep s!"shape k={k}: timed={timed.length} widths={timed.map LStmt.layerWidth} frames={frames.length} magic={magic.length}"
      (timed.length == 3 && timed.all (fun st => LStmt.layerWidth st == 3 * k)
        && frames.length == 9 * k
        -- ★ ONE `useCCZ` REQUEST PER TOFFOLI: the resource is asked for, not assumed
        && magic.length == k
        && fixupAncilla k == 3 * k && LProg.wf lp)

-- ★★★ THE CLASSICAL FEEDBACK IS PRESENT AND OF THE RIGHT DEGREE: six degree-1 surgery byproducts
--     and THREE DEGREE-2 `correctQ` per Toffoli.  An earlier version emitted only `measure` — no
--     corrections at all — and every structural guard still passed.
#guard
  ([1, 5, 64] : List Nat).all fun k =>
    let lp := toffoliLayerLProg 100000 200000 0 ((List.range k).map fun i => (3*i, 3*i+1, 3*i+2))
    let deg2 := lp.filter fun st => match st with
      | .seqStmt (.correctQ mons _ _) => mons.any (·.length == 2) | _ => false
    let deg1 := lp.filter fun st => match st with | .seqStmt (.correct ..) => true | _ => false
    rep s!"feedback k={k}: deg1={deg1.length} deg2={deg2.length}"
      (deg1.length == 6 * k && deg2.length == 3 * k)

/-- Timed layers of an `LProg` — the `parMeasure`/`parMeasureSel` statements.  `seqStmt` frames are
    Pauli-frame updates and consume no surgery time (main.tex:760's "we neglect Cliffords"). -/
def timedLayers (l : LProg) : Nat :=
  (l.filter fun st => match st with
    | .parMeasure _ _ => true | .parMeasureSel _ _ => true | _ => false).length

/-- Clifford frame statements in an `LProg`. -/
def frameStmts (l : LProg) : Nat :=
  (l.filter fun st => match st with | .seqStmt (.frame _) => true | _ => false).length

-- ★★★★★ **PAPER CONSISTENCY: TIMED PPM LAYERS = 3 × THE CIRCUIT'S TOFFOLI DEPTH.**
--
--       main.tex:762 costs one Toffoli layer at `3τ_s` — teleport, then two `CZ` fix-up layers.
--       The lowered program reproduces that identity EXACTLY on a real circuit: the number of
--       `parMeasure`/`parMeasureSel` statements is three times `Layering.toffoliDepth` of the
--       circuit it came from, at every width measured.
--
--       Two things follow.  The contiguous Toffoli batching used here achieves the SAME layer
--       count as the reordering ASAP scheduler (`toffoliDepth`), so it is not leaving parallelism
--       on the table.  And the PPM time model and the circuit depth model are the same number —
--       the parallelism claim can be made at either layer without a translation step.
#guard
  ([4, 6, 8] : List Nat).all fun n =>
    let lp := qclaLProg 1160 n
    let d := FormalRV.Shor.Program.Layering.toffoliDepth [] []
               (FormalRV.Shor.Program.QCLA.inPlaceAt n)
    rep s!"paper consistency n={n}: timed={timedLayers lp} vs 3·toffoliDepth={3*d}; maxLayer={LProg.maxLayer lp}"
      (timedLayers lp == 3 * d)

-- ★★★★ **AND THE PPM BATCH WIDTH IS 3× THE TOFFOLI LAYER WIDTH.**  A Toffoli layer of width `k`
--      becomes three PPM layers of width `3k`, so the circuit-level widths measured in
--      `QCLARecompilation` ARE the PPM batch widths, tripled.  At `n = 8` the QCLA adder's widest
--      Toffoli layer is 8, and the widest PPM layer is 24.
#guard
  ([4, 6, 8] : List Nat).all fun n =>
    let lp := qclaLProg 1160 n
    let w := FormalRV.Shor.Program.Layering.maxLayerWidth [] []
               (FormalRV.Shor.Program.QCLA.inPlaceAt n)
    rep s!"width n={n}: PPM maxLayer={LProg.maxLayer lp} vs 3·circuit maxWidth={3*w}"
      (LProg.maxLayer lp == 3 * w)

-- ★★★ THE PROGRAM IS FULL — Cliffords are present as frame statements, so the `LProg` covers the
--     whole circuit and not only its magic injections.
#guard
  ([4, 6, 8] : List Nat).all fun n =>
    let lp := qclaLProg 1160 n
    rep s!"full program n={n}: {lp.length} stmts = {timedLayers lp} timed + {frameStmts lp} frames + feedback"
      (frameStmts lp != 0 && timedLayers lp != 0 && LProg.wf lp)

-- ★★ THE INPUT IS A REAL CIRCUIT'S.  The QCLA adder's Toffoli count, recovered through the
--    lowering, equals the AST cost walk — so the protocol is applied to every Toffoli the circuit
--    has, and to nothing else.
#guard
  ([2, 3, 4, 6, 8] : List Nat).all fun n =>
    let got := (toffTriples (qclaCirc n)).length
    let want := (FormalRV.Shor.Program.GateLang.Circ.cost [] [] (qclaCirc n)).toff
    rep s!"real input n={n}: {got} Toffoli triples vs AST toff count {want}"
      (got == want && got != 0)

/-- `useCCZ` requests in an `LProg` — one distilled CCZ state each. -/
def magicRequests (l : LProg) : Nat :=
  (l.filter fun st => match st with | .seqStmt (.useCCZ ..) => true | _ => false).length

/-! ### ⚠ THE PAPER'S FIX-UP DEFERRAL RULE — which an earlier version of this module ignored.

main.tex:762, in full:

> "To reduce time costs, **for layers involving fewer than five Toffoli gates, we delay the fixups
> until the next layer involving more than five Toffoli gates**, at which point they are performed
> at negligible increase to the surgery system size."

So `3τ_s` is the cost of a layer with **≥ 5** Toffolis.  A narrower layer costs the teleport alone —
one timed layer — and its two fix-up layers are batched into the next wide one.

This separates two things that must not be conflated:

  * the PROGRAM must contain every fix-up measurement — they are real operations, and
    `toffoliLayerLProg` emits all of them.  That is unchanged and correct.
  * the TIME MODEL decides WHEN they are scheduled, and the paper defers them.

`timedLayers` counts the program's layers and therefore charges `3` per Toffoli layer
unconditionally.  `paperTimedLayers` applies the paper's rule.  Reporting the first as the paper's
time cost — which an earlier version of this module did — OVERSTATES it, and on this program it
overstates it by nearly `3×`. -/

/-- Toffoli-layer widths of a circuit at parallelism `P`. -/
def toffLayerWidths (P : Nat) (c : FormalRV.Shor.Program.GateLang.Circ) : List Nat :=
  (toffLayers P (toffTriples c)).map (·.length)

/-- **THE PAPER'S TIME MODEL.**  A Toffoli layer of width ≥ 5 costs three timed layers; a narrower
    one costs the teleport alone, its fix-ups deferred into the next wide layer. -/
def paperTimedLayers (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc + (if w ≥ 5 then 3 else 1)) 0

-- ★★★★★ ⚠ **THE CORRECTION.**  On the full Shor program 624 of 648 Toffoli layers are narrower
--       than five, so the paper's rule defers almost every fix-up.  Charging `3` per layer gives
--       1 944 timed layers; the paper's own rule gives **696** — a factor of **2.79** in the
--       paper's favour.  This module previously reported the 1 944 figure as the paper's time
--       cost.  It is not.
#guard
  let ws := toffLayerWidths 1160 FormalRV.Shor.Program.GE2021QCLA.instQCLA
  rep s!"deferral rule: {ws.length} Toffoli layers, {(ws.filter (· < 5)).length} narrower than 5; naive 3x = {3 * ws.length}, paper's rule = {paperTimedLayers ws}"
    (ws.length == 648
      && (ws.filter (· < 5)).length == 624 && (ws.filter (· ≥ 5)).length == 24
      && ws.foldl max 0 == 6
      -- the paper's own rule is 2.79x cheaper than charging 3 per layer
      && paperTimedLayers ws == 696
      && 3 * ws.length == 1944
      && 1944 * 100 / 696 == 279)

-- ★★★★★ **THE FULL SHOR PROGRAM, LOWERED.**  Not the adder: `GE2021QCLA.instQCLA` is the frozen
--       GE2021 windowed Shor circuit with the QCLA substituted, instantiated at `fullEnvG`.
--
--       13 672 `LProg` statements · 1 944 timed layers · **888 `useCCZ` requests**, and 888 is
--       EXACTLY the whole-program Toffoli count the AST cost walk reports for the same circuit
--       (`GE2021QCLA` §4).  So every Toffoli of the full program requests exactly one distilled
--       CCZ state — the resource is provisioned, not assumed.
#guard
  let lp := shorLProg 1160
  let toff := (FormalRV.Shor.Program.GateLang.Circ.cost
                 FormalRV.Shor.Program.GE2021Paper.fullEnvG
                 FormalRV.Shor.Program.GidneyPrograms.arrs
                 FormalRV.Shor.Program.GE2021QCLA.instQCLA).toff
  rep s!"FULL SHOR: {lp.length} stmts, {timedLayers lp} timed layers, {magicRequests lp} useCCZ vs {toff} Toffolis"
    (LProg.wf lp
      && lp.length == 13672 && timedLayers lp == 1944
      -- one magic request per Toffoli, over the WHOLE program
      && magicRequests lp == toff && toff == 888)

-- ★★★★ **AND THE PARALLELISM IT ACHIEVES.**  648 Toffoli layers for 888 Toffolis: an average
--      Toffoli-layer width of **1.37**, and a MAXIMUM of **6**, against `P = 1160`.
--
--      ⚠ `timedLayers` charges 3 per Toffoli layer; the paper's deferral rule charges 3 only for
--      layers of width ≥ 5, of which there are 24 of 648.  The parallelism statement below is
--      about the TOFFOLI-layer widths and is unaffected by that; the TIME statement is not, and is
--      corrected above.  A maximum width of 6 against `P = 1160` is the finding either way.
--
--      This is the paper's own protocol on the paper's own circuit, and it is the same finding as
--      at the circuit layer (`QCLARecompilation` T3/T5): the parallelism `P` budgets is not the
--      parallelism the program has.  Raising `P` cannot help a program whose layers average 1.37.
#guard
  let lp := shorLProg 1160
  rep s!"FULL SHOR parallelism: {timedLayers lp / 3} Toffoli layers for {magicRequests lp} Toffolis → avg width {magicRequests lp * 100 / (timedLayers lp / 3)}/100 vs P=1160"
    (timedLayers lp / 3 == 648
      && magicRequests lp * 100 / (timedLayers lp / 3) == 137)

/-! ## §5. The capacity-`P` batcher — the scheduler the repository did not have.

`Sched.greedyLayers` is width-2 (adjacent pairs).  `batchP` is the same discipline at capacity `P`:
a CONTIGUOUS greedy chunker, which is what `layeringOK`'s `ls.flatten = p` clause admits.  `P = 2`
recovers the shipped scheduler's behaviour. -/

def batchP (r : PPMStmt → PPMStmt → Bool) (P : Nat) (p : List PPMStmt) : List (List PPMStmt) :=
  let step := fun (acc : List (List PPMStmt) × List PPMStmt) (s : PPMStmt) =>
    if acc.2.length < P && acc.2.all (fun t => pairable r t s)
    then (acc.1, s :: acc.2) else (acc.2.reverse :: acc.1, [s])
  let fin := p.foldl step ([], [])
  ((if fin.2.isEmpty then fin.1 else fin.2.reverse :: fin.1)).reverse

/-! ## §6. THE CEILING, on the repository's vanilla-Shor PPM program.

⚠ This program is the repository's GENERIC `Gate → PPM` compilation (every Clifford is also a
measurement), not the protocol of §2.  It is measured because it is the only full Shor PPM program
that exists, and because the bound below is a property of the program that no scheduler can beat. -/

def vanillaShorPPM : PPMProg := FormalRV.Descent.groundPPM 2 3 2 2

/-- Statements touching the busiest logical qubit.  Under site-disjointness no two of them may
    share a layer, so this is a LOWER BOUND on the layer count for ANY schedule — including ones
    that reorder freely, which `layeringOK` does not even admit. -/
def busiestQubitLoad (p : PPMProg) : Nat :=
  let qs := (p.flatMap stmtQubits).eraseDups
  (qs.map fun q => (p.filter fun s => (stmtQubits s).contains q).length).foldl max 0

def layersAt (P : Nat) : Nat := (batchP sitesDisjoint P vanillaShorPPM).length
def widthAt  (P : Nat) : Nat := ((batchP sitesDisjoint P vanillaShorPPM).map (·.length)).foldl max 0

-- ★★★★ **RAISING `P` BUYS NOTHING BEYOND 4.**
--
--      Achieved layer count and width are identical at `P = 4` and at `P = 1160`.  The batcher is
--      not the constraint: §6's ceiling shows no scheduler can do better than average width 3.4.
#guard
  rep s!"batchP: P=2 → {layersAt 2} layers/w{widthAt 2}; P=4 → {layersAt 4}/w{widthAt 4}; P=1160 → {layersAt 1160}/w{widthAt 1160}"
    (vanillaShorPPM.length == 4998
      && layersAt 2 == 3276 && widthAt 2 == 2
      && layersAt 4 == 2812 && widthAt 4 == 3
      -- …and it is EXACTLY the same at P = 1160
      && layersAt 1160 == layersAt 4 && widthAt 1160 == widthAt 4
      && layersAt 8 == layersAt 1160 && layersAt 256 == layersAt 1160)

-- ★★★★ **THE CEILING IS A PROPERTY OF THE PROGRAM, NOT OF OUR SCHEDULER.**
--
--      The busiest logical qubit carries 1 464 of the 4 998 statements, so ANY site-disjoint
--      schedule needs ≥ 1 464 layers — average width ≤ 3.41 — even with unlimited reordering,
--      which `layeringOK` does not permit anyway.  Against `P = 1160` that is a utilisation of
--      3 in 1 160.
#guard
  let lb := busiestQubitLoad vanillaShorPPM
  rep s!"ceiling: {vanillaShorPPM.length} statements, ≥{lb} layers for ANY schedule → avg width ≤ {vanillaShorPPM.length * 100 / lb}/100; ours {layersAt 1160} layers"
    (lb == 1464
      -- the ceiling on average width is 3.41, not 1160
      && vanillaShorPPM.length * 100 / lb == 341
      -- our greedy batcher is within 2× of a bound no scheduler can cross
      && layersAt 1160 < 2 * lb)

-- ★ The batcher's output really is a legal layering, at every `P` measured.
#guard
  ([2, 4, 8, 1160] : List Nat).all fun P =>
    rep s!"batchP layeringOK at P={P}"
      (layeringOK sitesDisjoint P vanillaShorPPM (batchP sitesDisjoint P vanillaShorPPM))

end FormalRV.Audit.CainXu2026.CainXuPPMProtocol
