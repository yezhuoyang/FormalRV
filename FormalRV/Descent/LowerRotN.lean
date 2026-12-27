import FormalRV.Descent.RotN
import FormalRV.PauliRotation.Compiler.ToPPM.Induction

/-!
# Exact PPM lowering of rotations at every angle depth

This module lowers a depth-parametric rotation `RotN` of any angle depth exactly into the existing
`PPMProg` type, by an adaptive cascade of teleport blocks. Each block consumes a magic state, and its
failure branch is repaired by a block one depth shallower, ending at the existing `π/8` T-block. It
defines the cascade (`headBlock`, `condBlock`, `cascTail`) and the lowering `lowerRotN`, which agrees
with the existing lowering at depth at most 3 (`lowerRotN_ofRot`). `lowerRotN_denote_deep` proves the
lowered program denotes the rotation, assuming the deeper magic states named by `deepMagicDepths`. A
Float statevector simulator checks the construction before the proofs. Angles are
`RAngleN.val = π / 2 ^ exp` (`AngleDepth`); `exp ≤ 3` is the old four-constructor alphabet.

## Construction

Teleporting `e^{∓iθP}` consumes a magic state `(1, e^{2iθ})` on a fresh wire `q`, measures `P·Z[q]`
(outcome `a`) and destroys the ancilla in `X[q]` (outcome `b`); the emitted `correct [b] P` cancels the
Pauli residue. On `a = 0` the data holds `e^{∓iθP} ψ`; on `a = 1` it holds the conjugate
`e^{±iθP} ψ`, an error of angle `2θ` that a block one depth shallower repairs. The cascade ends at
`θ = ±π/8`, where the `π/4` repair is absorbed into the destruction axis (`X` or `Y`) by `measureSel`:
that is the existing T-block, reused as the base case. A depth-`e` rotation uses `e - 2` blocks and one
magic state of each depth `e, e-1, …, 3`, that is one T state and `e - 3` deeper ones.

Block `j` must run iff blocks `1 … j-1` all failed. One shared `|0⟩` flag wire reduces that AND to a
single bit: a skipped block measures `Z[flag]` instead of its own axes, so both its outcome slots are 0
(`condBlock_denote_skip`), "block `j` runs" is the single condition `a_{j-1} = 1`, and `measureSel`
needs only a singleton selector. The flag is never disturbed, so one wire serves the whole rotation;
`stateOver`'s empty-amplitude arm builds it.

## Scope

Only the terminal `π/8` block emits `useT`: the deeper blocks consume `|m_{π/2^e}⟩`, which is not a T
state, so `countMagicT ∘ lowerRotN` stays a true T-count (`lowerRotN_magicT`: one T per rotation of
depth at least 3). The deeper states are listed by the separate walk `deepMagicDepths`, a ledger and
not a cost model; producing them is a distillation obligation that this module names but does not
discharge or price. Correctness is per outcome branch on the `progDenote` branch semantics, not a
Born-rule statement about outcome probabilities. Axes must be `Z`/`X` only (`hk`), inherited from the
T-block. The `#guard`s of §1 and §4 run a Float simulator and are validation, not proof; the proofs
are §6 to §9.
-/

namespace FormalRV.Descent.LowerRotN

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.BQCode
open FormalRV.Resource
open FormalRV.Descent.AngleDepth
open Matrix

/-! ## §1. Numeric validation first — a Float statevector simulator.

Per the repo's standing rule (a phase/adaptive gadget is invisible to value guards, and a guard
that restates its own input certifies nothing), the cascade is validated before any proof by an
independent executable simulator: `applyPF`/`projPF` implement the Pauli action and the branch
projector directly from the matrix definitions, `runPF` re-implements `progDenote`'s statement
walk, and the oracle is the physics target — for `P = Z[0]` the exact `e^{-iθP}` is
`diag(e^{-iθ}, e^{+iθ})`, so the data-`|1⟩` run must equal `e^{2iθ}` times the data-`|0⟩` run,
componentwise, on every live branch.  Three negative controls accompany every band. -/

private structure Cx where
  re : Float
  im : Float
deriving Inhabited

private def Cx.add (a b : Cx) : Cx := ⟨a.re + b.re, a.im + b.im⟩
private def Cx.sub (a b : Cx) : Cx := ⟨a.re - b.re, a.im - b.im⟩
private def Cx.neg (a : Cx) : Cx := ⟨-a.re, -a.im⟩
private def Cx.mul (a b : Cx) : Cx := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
private def Cx.scale (t : Float) (a : Cx) : Cx := ⟨t * a.re, t * a.im⟩
private def Cx.nrm (a : Cx) : Float := (a.re * a.re + a.im * a.im).sqrt
private def fmax (a b : Float) : Float := if a < b then b else a
private def cexpF (t : Float) : Cx := ⟨Float.cos t, Float.sin t⟩
private def oneF : Cx := ⟨1, 0⟩
private def zeroF : Cx := ⟨0, 0⟩
private def piF : Float := 3.14159265358979323846

/-- The bit-flip mask of a sparse Pauli product. -/
private def pmaskF (P : PauliProduct) : Nat :=
  P.foldl (fun acc f => match f.kind with | .z => acc | _ => acc ||| (1 <<< f.qubit)) 0

/-- The (output-indexed) coefficient of a sparse Pauli product: `Z ↦ (−1)^bit`,
`Y ↦ (+i if bit else −i)` — the convention of `yMat_mulVec` (`FormalRV/PauliRotation/Compiler/ToPPM/BlockIdentities.lean`). -/
private def pcoeffF (P : PauliProduct) (j : Nat) : Cx :=
  P.foldl (fun acc f =>
    match f.kind with
    | .z => if j.testBit f.qubit then Cx.mul acc ⟨-1, 0⟩ else acc
    | .x => acc
    | .y => if j.testBit f.qubit then Cx.mul acc ⟨0, 1⟩ else Cx.mul acc ⟨0, -1⟩) oneF

private def applyPF (w : Nat) (P : PauliProduct) (v : Array Cx) : Array Cx :=
  let mk := pmaskF P
  (Array.range (2 ^ w)).map (fun j => Cx.mul (pcoeffF P j) (v[j ^^^ mk]!))

private def projPF (w : Nat) (P : PauliProduct) (b : Bool) (v : Array Cx) : Array Cx :=
  let mv := applyPF w P v
  (Array.range (2 ^ w)).map (fun j =>
    Cx.scale 0.5 (Cx.add v[j]! (if b then Cx.neg mv[j]! else mv[j]!)))

private def xorParF (outs : List Bool) (sel : List Nat) : Bool :=
  sel.foldl (fun acc c => acc ^^ (outs.getD c false)) false

private def stepPF (w : Nat) (outs : List Bool) (o : Bool) (st : PPMStmt)
    (v : Array Cx) : Array Cx :=
  match st with
  | .measure _ P => projPF w P o v
  | .measureSel sel _ Pt Pe => projPF w (if xorParF outs sel then Pt else Pe) o v
  | .measureSel2 s1 s2 _ P00 P01 P10 P11 =>
      projPF w (if xorParF outs s1 then (if xorParF outs s2 then P11 else P10)
                else (if xorParF outs s2 then P01 else P00)) o v
  | .frame P => applyPF w P v
  | .correct par thn els => if xorParF outs par then applyPF w thn v else applyPF w els v
  | .correctQ _ thn _ => applyPF w thn v
  -- a record touches no amplitude: it names an outcome the `p` register already holds.
  | .record _ _ => v
  | .useT _ => v
  | .useCCZ _ _ _ => v

private def runPF (w : Nat) (om : List Bool) : List Bool → PPMProg → Array Cx → Array Cx
  | _, [], v => v
  | outs, st :: p, v =>
      runPF w om (outs ++ List.replicate st.binds (om.getD outs.length false)) p
        (stepPF w outs (om.getD outs.length false) st v)

/-! ## §2. The cascade programs. -/

/-- The first (unconditional) block of a cascade: joint measurement, `X`-destruction of the
magic wire `q`, Pauli repair.  No `useT`: at depth `≥ 4` the consumed state is not a T state. -/
def headBlock (P : PauliProduct) (q c : Nat) : PPMProg :=
  [.measure c (P ++ [⟨q, .z⟩]),
   .measure (c + 1) [⟨q, .x⟩],
   .correct [c + 1] P []]

/-- A non-terminal block, conditional on the single selector slot `s`.  When `s = 0` the block
is skipped: it measures `Z[g]` on the `|0⟩` flag instead, which is deterministic, so both of
its outcome slots are forced to `0` and its `correct` is inert. -/
def condBlock (P : PauliProduct) (g q s c : Nat) : PPMProg :=
  [.measureSel [s] c (P ++ [⟨q, .z⟩]) [⟨g, .z⟩],
   .measureSel [s] (c + 1) [⟨q, .x⟩] [⟨g, .z⟩],
   .correct [c + 1] P []]

/-- The terminal `π/8` block, conditional on `s`.  When it runs it is literally the existing
T-block (`lowerRot` in `FormalRV/PauliRotation/Compiler/ToPPM/Lowering.lean`): `measureSel2` with selector-1 `= s` true reduces to
"`Y` if the joint outcome was `1`, else `X`". -/
def condTail (neg : Bool) (P : PauliProduct) (g q s c : Nat) : PPMProg :=
  [.useT q,
   .measureSel [s] c (P ++ [⟨q, .z⟩]) [⟨g, .z⟩],
   .measureSel2 [s] [c] (c + 1) [⟨g, .z⟩] [⟨g, .z⟩] [⟨q, .x⟩] [⟨q, .y⟩],
   .correct (if neg then [c, c + 1] else [c + 1]) P []]

/-- The last `k` blocks of a cascade, each conditional on the preceding block's first outcome. -/
def cascTail (neg : Bool) (P : PauliProduct) (g : Nat) :
    Nat → Nat → Nat → Nat → PPMProg
  | 0,       _, _, _ => []
  | 1,       q, s, c => condTail neg P g q s c
  | (k + 2), q, s, c => condBlock P g q s c ++ cascTail neg P g (k + 1) (q + 1) c (c + 2)

/-! ## §3. `lowerRotN` — the depth-parametric lowering. -/

/-- Ancilla wires one extended rotation consumes: `0` for `π`/`π/2`, `1` for the `π/4` and
`π/8` blocks, and `1` flag `+ (e − 2)` magic wires at depth `e ≥ 4`. -/
def rotAncN (r : RotN) : Nat :=
  match r.angle.exp with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | (k + 4) => k + 3

/-- Outcome slots one extended rotation binds: `2` per teleport block. -/
def rotSlotsN (r : RotN) : Nat :=
  match r.angle.exp with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | (k + 4) => 2 * (k + 2)

/-- **The depth-parametric lowering.**  Depth `≤ 3` reproduces `lowerRot` verbatim
(`lowerRotN_ofRot`); depth `e ≥ 4` emits the `e − 2`-block adaptive cascade with the flag at
wire `a` and the magic wires at `a+1 … a+e−2`. -/
def lowerRotN (a c : Nat) (r : RotN) : PPMProg :=
  match r.angle.exp with
  | 0 => []
  | 1 => [.frame r.axis]
  | 2 =>
      [.measure c (r.axis ++ [⟨a, .z⟩]),
       .measure (c + 1) [⟨a, .x⟩],
       .correct [c, c + 1] r.axis []]
      ++ (if r.neg then [PPMStmt.frame r.axis] else [])
  | 3 =>
      [.useT a,
       .measure c (r.axis ++ [⟨a, .z⟩]),
       .measureSel [c] (c + 1) [⟨a, .y⟩] [⟨a, .x⟩],
       .correct (if r.neg then [c, c + 1] else [c + 1]) r.axis []]
  | (k + 4) =>
      headBlock r.axis (a + 1) c ++ cascTail r.neg r.axis a (k + 1) (a + 2) c (c + 2)

/-- **Lower a rotation sequence**, threading the ancilla and slot counters.

This was defined twice, byte for byte, in two namespaces — and the duplication was not
cosmetic, it was the reason a proof did not apply to the compiler:

    FormalRV.QParamPPM.lowerFlatN            (`Descent/CoherentPPM.lean:1111`) — what the emitter uses
    FormalRV.Descent.ExactShorPPM.lowerFlatN (`Descent/ExactShorPPM.lean:158`) — what the theorem is about

`ExactShorPPM.lowerFlatN_denote` proves that the lowering of an arbitrary `List RotN` denotes that
sequence's own unitary, on every measurement branch, at every depth.  Because it named the second
constant, it said nothing whatever about the program `Circ.toQParamPPMAST` actually produces.  Two
definitionally-equal constants are still two constants.

One definition, here, beside `lowerRotN`/`rotAncN`/`rotSlotsN` — the module that already owns
every ingredient and that builds.  Both former sites import this file already. -/
def lowerFlatN (a c : Nat) : List RotN → PPMProg
  | []      => []
  | r :: rs => lowerRotN a c r ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs

/-- **The distillation ledger.**  The depths of the magic states a depth-`e` rotation consumes
besides its one T state, deepest first: `e, e−1, …, 4`.  A named obligation — this module
does not produce, price, or bound the cost of these states. -/
def deepMagicDepths (e : Nat) : List Nat := ((List.range' 4 (e - 3)).reverse)

/-! ## §4. `#guard` validation — structure, then physics, each with negative controls. -/

/-- A `Z[0]` rotation at depth `e`, with data wire `0`, flag wire `1`, magic wires `2 …`. -/
private def demoProg (e : Nat) : PPMProg := lowerRotN 1 0 ⟨false, ⟨e⟩, [⟨0, PKind.z⟩]⟩

-- Structure: exactly the recon's validated `cascade4`.
#guard demoProg 4 ==
  [PPMStmt.measure 0 [⟨0, .z⟩, ⟨2, .z⟩], PPMStmt.measure 1 [⟨2, .x⟩],
   PPMStmt.correct [1] [⟨0, .z⟩] [],
   PPMStmt.useT 3, PPMStmt.measureSel [0] 2 [⟨0, .z⟩, ⟨3, .z⟩] [⟨1, .z⟩],
   PPMStmt.measureSel2 [0] [2] 3 [⟨1, .z⟩] [⟨1, .z⟩] [⟨3, .x⟩] [⟨3, .y⟩],
   PPMStmt.correct [3] [⟨0, .z⟩] []]

-- Well-formedness and slot discipline at every depth 2 … 8.
#guard PPMProg.wf (demoProg 2) == true
#guard PPMProg.wf (demoProg 3) == true
#guard PPMProg.wf (demoProg 4) == true
#guard PPMProg.wf (demoProg 5) == true
#guard PPMProg.wf (demoProg 6) == true
#guard PPMProg.wf (demoProg 7) == true
#guard PPMProg.wf (demoProg 8) == true
#guard (List.range 9).all (fun e => PPMProg.cwidth (demoProg e)
        == rotSlotsN ⟨false, ⟨e⟩, [⟨0, PKind.z⟩]⟩) == true
#guard [2, 3, 4, 5, 6, 7, 8].map (fun e => PPMProg.cwidth (demoProg e)) == [2, 2, 4, 6, 8, 10, 12]
-- one T state per rotation at every depth ≥ 3 (and none for the Clifford π/4 block)
#guard [0, 1, 2, 3, 4, 5, 6, 7, 8].map (fun e => countMagicT (demoProg e))
        == [0, 0, 0, 1, 1, 1, 1, 1, 1]
#guard [3, 4, 5, 6].map (fun e => deepMagicDepths e) == [[], [4], [5, 4], [6, 5, 4]]
-- Negative control on the slot discipline: a forward selector reference must be rejected
#guard PPMProg.wf [PPMStmt.measureSel [0] 0 [⟨0, .z⟩] [⟨1, .z⟩]] == false
-- Negative control on `lowerRotN_wf`'s `sortedStrict` hypothesis: it is load-bearing
#guard PPMProg.wf (lowerRotN 2 0 ⟨false, ⟨4⟩, [⟨1, PKind.z⟩, ⟨0, PKind.z⟩]⟩) == false
#guard PPMProg.wf (lowerRotN 2 0 ⟨false, ⟨4⟩, [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]⟩) == true
-- Negative control on the cascade shape: the terminal block is not a plain `measureSel`
#guard (demoProg 5).any (fun st => match st with | .measureSel2 .. => true | _ => false) == true
#guard (demoProg 3).any (fun st => match st with | .measureSel2 .. => true | _ => false) == false

/-! ### Physics guards: the Float sweep. -/

private def initVF (e : Nat) (d : Bool) (fudge : Float) : Array Cx :=
  let nb := e - 2
  (Array.range (2 ^ (2 + nb))).map (fun i =>
    if (i.testBit 0 != d) || i.testBit 1 then zeroF
    else (List.range nb).foldl (fun acc j =>
      if i.testBit (2 + j) then
        Cx.mul acc (cexpF (fudge * 2.0 * piF / (2.0 ^ (e - j).toFloat))) else acc) oneF)

private def bitsF (n k : Nat) : List Bool := (List.range k).map (fun i => n.testBit i)

/-- Worst relative residual against `diag(e^{-iθ}, e^{+iθ})`, and the number of live branches. -/
private def sweepF (e : Nat) (p : PPMProg) (fudge : Float) : Float × Nat :=
  let nb := e - 2
  let w := 2 + nb
  let ph := cexpF (2.0 * piF / (2.0 ^ e.toFloat))
  (List.range (2 ^ (2 * nb))).foldl (fun (acc : Float × Nat) n =>
    let om := bitsF n (2 * nb)
    let v0 := runPF w om [] p (initVF e false fudge)
    let v1 := runPF w om [] p (initVF e true fudge)
    let nr := (List.range (2 ^ (w - 1))).foldl (fun m t => fmax m (Cx.nrm v0[2 * t]!)) 0.0
    if nr < 1e-9 then acc else
      let r := (List.range (2 ^ (w - 1))).foldl
        (fun m t => fmax m (Cx.nrm (Cx.sub v1[2 * t + 1]! (Cx.mul v0[2 * t]! ph)))) 0.0
      (fmax acc.1 (r / nr), acc.2 + 1)) (0.0, 0)

/-- Negative control (a): destroy the terminal block in `X` on both first-outcome branches
(i.e. forget that the `π/4` repair is absorbed into the axis). -/
private def badAxis : PPMStmt → PPMStmt
  | .measureSel2 s1 s2 d P00 P01 P10 _ => .measureSel2 s1 s2 d P00 P01 P10 P10
  | st => st

/-- Negative control (b): strip the skip logic — every block runs unconditionally. -/
private def badSkip : PPMStmt → PPMStmt
  | .measureSel _ d Pt _ => .measure d Pt
  | .measureSel2 _ _ d _ _ P10 _ => .measure d P10
  | st => st

/-- The sweep lays the wires out as `data 0 | flag 1 | magic 2 …`.  At depth `≤ 3` there is no
flag, so the single magic wire is `2` and the lowering is invoked at `a = 2`. -/
private def sweepProg (e : Nat) : PPMProg :=
  if e ≤ 3 then lowerRotN 2 0 ⟨false, ⟨e⟩, [⟨0, PKind.z⟩]⟩ else demoProg e

#guard sweepProg 4 == demoProg 4

-- The cascade is exact at every depth 3 … 6, and the live-branch count is `3·2^(e−2) − 2`.
#guard (sweepF 3 (sweepProg 3) 1.0).1 < 1e-12
#guard (sweepF 4 (sweepProg 4) 1.0).1 < 1e-12
#guard (sweepF 5 (sweepProg 5) 1.0).1 < 1e-12
#guard (sweepF 6 (sweepProg 6) 1.0).1 < 1e-12
#guard [3, 4, 5, 6].map (fun e => (sweepF e (sweepProg e) 1.0).2) == [4, 10, 22, 46]
-- (a) wrong terminal axis
#guard (sweepF 4 ((sweepProg 4).map badAxis) 1.0).1 > 1e-2
#guard (sweepF 5 ((sweepProg 5).map badAxis) 1.0).1 > 1e-2
#guard (sweepF 6 ((sweepProg 6).map badAxis) 1.0).1 > 1e-2
-- (b) no skip logic — and note the live-branch count blows up, the second signature of the bug
#guard (sweepF 4 ((sweepProg 4).map badSkip) 1.0).1 > 1e-2
#guard (sweepF 5 ((sweepProg 5).map badSkip) 1.0).1 > 1e-2
#guard [4, 5].map (fun e => (sweepF e ((sweepProg e).map badSkip) 1.0).2) == [16, 64]
-- (c) wrong magic-state angle
#guard (sweepF 4 (sweepProg 4) 1.5).1 > 1e-2
#guard (sweepF 5 (sweepProg 5) 1.5).1 > 1e-2
#guard (sweepF 6 (sweepProg 6) 1.5).1 > 1e-2

/-! ## §5. The conservative extension, and well-formedness. -/

/-- **Agreement at depth ≤ 3.**  On the image of the embedding `ofRot`
(`ofRot` in `FormalRV/Descent/AngleDepth.lean`) the new lowering is the old one — syntactically, not merely
denotationally.  That is what makes `lowerRotN` a conservative extension of `lowerRot`. -/
theorem lowerRotN_ofRot (a c : Nat) (r : Rot) : lowerRotN a c (ofRot r) = lowerRot a c r := by
  obtain ⟨neg, ang, axis⟩ := r
  cases ang <;> rfl

theorem rotAncN_ofRot (r : Rot) : rotAncN (ofRot r) = rotAnc r := by
  obtain ⟨neg, ang, axis⟩ := r
  cases ang <;> rfl

theorem rotSlotsN_ofRot (r : Rot) : rotSlotsN (ofRot r) = rotSlots r := by
  obtain ⟨neg, ang, axis⟩ := r
  cases ang <;> rfl

/-- Sortedness of the joint axis, reused from `sortedStrict_append_single` in `FormalRV/PauliRotation/Compiler/ToPPM/Induction.lean`. -/
theorem joint_sorted (P : PauliProduct) (q : Nat) (hs : sortedStrict P = true)
    (hw : PauliProduct.width P ≤ q) : sortedStrict (P ++ [⟨q, .z⟩]) = true :=
  sortedStrict_append_single P q .z hs
    (fun f hf => Nat.lt_of_lt_of_le (qubit_lt_width P f hf) hw)

theorem joint_width (P : PauliProduct) (q : Nat) (hw : PauliProduct.width P ≤ q) :
    PauliProduct.width (P ++ [⟨q, .z⟩]) ≤ q + 1 := by
  rw [width_append]
  show max _ (max (q + 1) 0) ≤ _
  omega

/-- Every statement of a conditional block is low for the block's own width. -/
theorem condBlock_low (P : PauliProduct) (g q s c : Nat) (hg : g < q)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ q) :
    ∀ st ∈ condBlock P g q s c, stmtLow (q + 1) st = true := by
  have hjs := joint_sorted P q hs hw
  have hjw := joint_width P q hw
  intro st hst
  simp only [condBlock, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with h | h | h <;> subst h <;>
    simp [stmtLow, hjs, hjw, hs, sortedStrict, PauliProduct.width] <;> omega

theorem headBlock_low (P : PauliProduct) (q c : Nat)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ q) :
    ∀ st ∈ headBlock P q c, stmtLow (q + 1) st = true := by
  have hjs := joint_sorted P q hs hw
  have hjw := joint_width P q hw
  intro st hst
  simp only [headBlock, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with h | h | h <;> subst h <;>
    simp [stmtLow, hjs, hjw, hs, sortedStrict, PauliProduct.width] <;> omega

theorem condTail_low (neg : Bool) (P : PauliProduct) (g q s c : Nat) (hg : g < q)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ q) :
    ∀ st ∈ condTail neg P g q s c, stmtLow (q + 1) st = true := by
  have hjs := joint_sorted P q hs hw
  have hjw := joint_width P q hw
  intro st hst
  simp only [condTail, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with h | h | h | h <;> subst h <;>
    simp [stmtLow, hjs, hjw, hs, sortedStrict, PauliProduct.width] <;> omega

/-! ### Slot discipline, parametric in the depth. -/

theorem headBlock_cwidth (P : PauliProduct) (q c : Nat) :
    PPMProg.cwidth (headBlock P q c) = 2 := rfl

theorem condBlock_cwidth (P : PauliProduct) (g q s c : Nat) :
    PPMProg.cwidth (condBlock P g q s c) = 2 := rfl

theorem condTail_cwidth (neg : Bool) (P : PauliProduct) (g q s c : Nat) :
    PPMProg.cwidth (condTail neg P g q s c) = 2 := rfl

theorem cascTail_cwidth (neg : Bool) (P : PauliProduct) (g : Nat) :
    ∀ (k q s c : Nat), PPMProg.cwidth (cascTail neg P g k q s c) = 2 * k
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | (k + 2), q, s, c => by
      show PPMProg.cwidth (condBlock P g q s c
          ++ cascTail neg P g (k + 1) (q + 1) c (c + 2)) = _
      rw [PPMProg.cwidth_append, condBlock_cwidth, cascTail_cwidth neg P g (k + 1)]
      omega

/-- **Slot bookkeeping is exact at every depth**: `2` slots per teleport block. -/
theorem lowerRotN_cwidth (a c : Nat) (r : RotN) :
    PPMProg.cwidth (lowerRotN a c r) = rotSlotsN r := by
  obtain ⟨neg, ⟨e⟩, axis⟩ := r
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => cases neg <;> rfl
  | 3 => rfl
  | (k + 4) =>
      show PPMProg.cwidth (headBlock axis (a + 1) c
          ++ cascTail neg axis a (k + 1) (a + 2) c (c + 2)) = 2 * (k + 2)
      rw [PPMProg.cwidth_append, headBlock_cwidth, cascTail_cwidth]
      omega

/-- **The cascade tail emits exactly one `useT`, at every `k ≥ 1`.**  `useT` comes only from the
terminal `π/8` block, so `countMagicT` remains an honest T-count and does not silently absorb the
deeper magic states — those are the named obligation `deepMagicDepths`.

Scope: this is about `cascTail`, not about a whole rotation. Per rotation the count is
`if 3 ≤ exp then 1 else 0` — it is **zero** at depths 0–2 (`π`, `π/2`, `π/4` emit no magic at all),
so "one per rotation at every depth" would be false. -/
theorem cascTail_magicT (neg : Bool) (P : PauliProduct) (g : Nat) :
    ∀ (k q s c : Nat), 1 ≤ k → countMagicT (cascTail neg P g k q s c) = 1
  | 0, _, _, _, h => absurd h (by omega)
  | 1, _, _, _, _ => by cases neg <;> rfl
  | (k + 2), q, s, c, _ => by
      show countMagicT (condBlock P g q s c
          ++ cascTail neg P g (k + 1) (q + 1) c (c + 2)) = _
      rw [countMagicT_append, cascTail_magicT neg P g (k + 1) (q + 1) c (c + 2) (by omega)]
      rfl

theorem lowerRotN_magicT (a c : Nat) (r : RotN) :
    countMagicT (lowerRotN a c r) = (if 3 ≤ r.angle.exp then 1 else 0) := by
  obtain ⟨neg, ⟨e⟩, axis⟩ := r
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => cases neg <;> rfl
  | 3 => rfl
  | (k + 4) =>
      rw [show (if 3 ≤ k + 4 then (1 : Nat) else 0) = 1 from by simp]
      show countMagicT (headBlock axis (a + 1) c
          ++ cascTail neg axis a (k + 1) (a + 2) c (c + 2)) = 1
      rw [countMagicT_append, cascTail_magicT neg axis a (k + 1) (a + 2) c (c + 2) (by omega)]
      rfl

/-! ### Well-formedness, parametric in the depth (no `decide` on `e`). -/

theorem headBlock_wf (P : PauliProduct) (q c : Nat) (hs : sortedStrict P = true)
    (hne : P.isEmpty = false) (hw : PauliProduct.width P ≤ q) :
    PPMProg.wfFrom c (headBlock P q c) = true := by
  have hjs := joint_sorted P q hs hw
  simp [PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, headBlock, hjs, hs, hne, sortedStrict]

theorem condBlock_wf (P : PauliProduct) (g q s c : Nat) (hs : sortedStrict P = true)
    (hne : P.isEmpty = false) (hw : PauliProduct.width P ≤ q) (hsc : s < c) :
    PPMProg.wfFrom c (condBlock P g q s c) = true := by
  have hjs := joint_sorted P q hs hw
  simp [PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, condBlock, hjs, hs, hne, sortedStrict]
  exact ⟨hsc, Nat.le_of_lt hsc⟩

theorem condTail_wf (neg : Bool) (P : PauliProduct) (g q s c : Nat)
    (hs : sortedStrict P = true) (hne : P.isEmpty = false)
    (hw : PauliProduct.width P ≤ q) (hsc : s < c) :
    PPMProg.wfFrom c (condTail neg P g q s c) = true := by
  have hjs := joint_sorted P q hs hw
  cases neg <;>
    simp [PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, condTail, hjs, hs, hne, sortedStrict] <;>
    exact ⟨hsc, Nat.le_of_lt hsc⟩

theorem cascTail_wf (neg : Bool) (P : PauliProduct) (g : Nat)
    (hs : sortedStrict P = true) (hne : P.isEmpty = false) :
    ∀ (k q s c : Nat), PauliProduct.width P ≤ q → s < c →
      PPMProg.wfFrom c (cascTail neg P g k q s c) = true
  | 0, _, _, _, _, _ => rfl
  | 1, q, s, c, hw, hsc => condTail_wf neg P g q s c hs hne hw hsc
  | (k + 2), q, s, c, hw, hsc => by
      show PPMProg.wfFrom c
          (condBlock P g q s c ++ cascTail neg P g (k + 1) (q + 1) c (c + 2)) = true
      rw [PPMProg.wfFrom_append, condBlock_cwidth,
          condBlock_wf P g q s c hs hne hw hsc,
          cascTail_wf neg P g hs hne (k + 1) (q + 1) c (c + 2) (by omega) (by omega)]
      rfl

/-- **The lowering is well-formed at every depth.**  Slots bind sequentially from `c`, every
selector and every correction references only already-bound outcomes, and every emitted Pauli
product is canonical and nonempty — proved by induction on the depth, not by `decide`. -/
theorem lowerRotN_wf (a c : Nat) (r : RotN) (hs : sortedStrict r.axis = true)
    (hne : r.axis.isEmpty = false) (hw : PauliProduct.width r.axis ≤ a) :
    PPMProg.wfFrom c (lowerRotN a c r) = true := by
  obtain ⟨neg, ⟨e⟩, axis⟩ := r
  simp only at hs hne hw
  match e with
  | 0 => rfl
  | 1 => show (sortedStrict axis && !axis.isEmpty) && true = true
         simp [hs, hne]
  | 2 =>
      have hjs := joint_sorted axis a hs hw
      cases neg <;>
        simp [lowerRotN, PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, hjs, hs, hne,
          sortedStrict]
  | 3 =>
      have hjs := joint_sorted axis a hs hw
      cases neg <;>
        simp [lowerRotN, PPMProg.wfFrom, PPMStmt.wfAt, PPMStmt.binds, hjs, hs, hne,
          sortedStrict]
  | (k + 4) =>
      show PPMProg.wfFrom c (headBlock axis (a + 1) c
          ++ cascTail neg axis a (k + 1) (a + 2) c (c + 2)) = true
      rw [PPMProg.wfFrom_append, headBlock_cwidth,
          headBlock_wf axis (a + 1) c hs hne (by omega),
          cascTail_wf neg axis a hs hne (k + 1) (a + 2) c (c + 2) (by omega) (by omega)]
      rfl

/-- The whole program binds its slots from `c0` when lowered at the initial counter. -/
theorem lowerRotN_wf_zero (a : Nat) (r : RotN) (hs : sortedStrict r.axis = true)
    (hne : r.axis.isEmpty = false) (hw : PauliProduct.width r.axis ≤ a) :
    PPMProg.wf (lowerRotN a 0 r) = true :=
  lowerRotN_wf a 0 r hs hne hw

/-! ## §6. The `X`-destruction block identities at an arbitrary angle.

`TBlock.lean` proves the four branches of the teleport block only at `θ = π/8`, and only with
the `π/4` repair already absorbed into the `Y` axis.  The cascade needs the **`X`-destruction**
block at an arbitrary real `θ`, whose `a = 1` branch deliberately leaves the conjugate rotation
`e^{+iθP}` standing — that residue is what the next block repairs.  These four identities are
the new mathematical content of this module; everything above depth 3 rests on them.

Proof shape is inherited verbatim from `tBlock_branch_00` in `FormalRV/PauliRotation/Compiler/ToPPM/TBlock.lean`: split the joint projector with
`projHalf_mulVec` + `mulVec_joint_tensorHigh`, push the `X` destruction through with
`mulVec_xn_tensorHigh`, unfold `rotOf`, and close coefficient-wise with the double-angle
identities and the Pythagorean relation.  At `θ = π/8` the `a = 0` pair reproduces
`tBlock_branch_00/01` exactly. -/

theorem xBlock_branch_00 (n : Nat) (θ : ℝ) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ψ : Fin (2 ^ n) → ℂ) :
    (projHalf (axisMat (n + 1) [(⟨n, .x⟩ : PFactor)]) false).mulVec
      ((projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) false).mulVec
        (tensorHigh n 1 (phaseC (2 * θ)) ψ))
      = ((2⁻¹ : ℂ) * phaseC θ)
          • tensorHigh n 1 1 ((rotOf θ (axisMat n P)).mulVec ψ) := by
  have h1 : (projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) false).mulVec
      (tensorHigh n 1 (phaseC (2 * θ)) ψ)
      = (2⁻¹ : ℂ) • (tensorHigh n 1 (phaseC (2 * θ)) ψ
          + tensorHigh n 1 (-(phaseC (2 * θ))) ((axisMat n P).mulVec ψ)) := by
    rw [projHalf_mulVec, mulVec_joint_tensorHigh n P hs hw hk]
    simp
  rw [h1, projHalf_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      mulVec_xn_tensorHigh, mulVec_xn_tensorHigh, rotOf,
      Matrix.sub_mulVec, smul_mulVec, smul_mulVec, Matrix.one_mulVec]
  funext m
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Bool.false_eq_true,
    ite_false, one_smul, Pi.sub_apply, tensorHigh]
  rw [phaseC_eq, phaseC_eq, Real.cos_two_mul, Real.sin_two_mul]
  have hpy : Complex.sin (θ : ℂ) ^ 2 = 1 - Complex.cos (θ : ℂ) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (θ : ℂ)
  by_cases h : (m : Nat).testBit n <;>
    simp only [h, ite_true] <;> push_cast <;> ring_nf <;>
    simp only [Complex.I_sq, hpy] <;> ring

theorem xBlock_branch_01 (n : Nat) (θ : ℝ) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ψ : Fin (2 ^ n) → ℂ) :
    (projHalf (axisMat (n + 1) [(⟨n, .x⟩ : PFactor)]) true).mulVec
      ((projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) false).mulVec
        (tensorHigh n 1 (phaseC (2 * θ)) ψ))
      = ((2⁻¹ : ℂ) * phaseC θ)
          • tensorHigh n 1 (-1)
              ((axisMat n P).mulVec ((rotOf θ (axisMat n P)).mulVec ψ)) := by
  have h1 : (projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) false).mulVec
      (tensorHigh n 1 (phaseC (2 * θ)) ψ)
      = (2⁻¹ : ℂ) • (tensorHigh n 1 (phaseC (2 * θ)) ψ
          + tensorHigh n 1 (-(phaseC (2 * θ))) ((axisMat n P).mulVec ψ)) := by
    rw [projHalf_mulVec, mulVec_joint_tensorHigh n P hs hw hk]
    simp
  rw [h1, projHalf_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      mulVec_xn_tensorHigh, mulVec_xn_tensorHigh, rotOf,
      Matrix.sub_mulVec, smul_mulVec, smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, axisMat_mul_self, Matrix.one_mulVec]
  funext m
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.sub_apply, tensorHigh]
  rw [phaseC_eq, phaseC_eq, Real.cos_two_mul, Real.sin_two_mul]
  have hpy : Complex.sin (θ : ℂ) ^ 2 = 1 - Complex.cos (θ : ℂ) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (θ : ℂ)
  by_cases h : (m : Nat).testBit n <;>
    simp only [h, ite_true] <;> push_cast <;> ring_nf <;>
    simp only [Complex.I_sq, hpy] <;> ring

/-- **The cascade's reason to exist.**  On the `a = 1` branch the block leaves the conjugate
rotation `e^{+iθP}` — an error of angle `2θ`, which is `π/2^(e−1)`: one depth shallower.  For
`θ = π/4` and `θ = π/8` that repair is a Pauli resp. an axis twist (the existing S- and
T-blocks); from `θ = π/16` it is a genuine rotation, hence another block. -/
theorem xBlock_branch_10 (n : Nat) (θ : ℝ) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ψ : Fin (2 ^ n) → ℂ) :
    (projHalf (axisMat (n + 1) [(⟨n, .x⟩ : PFactor)]) false).mulVec
      ((projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) true).mulVec
        (tensorHigh n 1 (phaseC (2 * θ)) ψ))
      = ((2⁻¹ : ℂ) * phaseC θ)
          • tensorHigh n 1 1 ((rotOf (-θ) (axisMat n P)).mulVec ψ) := by
  have h1 : (projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) true).mulVec
      (tensorHigh n 1 (phaseC (2 * θ)) ψ)
      = (2⁻¹ : ℂ) • (tensorHigh n 1 (phaseC (2 * θ)) ψ
          - tensorHigh n 1 (-(phaseC (2 * θ))) ((axisMat n P).mulVec ψ)) := by
    rw [projHalf_mulVec, mulVec_joint_tensorHigh n P hs hw hk]
    simp [sub_eq_add_neg]
  rw [h1, projHalf_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
      mulVec_xn_tensorHigh, mulVec_xn_tensorHigh, rotOf, Real.cos_neg, Real.sin_neg,
      Matrix.sub_mulVec, smul_mulVec, smul_mulVec, Matrix.one_mulVec]
  funext m
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Bool.false_eq_true,
    ite_false, one_smul, Pi.sub_apply, tensorHigh]
  rw [phaseC_eq, phaseC_eq, Real.cos_two_mul, Real.sin_two_mul]
  have hpy : Complex.sin (θ : ℂ) ^ 2 = 1 - Complex.cos (θ : ℂ) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (θ : ℂ)
  by_cases h : (m : Nat).testBit n <;>
    simp only [h, ite_true] <;> push_cast <;> ring_nf <;>
    simp only [Complex.I_sq, hpy] <;> ring

theorem xBlock_branch_11 (n : Nat) (θ : ℝ) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ψ : Fin (2 ^ n) → ℂ) :
    (projHalf (axisMat (n + 1) [(⟨n, .x⟩ : PFactor)]) true).mulVec
      ((projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) true).mulVec
        (tensorHigh n 1 (phaseC (2 * θ)) ψ))
      = (-(2⁻¹ : ℂ) * phaseC θ)
          • tensorHigh n 1 (-1)
              ((axisMat n P).mulVec ((rotOf (-θ) (axisMat n P)).mulVec ψ)) := by
  have h1 : (projHalf (axisMat (n + 1) (P ++ [⟨n, .z⟩])) true).mulVec
      (tensorHigh n 1 (phaseC (2 * θ)) ψ)
      = (2⁻¹ : ℂ) • (tensorHigh n 1 (phaseC (2 * θ)) ψ
          - tensorHigh n 1 (-(phaseC (2 * θ))) ((axisMat n P).mulVec ψ)) := by
    rw [projHalf_mulVec, mulVec_joint_tensorHigh n P hs hw hk]
    simp [sub_eq_add_neg]
  rw [h1, projHalf_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
      mulVec_xn_tensorHigh, mulVec_xn_tensorHigh, rotOf, Real.cos_neg, Real.sin_neg,
      Matrix.sub_mulVec, smul_mulVec, smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, axisMat_mul_self, Matrix.one_mulVec]
  funext m
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.sub_apply, tensorHigh]
  rw [phaseC_eq, phaseC_eq, Real.cos_two_mul, Real.sin_two_mul]
  have hpy : Complex.sin (θ : ℂ) ^ 2 = 1 - Complex.cos (θ : ℂ) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (θ : ℂ)
  by_cases h : (m : Nat).testBit n <;>
    simp only [h, ite_true] <;> push_cast <;> ring_nf <;>
    simp only [Complex.I_sq, hpy] <;> ring

/-! ## §7. The block step theorems. -/

/-- The branch scalar of one `X`-destruction block at angle `θ`. -/
noncomputable def xScal (θ : ℝ) (a b : Bool) : ℂ :=
  (if a && b then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ)) * phaseC θ

/-- The collapsed magic-ancilla amplitude of one `X`-destruction block. -/
noncomputable def xAncOut (b : Bool) : ℂ := if b then -1 else 1

/-- The signed angle the block actually realizes on its first outcome. -/
noncomputable def xTheta (θ : ℝ) (a : Bool) : ℝ := if a then -θ else θ

/-- The branch scalar of a skipped block: `1` on its one live branch, `0` on the three
branches a `|0⟩` flag makes impossible. -/
noncomputable def skipScal (ω : Nat → Bool) (c : Nat) : ℂ :=
  if ω c || ω (c + 1) then 0 else 1

/-- **One unconditional block, at any angle.**  Uniform on all four branches: the emitted
`correct` cancels the Pauli residue, so the data factor is `e^{∓iθP}` with the sign given by
the first outcome. -/
theorem headBlock_denote (n : Nat) (θ : ℝ) (P : PauliProduct)
    (hs : sortedStrict P = true) (hw : PauliProduct.width P ≤ n)
    (hk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (n + 1) ω outs (headBlock P n outs.length)).mulVec
        (tensorHigh n 1 (phaseC (2 * θ)) ψ)
      = xScal θ (ω outs.length) (ω (outs.length + 1))
          • tensorHigh n 1 (xAncOut (ω (outs.length + 1)))
              ((rotOf (xTheta θ (ω outs.length)) (axisMat n P)).mulVec ψ) := by
  simp only [headBlock, xScal, xAncOut, xTheta]
  simp only [progDenote, stmtDenote, PPMStmt.binds, List.replicate,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Matrix.one_mul]
  rw [xorParity_single, getD_two_snd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  cases ho₁ : ω outs.length <;> cases ho₂ : ω (outs.length + 1) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_self,
      Bool.and_false, Bool.false_and]
  · rw [xBlock_branch_00 n θ P hs hw hk ψ, Matrix.mulVec_smul,
        show axisMat (n + 1) ([] : PauliProduct) = 1 from opsMat_one (n + 1),
        Matrix.one_mulVec]
  · rw [xBlock_branch_01 n θ P hs hw hk ψ, Matrix.mulVec_smul,
        mulVec_axis_tensorHigh' n P hs hw, Matrix.mulVec_mulVec, axisMat_mul_self,
        Matrix.one_mulVec]
  · rw [xBlock_branch_10 n θ P hs hw hk ψ, Matrix.mulVec_smul,
        show axisMat (n + 1) ([] : PauliProduct) = 1 from opsMat_one (n + 1),
        Matrix.one_mulVec]
  · rw [xBlock_branch_11 n θ P hs hw hk ψ, Matrix.mulVec_smul,
        mulVec_axis_tensorHigh' n P hs hw, Matrix.mulVec_mulVec, axisMat_mul_self,
        Matrix.one_mulVec]

/-! ### The `|0⟩` flag. -/

/-- `Z` on the flag passes up through one more ancilla split — so the flag stays a `+1`
eigenstate no matter how many spent magic wires accumulate above it. -/
theorem zflag_lift (n g : Nat) (hg : g < n) (μ : ℂ) (Φ : Fin (2 ^ n) → ℂ)
    (hΦ : (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ) :
    (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec (tensorHigh n 1 μ Φ)
      = tensorHigh n 1 μ Φ := by
  rw [mulVec_axis_tensorHigh' n [⟨g, .z⟩] rfl (by
        show max (g + 1) 0 ≤ n; omega) 1 μ Φ, hΦ]

/-- The flag wire, freshly allocated at amplitude `0`, is a `+1` `Z`-eigenstate. -/
theorem zflag_base (m : Nat) (χ : Fin (2 ^ m) → ℂ) :
    (axisMat (m + 1) [(⟨m, .z⟩ : PFactor)]).mulVec (tensorHigh m 1 0 χ)
      = tensorHigh m 1 0 χ := by
  rw [mulVec_zn_tensorHigh, neg_zero]

/-- Measuring a `+1` eigenstate is deterministic: outcome `0` leaves it alone, outcome `1` is
the zero vector.  This is what forces both slots of a skipped block to `0`. -/
theorem projHalf_eigen (d : Nat) (Q : PauliProduct) (v : Fin (2 ^ d) → ℂ)
    (hv : (axisMat d Q).mulVec v = v) (b : Bool) :
    (projHalf (axisMat d Q) b).mulVec v = (if b then 0 else v) := by
  rw [projHalf_mulVec, hv]
  cases b
  · simp
    module
  · simp

/-! ### Trace bookkeeping for the two slots a block binds. -/

theorem extendTrace_two (ω : Nat → Bool) (outs : List Bool) :
    extendTrace ω outs 2 = (outs ++ [ω outs.length]) ++ [ω (outs.length + 1)] := by
  show ((outs ++ [ω outs.length]) ++ [ω (outs ++ [ω outs.length]).length]) = _
  simp

theorem extendTrace_two_self (ω : Nat → Bool) (outs : List Bool) :
    (extendTrace ω outs 2).getD outs.length false = ω outs.length := by
  rw [extendTrace_two, getD_two_fst]

theorem extendTrace_two_lt (ω : Nat → Bool) (outs : List Bool) (s : Nat)
    (hs : s < outs.length) :
    (extendTrace ω outs 2).getD s false = outs.getD s false := by
  rw [extendTrace_two,
      getD_append_lt _ _ _ (by rw [List.length_append]; simp; omega),
      getD_append_lt _ _ _ hs]

/-! ### The conditional blocks. -/

/-- With the selector set, a conditional block is the unconditional one — statement by
statement, matrix by matrix. -/
theorem condBlock_progDenote_run (n g s : Nat) (P : PauliProduct)
    (ω : Nat → Bool) (outs : List Bool) (hs2 : s < outs.length)
    (hsel : outs.getD s false = true) :
    progDenote (n + 1) ω outs (condBlock P g n s outs.length)
      = progDenote (n + 1) ω outs (headBlock P n outs.length) := by
  simp only [condBlock, headBlock, progDenote, stmtDenote, PPMStmt.binds,
    List.replicate, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Matrix.one_mul]
  simp only [xorParity_single, getD_append_lt _ _ _ hs2, hsel, ite_true]

/-- **A skipped block is the identity or the zero map.**  Measuring `Z` on the `|0⟩` flag
forces both outcome slots to `0`; the block's `correct` is then inert and the state is
untouched.  On the three impossible branches the denotation is exactly `0`. -/
theorem condBlock_denote_skip (n g : Nat) (hg : g < n) (P : PauliProduct)
    (μ : ℂ) (Φ : Fin (2 ^ n) → ℂ)
    (hΦ : (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ)
    (s : Nat) (ω : Nat → Bool) (outs : List Bool)
    (hs2 : s < outs.length) (hsel : outs.getD s false = false) :
    (progDenote (n + 1) ω outs (condBlock P g n s outs.length)).mulVec
        (tensorHigh n 1 μ Φ)
      = skipScal ω outs.length • tensorHigh n 1 μ Φ := by
  have hZ : (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec (tensorHigh n 1 μ Φ)
      = tensorHigh n 1 μ Φ := zflag_lift n g hg μ Φ hΦ
  simp only [condBlock, skipScal]
  simp only [progDenote, stmtDenote, PPMStmt.binds, List.replicate,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Matrix.one_mul]
  simp only [xorParity_single, getD_two_snd, getD_append_lt _ _ _ hs2, hsel,
    Bool.false_eq_true, ite_false]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      projHalf_eigen (n + 1) _ _ hZ]
  cases ho₁ : ω outs.length
  · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [projHalf_eigen (n + 1) _ _ hZ]
    cases ho₂ : ω (outs.length + 1)
    · simp only [Bool.false_eq_true, ite_false, one_smul]
      rw [show axisMat (n + 1) ([] : PauliProduct) = 1 from opsMat_one (n + 1),
          Matrix.one_mulVec]
    · simp only [ite_true, zero_smul, Matrix.mulVec_zero]
  · simp only [ite_true, Bool.true_or, zero_smul,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- With the selector set, the terminal block is the repo's `π/8` T-block
(`lowerRot` in `FormalRV/PauliRotation/Compiler/ToPPM/Lowering.lean`) — `measureSel2`'s first selector being true reduces its four-way choice
to the T-block's own two-way `Y`/`X` selection.  This is what makes `lowerRot_denote_eighth`
the base case rather than a re-proof. -/
theorem condTail_progDenote_run (neg : Bool) (n g s : Nat) (P : PauliProduct)
    (ω : Nat → Bool) (outs : List Bool) (hs2 : s < outs.length)
    (hsel : outs.getD s false = true) :
    progDenote (n + 1) ω outs (condTail neg P g n s outs.length)
      = progDenote (n + 1) ω outs
          (lowerRot n outs.length ⟨neg, RAngle.piEighth, P⟩) := by
  have hlr : lowerRot n outs.length (⟨neg, RAngle.piEighth, P⟩ : Rot)
      = [PPMStmt.useT n, PPMStmt.measure outs.length (P ++ [⟨n, .z⟩]),
         PPMStmt.measureSel [outs.length] (outs.length + 1) [⟨n, .y⟩] [⟨n, .x⟩],
         PPMStmt.correct (if neg then [outs.length, outs.length + 1] else [outs.length + 1])
           P []] := rfl
  rw [hlr]
  simp only [condTail, progDenote, stmtDenote, PPMStmt.binds,
    List.replicate, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, Matrix.one_mul]
  simp only [xorParity_single, getD_append_lt _ _ _ hs2, hsel, ite_true,
    getD_append_self]

theorem condTail_denote_skip (neg : Bool) (n g : Nat) (hg : g < n) (P : PauliProduct)
    (μ : ℂ) (Φ : Fin (2 ^ n) → ℂ)
    (hΦ : (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ)
    (s : Nat) (ω : Nat → Bool) (outs : List Bool)
    (hs2 : s < outs.length) (hsel : outs.getD s false = false) :
    (progDenote (n + 1) ω outs (condTail neg P g n s outs.length)).mulVec
        (tensorHigh n 1 μ Φ)
      = skipScal ω outs.length • tensorHigh n 1 μ Φ := by
  have hZ : (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec (tensorHigh n 1 μ Φ)
      = tensorHigh n 1 μ Φ := zflag_lift n g hg μ Φ hΦ
  simp only [condTail, skipScal]
  simp only [progDenote, stmtDenote, PPMStmt.binds, List.replicate,
    List.append_nil, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Matrix.one_mul, Matrix.mul_one]
  simp only [xorParity_single, xorParity_pair, getD_two_snd, getD_two_fst,
    getD_append_lt _ _ _ hs2, hsel, Bool.false_eq_true, ite_false, ite_self]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      projHalf_eigen (n + 1) _ _ hZ]
  cases ho₁ : ω outs.length
  · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [projHalf_eigen (n + 1) _ _ hZ]
    cases ho₂ : ω (outs.length + 1)
    · simp only [Bool.false_eq_true, ite_false, one_smul]
      cases neg <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, xorParity_single,
          xorParity_pair, getD_two_snd, getD_two_fst, Bool.xor_false,
          Bool.false_xor] <;>
        rw [show axisMat (n + 1) ([] : PauliProduct) = 1 from opsMat_one (n + 1),
            Matrix.one_mulVec]
    · simp only [ite_true, zero_smul, Matrix.mulVec_zero]
  · simp only [ite_true, Bool.true_or, zero_smul,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ## §8. The cascade correctness.

The angle bookkeeping: a `k`-block tail realizes `±π/2^(k+2)`, its first block consumes the
magic state `(1, e^{2iθ})` at that angle, and — the engine of the whole construction —
`2 · tTheta (k+2) = tTheta (k+1)`, i.e. the error a block leaves on its bad outcome is exactly
the angle the remaining, one-block-shorter tail realizes. -/

/-- The signed angle a `k`-block tail realizes: `±π/2^(k+2)` (and `0` for the empty tail). -/
noncomputable def tTheta (neg : Bool) : Nat → ℝ
  | 0 => 0
  | k + 1 => if neg then -(Real.pi / 2 ^ (k + 3)) else Real.pi / 2 ^ (k + 3)

/-- The magic-state input amplitudes a `k`-block tail consumes, deepest angle first. -/
noncomputable def tAmps (neg : Bool) : Nat → List ℂ
  | 0 => []
  | k + 1 => phaseC (2 * tTheta neg (k + 1)) :: tAmps neg k

/-- A `k`-block tail consumes `k` magic states. -/
theorem tAmps_length (neg : Bool) : ∀ k : Nat, (tAmps neg k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (tAmps_length neg k)

/-- **The halving identity** — the reason the cascade terminates and is exact: the residual
error `2θ` of a depth-`e` block is precisely the rotation the depth-`(e−1)` tail performs. -/
theorem tTheta_double (neg : Bool) (k : Nat) :
    2 * tTheta neg (k + 2) = tTheta neg (k + 1) := by
  have hne : (2 : ℝ) ^ (k + 3) ≠ 0 := by positivity
  have h : (2 : ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
  show 2 * (if neg then -(Real.pi / 2 ^ (k + 4)) else Real.pi / 2 ^ (k + 4))
      = (if neg then -(Real.pi / 2 ^ (k + 3)) else Real.pi / 2 ^ (k + 3))
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rw [h] <;> field_simp

theorem tTheta_one_eq (neg : Bool) (P : PauliProduct) :
    tTheta neg 1 = Rot.theta ⟨neg, RAngle.piEighth, P⟩ := by
  show (if neg then -(Real.pi / 2 ^ 3) else Real.pi / 2 ^ 3)
      = (if neg then -(RAngle.piEighth.val) else RAngle.piEighth.val)
  cases neg <;> norm_num [RAngle.val]

theorem tAmps_one_eq (neg : Bool) (P : PauliProduct) :
    phaseC (2 * tTheta neg 1) = ancInAmp (⟨neg, RAngle.piEighth, P⟩ : Rot) := by
  cases neg
  · show phaseC (2 * (Real.pi / 2 ^ 3)) = phaseC (Real.pi / 4)
    rw [show (2 : ℝ) * (Real.pi / 2 ^ 3) = Real.pi / 4 from by ring]
  · show phaseC (2 * -(Real.pi / 2 ^ 3)) = phaseC (-(Real.pi / 4))
    rw [show (2 : ℝ) * -(Real.pi / 2 ^ 3) = -(Real.pi / 4) from by ring]

/-- The terminal block's branch scalar and collapsed ancilla — the repo's own `π/8` tables
(`ancOutAmp`, `rotScalar` in `FormalRV/PauliRotation/Compiler/ToPPM/RotStep.lean`), read off at an irrelevant axis (they never inspect it). -/
noncomputable def tScal (neg : Bool) (o₁ o₂ : Bool) : ℂ :=
  rotScalar (⟨neg, RAngle.piEighth, []⟩ : Rot) o₁ o₂

noncomputable def tAnc (neg : Bool) (o₁ o₂ : Bool) : ℂ :=
  ancOutAmp (⟨neg, RAngle.piEighth, []⟩ : Rot) o₁ o₂

theorem tScal_eq (neg : Bool) (P : PauliProduct) (o₁ o₂ : Bool) :
    rotScalar (⟨neg, RAngle.piEighth, P⟩ : Rot) o₁ o₂ = tScal neg o₁ o₂ := rfl

theorem tAnc_eq (neg : Bool) (P : PauliProduct) (o₁ o₂ : Bool) :
    ancOutAmp (⟨neg, RAngle.piEighth, P⟩ : Rot) o₁ o₂ = tAnc neg o₁ o₂ := rfl

/-- The total branch scalar of a `k`-block tail. -/
noncomputable def tailScal (neg : Bool) (ω : Nat → Bool) : Nat → Nat → Bool → ℂ
  | 0, _, _ => 1
  | 1, c, sel => if sel then tScal neg (ω c) (ω (c + 1)) else skipScal ω c
  | (k + 2), c, sel =>
      if sel then
        xScal (tTheta neg (k + 2)) (ω c) (ω (c + 1)) * tailScal neg ω (k + 1) (c + 2) (ω c)
      else skipScal ω c * tailScal neg ω (k + 1) (c + 2) false

/-- The collapsed magic amplitudes of a `k`-block tail.  A skipped block leaves its magic
state untouched — its amplitude is still the input `e^{2iθ}`. -/
noncomputable def tailOut (neg : Bool) (ω : Nat → Bool) : Nat → Nat → Bool → List ℂ
  | 0, _, _ => []
  | 1, c, sel => [if sel then tAnc neg (ω c) (ω (c + 1)) else phaseC (2 * tTheta neg 1)]
  | (k + 2), c, sel =>
      (if sel then xAncOut (ω (c + 1)) else phaseC (2 * tTheta neg (k + 2)))
        :: tailOut neg ω (k + 1) (c + 2) (if sel then ω c else false)

/-! ### The flag commutes with the data axis. -/

/-- Two involutions whose product is an involution commute — pure algebra, applied to the
`snoc` split `axisMat (P ++ [Z g]) = axisMat P · axisMat (Z g)` (`axisMat_snoc_split` in `FormalRV/PauliRotation/Compiler/ToPPM/BlockIdentities.lean`). -/
theorem axisMat_comm_flag (n : Nat) (P : PauliProduct) (g : Nat)
    (hbelow : ∀ f ∈ P, f.qubit < g) :
    axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P
      = axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)] := by
  have hAA := axisMat_mul_self n P
  have hBB := axisMat_mul_self n [(⟨g, .z⟩ : PFactor)]
  have hCC : axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)]
      * axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)] = 1 := by
    have h := axisMat_mul_self n (P ++ [(⟨g, .z⟩ : PFactor)])
    rw [axisMat_snoc_split n P ⟨g, .z⟩ hbelow, ← Matrix.mul_assoc] at h
    exact h
  have h1 : axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P
      * axisMat n [(⟨g, .z⟩ : PFactor)] = axisMat n P := by
    calc axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)]
        = (axisMat n P * axisMat n P)
            * (axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P
                * axisMat n [(⟨g, .z⟩ : PFactor)]) := by
          rw [hAA, Matrix.one_mul]
      _ = axisMat n P * (axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)]
            * axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)]) := by
          simp only [Matrix.mul_assoc]
      _ = axisMat n P * 1 := by rw [hCC]
      _ = axisMat n P := Matrix.mul_one _
  calc axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P
      = axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P
          * (axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n [(⟨g, .z⟩ : PFactor)]) := by
        rw [hBB, Matrix.mul_one]
    _ = (axisMat n [(⟨g, .z⟩ : PFactor)] * axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)])
          * axisMat n [(⟨g, .z⟩ : PFactor)] := by simp only [Matrix.mul_assoc]
    _ = axisMat n P * axisMat n [(⟨g, .z⟩ : PFactor)] := by rw [h1]

theorem comm_rotOf {d : Type*} [Fintype d] [DecidableEq d] (θ : ℝ) (M N : Matrix d d ℂ)
    (h : N * M = M * N) : N * rotOf θ M = rotOf θ M * N := by
  unfold rotOf
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, h]

/-- **The flag survives the rotation.**  A data rotation on wires strictly below the flag
leaves the flag a `+1` `Z`-eigenstate — so the skip mechanism keeps working after any number
of blocks have fired. -/
theorem zflag_rot (n g : Nat) (θ : ℝ) (P : PauliProduct)
    (hbelow : ∀ f ∈ P, f.qubit < g)
    (Φ : Fin (2 ^ n) → ℂ) (hΦ : (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ) :
    (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec ((rotOf θ (axisMat n P)).mulVec Φ)
      = (rotOf θ (axisMat n P)).mulVec Φ := by
  rw [Matrix.mulVec_mulVec, comm_rotOf θ _ _ (axisMat_comm_flag n P g hbelow),
      ← Matrix.mulVec_mulVec, hΦ]

/-! ### The base case: the terminal `π/8` block, both chiralities. -/

/-- **The base case is the repo's own T-block theorem.**  `lowerRot_denote_eighth`
(`lowerRot_denote_eighth` in `FormalRV/PauliRotation/Compiler/ToPPM/RotStep.lean`) is applied verbatim on the running branch; the skipped branch is
`condTail_denote_skip`. -/
theorem condTail_denote (neg : Bool) (n g : Nat) (hgn : g < n) (P : PauliProduct)
    (hs : sortedStrict P = true) (hwn : PauliProduct.width P ≤ n)
    (hkk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (Φ : Fin (2 ^ n) → ℂ) (hΦ : (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ)
    (ω : Nat → Bool) (outs : List Bool) (s : Nat) (hs2 : s < outs.length) :
    (progDenote (n + 1) ω outs (condTail neg P g n s outs.length)).mulVec
        (tensorHigh n 1 (phaseC (2 * tTheta neg 1)) Φ)
      = tailScal neg ω 1 outs.length (outs.getD s false)
          • tensorHigh n 1
              (List.headD (tailOut neg ω 1 outs.length (outs.getD s false)) 0)
              ((rotOf (if outs.getD s false then tTheta neg 1 else 0)
                  (axisMat n P)).mulVec Φ) := by
  cases hsel : outs.getD s false
  · rw [condTail_denote_skip neg n g hgn P _ Φ hΦ s ω outs hs2 hsel]
    show _ = (if false = true then tScal neg _ _ else skipScal ω outs.length) • _
    simp only [Bool.false_eq_true, ite_false]
    show _ = skipScal ω outs.length
        • tensorHigh n 1 (phaseC (2 * tTheta neg 1)) ((rotOf 0 (axisMat n P)).mulVec Φ)
    rw [rotOf_zero, Matrix.one_mulVec]
  · rw [condTail_progDenote_run neg n g s P ω outs hs2 hsel,
        show phaseC (2 * tTheta neg 1) = ancInAmp (⟨neg, RAngle.piEighth, P⟩ : Rot) from
          tAmps_one_eq neg P,
        lowerRot_denote_eighth n ⟨neg, RAngle.piEighth, P⟩ rfl hs hwn hkk ω outs Φ]
    show rotScalar (⟨neg, RAngle.piEighth, P⟩ : Rot) _ _
        • tensorHigh n 1 (ancOutAmp (⟨neg, RAngle.piEighth, P⟩ : Rot) _ _)
            ((Rot.denote n ⟨neg, RAngle.piEighth, P⟩).mulVec Φ)
      = (if true = true then tScal neg (ω outs.length) (ω (outs.length + 1))
          else skipScal ω outs.length) • _
    simp only [ite_true]
    rw [tScal_eq, tAnc_eq]
    show _ = _ • tensorHigh n 1 (tAnc neg (ω outs.length) (ω (outs.length + 1)))
        ((rotOf (tTheta neg 1) (axisMat n P)).mulVec Φ)
    rw [show Rot.denote n (⟨neg, RAngle.piEighth, P⟩ : Rot)
          = rotOf (tTheta neg 1) (axisMat n P) from by
        unfold Rot.denote
        rw [tTheta_one_eq neg P]]

/-- **The cascade theorem (tail form), at every depth.**  A `k`-block adaptive tail,
run on `Φ ⊗ (magic states)` with the flag at wire `g` in `|0⟩`, equals an explicit branch
scalar times `e^{∓i·(π/2^(k+2))·P}` applied to the data — when its selector is set; and the
identity (or, on the branches the flag makes impossible, `0`) when its selector is clear.

The induction is on the number of blocks, with the repo's `π/8` teleport-block theorem
(`lowerRot_denote_eighth` in `FormalRV/PauliRotation/Compiler/ToPPM/RotStep.lean`) as the base case.  The step is `xBlock_branch_*` (the block leaves
`e^{±iθP}` on its bad outcome) composed with `tTheta_double` (the shorter tail realizes exactly
`2θ`) — the two facts that make the cascade exact.

The skeleton `skel` fixes only the width of the register, and any list of the tail's length serves.
It is a variable because the step from `k + 1` to `k + 2` blocks would otherwise compare the
magic-state lists of two depths, whose entries are distinct real exponentials: neither the unifier
nor the kernel refutes such an equation cheaply. -/
theorem cascTail_denote (neg : Bool) (P : PauliProduct)
    (hs : sortedStrict P = true)
    (hkk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x) (g : Nat)
    (hwg : PauliProduct.width P ≤ g) :
    ∀ (k n : Nat) (skel : List ℂ), skel.length = k → g < n →
      ∀ (Φ : Fin (2 ^ n) → ℂ), (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ →
      ∀ (ω : Nat → Bool) (outs : List Bool) (s : Nat), s < outs.length →
        (progDenote (ampsWidth n skel) ω outs
            (cascTail neg P g k n s outs.length)).mulVec
          (stateOver skel (tAmps neg k) n Φ)
        = tailScal neg ω k outs.length (outs.getD s false)
            • stateOver skel (tailOut neg ω k outs.length (outs.getD s false)) n
                ((rotOf (if outs.getD s false then tTheta neg k else 0)
                    (axisMat n P)).mulVec Φ)
  | 0, n, skel, hskel, _, Φ, _, ω, outs, s, _ => by
      obtain rfl : skel = [] := List.eq_nil_of_length_eq_zero hskel
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).mulVec Φ
          = (1 : ℂ) • ((rotOf (if outs.getD s false then tTheta neg 0 else 0)
              (axisMat n P)).mulVec Φ)
      rw [Matrix.one_mulVec, one_smul,
          show (if outs.getD s false then tTheta neg 0 else 0) = (0 : ℝ) from by
            cases outs.getD s false <;> rfl,
          rotOf_zero, Matrix.one_mulVec]
  | 1, n, skel, hskel, hgn, Φ, hΦ, ω, outs, s, hs2 => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hskel
      exact condTail_denote neg n g hgn P hs (le_trans hwg (Nat.le_of_lt hgn)) hkk Φ hΦ ω outs s
        hs2
  | (k + 2), n, skel, hskel, hgn, Φ, hΦ, ω, outs, s, hs2 => by
      obtain ⟨a, skel, rfl⟩ := List.exists_cons_of_length_eq_add_one hskel
      have hskel : skel.length = k + 1 := by simpa using hskel
      have hwn : PauliProduct.width P ≤ n := le_trans hwg (Nat.le_of_lt hgn)
      have hbelow : ∀ f ∈ P, f.qubit < g :=
        fun f hf => Nat.lt_of_lt_of_le (qubit_lt_width P f hf) hwg
      have hlen : (extendTrace ω outs 2).length = outs.length + 2 :=
        extendTrace_length ω 2 outs
      show (progDenote (ampsWidth (n + 1) skel) ω outs
              (condBlock P g n s outs.length
                ++ cascTail neg P g (k + 1) (n + 1) outs.length (outs.length + 2))).mulVec
            (stateOver skel (tAmps neg (k + 1)) (n + 1)
              (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ))
          = _
      rw [progDenote_append',
          show PPMProg.cwidth (condBlock P g n s outs.length) = 2 from rfl,
          ← Matrix.mulVec_mulVec,
          progDenote_stateOver skel (tAmps neg (k + 1)) (n + 1)
            (condBlock P g n s outs.length)
            (condBlock_low P g n s outs.length hgn hs hwn) ω outs
            (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ)]
      cases hsel : outs.getD s false
      · -- Skipped: the flag forces both slots to 0, the state is untouched, and the whole
        -- remaining tail is skipped too.
        rw [condBlock_denote_skip n g hgn P _ Φ hΦ s ω outs hs2 hsel, stateOver_smul,
            Matrix.mulVec_smul]
        have hΦ' : (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec
              (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ)
            = tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ :=
          zflag_lift n g hgn _ Φ hΦ
        rw [← hlen,
            cascTail_denote neg P hs hkk g hwg (k + 1) (n + 1) skel hskel (by omega) _ hΦ' ω
              (extendTrace ω outs 2) outs.length (by omega),
            extendTrace_two_self, hlen]
        cases ho₁ : ω outs.length
        · show _ = (skipScal ω outs.length * tailScal neg ω (k + 1) (outs.length + 2) false)
              • stateOver skel
                  (tailOut neg ω (k + 1) (outs.length + 2) false) (n + 1)
                  (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2)))
                    ((rotOf 0 (axisMat n P)).mulVec Φ))
          rw [rotOf_zero, Matrix.one_mulVec, smul_smul]
          simp only [Bool.false_eq_true, ite_false, rotOf_zero, Matrix.one_mulVec]
        · -- `ω c = 1` is impossible when the block is skipped: `skipScal = 0`.
          have hz : skipScal ω outs.length = 0 := by
            simp only [skipScal, ho₁, Bool.true_or, ite_true]
          have hz2 : tailScal neg ω (k + 2) outs.length false = 0 := by
            show skipScal ω outs.length * tailScal neg ω (k + 1) (outs.length + 2) false = 0
            rw [hz, zero_mul]
          simp only [hz, hz2, zero_smul]
          rfl
      · -- Runs: one `X`-destruction block, then the one-block-shorter tail repairs its error.
        rw [condBlock_progDenote_run n g s P ω outs hs2 hsel,
            headBlock_denote n (tTheta neg (k + 2)) P hs hwn hkk ω outs Φ,
            stateOver_smul, Matrix.mulVec_smul]
        have hΦ' : (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec
              (tensorHigh n 1 (xAncOut (ω (outs.length + 1)))
                ((rotOf (xTheta (tTheta neg (k + 2)) (ω outs.length))
                  (axisMat n P)).mulVec Φ))
            = tensorHigh n 1 (xAncOut (ω (outs.length + 1)))
                ((rotOf (xTheta (tTheta neg (k + 2)) (ω outs.length))
                  (axisMat n P)).mulVec Φ) :=
          zflag_lift n g hgn _ _ (zflag_rot n g _ P hbelow Φ hΦ)
        rw [← hlen,
            cascTail_denote neg P hs hkk g hwg (k + 1) (n + 1) skel hskel (by omega) _ hΦ' ω
              (extendTrace ω outs 2) outs.length (by omega),
            extendTrace_two_self, hlen]
        show _ = (xScal (tTheta neg (k + 2)) (ω outs.length) (ω (outs.length + 1))
              * tailScal neg ω (k + 1) (outs.length + 2) (ω outs.length))
            • stateOver skel
                (tailOut neg ω (k + 1) (outs.length + 2) (ω outs.length)) (n + 1)
                (tensorHigh n 1 (xAncOut (ω (outs.length + 1)))
                  ((rotOf (tTheta neg (k + 2)) (axisMat n P)).mulVec Φ))
        rw [rotOf_mulVec_tensorHigh n _ P hs hwn, Matrix.mulVec_mulVec,
            rotOf_mul_same (axisMat_mul_self n P), smul_smul]
        cases ho₁ : ω outs.length
        · simp only [Bool.false_eq_true, ite_false, xTheta]
          rw [show (0 : ℝ) + tTheta neg (k + 2) = tTheta neg (k + 2) from by ring]
        · simp only [ite_true, xTheta]
          rw [show tTheta neg (k + 1) + -tTheta neg (k + 2) = tTheta neg (k + 2) from by
                rw [← tTheta_double neg k]; ring]

/-! ## §9. The top-level lowering theorem. -/

theorem RotN_denote_deep (neg : Bool) (P : PauliProduct) (k m : Nat) :
    RotN.denote m ⟨neg, ⟨k + 4⟩, P⟩ = rotOf (tTheta neg (k + 2)) (axisMat m P) := by
  rw [FormalRV.Descent.RotN.denote_def]
  congr 1

/-- `lowerRotN_denote_deep` over any skeleton of the register's length: one slot for the flag and
one for each of the `k + 2` magic states. -/
theorem lowerRotN_denote_deep_of_length (neg : Bool) (P : PauliProduct)
    (hs : sortedStrict P = true)
    (hkk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (k m : Nat) (hw : PauliProduct.width P ≤ m)
    (ψ : Fin (2 ^ m) → ℂ) (ω : Nat → Bool) (outs : List Bool)
    (skel : List ℂ) (hskel : skel.length = k + 3) :
    (progDenote (ampsWidth m skel) ω outs
        (lowerRotN m outs.length ⟨neg, ⟨k + 4⟩, P⟩)).mulVec
      (stateOver skel (0 :: tAmps neg (k + 2)) m ψ)
    = tailScal neg ω (k + 2) outs.length true
        • stateOver skel (0 :: tailOut neg ω (k + 2) outs.length true) m
            ((RotN.denote m ⟨neg, ⟨k + 4⟩, P⟩).mulVec ψ) := by
  obtain ⟨a₀, skel, rfl⟩ := List.exists_cons_of_length_eq_add_one hskel
  have hskel : skel.length = k + 2 := by simpa using hskel
  obtain ⟨a₁, skel, rfl⟩ := List.exists_cons_of_length_eq_add_one hskel
  have hskel : skel.length = k + 1 := by simpa using hskel
  have hw1 : PauliProduct.width P ≤ m + 1 := by omega
  have hbelow : ∀ f ∈ P, f.qubit < m :=
    fun f hf => Nat.lt_of_lt_of_le (qubit_lt_width P f hf) hw
  have hlen : (extendTrace ω outs 2).length = outs.length + 2 :=
    extendTrace_length ω 2 outs
  rw [RotN_denote_deep neg P k m]
  show (progDenote (ampsWidth (m + 2) skel) ω outs
          (headBlock P (m + 1) outs.length
            ++ cascTail neg P m (k + 1) (m + 2) outs.length (outs.length + 2))).mulVec
        (stateOver skel (tAmps neg (k + 1)) (m + 2)
          (tensorHigh (m + 1) 1 (phaseC (2 * tTheta neg (k + 2))) (tensorHigh m 1 0 ψ)))
      = _
  rw [progDenote_append',
      show PPMProg.cwidth (headBlock P (m + 1) outs.length) = 2 from rfl,
      ← Matrix.mulVec_mulVec,
      progDenote_stateOver skel (tAmps neg (k + 1)) (m + 2)
        (headBlock P (m + 1) outs.length)
        (headBlock_low P (m + 1) outs.length hs hw1) ω outs
        (tensorHigh (m + 1) 1 (phaseC (2 * tTheta neg (k + 2))) (tensorHigh m 1 0 ψ)),
      headBlock_denote (m + 1) (tTheta neg (k + 2)) P hs hw1 hkk ω outs (tensorHigh m 1 0 ψ),
      stateOver_smul, Matrix.mulVec_smul]
  have hΦ' : (axisMat (m + 2) [(⟨m, .z⟩ : PFactor)]).mulVec
        (tensorHigh (m + 1) 1 (xAncOut (ω (outs.length + 1)))
          ((rotOf (xTheta (tTheta neg (k + 2)) (ω outs.length))
            (axisMat (m + 1) P)).mulVec (tensorHigh m 1 0 ψ)))
      = tensorHigh (m + 1) 1 (xAncOut (ω (outs.length + 1)))
          ((rotOf (xTheta (tTheta neg (k + 2)) (ω outs.length))
            (axisMat (m + 1) P)).mulVec (tensorHigh m 1 0 ψ)) :=
    zflag_lift (m + 1) m (by omega) _ _
      (zflag_rot (m + 1) m _ P hbelow (tensorHigh m 1 0 ψ) (zflag_base m ψ))
  rw [← hlen,
      cascTail_denote neg P hs hkk m hw (k + 1) (m + 2) skel hskel (by omega) _ hΦ' ω
        (extendTrace ω outs 2) outs.length (by omega),
      extendTrace_two_self, hlen]
  show _ = (xScal (tTheta neg (k + 2)) (ω outs.length) (ω (outs.length + 1))
        * tailScal neg ω (k + 1) (outs.length + 2) (ω outs.length))
      • stateOver skel
          (tailOut neg ω (k + 1) (outs.length + 2) (ω outs.length)) (m + 2)
          (tensorHigh (m + 1) 1 (xAncOut (ω (outs.length + 1)))
            (tensorHigh m 1 0 ((rotOf (tTheta neg (k + 2)) (axisMat m P)).mulVec ψ)))
  rw [rotOf_mulVec_tensorHigh (m + 1) _ P hs hw1, Matrix.mulVec_mulVec,
      rotOf_mul_same (axisMat_mul_self (m + 1) P), smul_smul,
      rotOf_mulVec_tensorHigh m _ P hs hw]
  cases ho₁ : ω outs.length
  · simp only [Bool.false_eq_true, ite_false, xTheta]
    rw [show (0 : ℝ) + tTheta neg (k + 2) = tTheta neg (k + 2) from by ring]
  · simp only [ite_true, xTheta]
    rw [show tTheta neg (k + 1) + -tTheta neg (k + 2) = tTheta neg (k + 2) from by
          rw [← tTheta_double neg k]; ring]

/-- **`lowerRotN` is exact at every depth `≥ 4`.**  On each outcome branch the emitted
`PPMProg`, run on `ψ ⊗ |0⟩_flag ⊗ (the `e−2` magic states)`, equals an explicit branch scalar
times the extended rotation's own matrix semantics `RotN.denote` (`FormalRV/Descent/RotN.lean`)
applied to the data, tensored with the collapsed ancillas.  No approximation, no synthesis
contract, no `native_decide`.

Together with `lowerRotN_ofRot` (depth `≤ 3` is the old `lowerRot`, syntactically) this makes
`lowerRotN` a total, exact, conservative extension of the repo's lowering to the whole
depth-parametric angle IR.

The `e − 3` deeper magic states are a named distillation obligation (`deepMagicDepths`);
this theorem assumes them present, exactly as the existing T-block theorem assumes `|T⟩`. -/
theorem lowerRotN_denote_deep (neg : Bool) (P : PauliProduct)
    (hs : sortedStrict P = true)
    (hkk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (k m : Nat) (hw : PauliProduct.width P ≤ m)
    (ψ : Fin (2 ^ m) → ℂ) (ω : Nat → Bool) (outs : List Bool) :
    (progDenote (ampsWidth m (0 :: tAmps neg (k + 2))) ω outs
        (lowerRotN m outs.length ⟨neg, ⟨k + 4⟩, P⟩)).mulVec
      (stateOver (0 :: tAmps neg (k + 2)) (0 :: tAmps neg (k + 2)) m ψ)
    = tailScal neg ω (k + 2) outs.length true
        • stateOver (0 :: tAmps neg (k + 2))
            (0 :: tailOut neg ω (k + 2) outs.length true) m
            ((RotN.denote m ⟨neg, ⟨k + 4⟩, P⟩).mulVec ψ) :=
  lowerRotN_denote_deep_of_length neg P hs hkk k m hw ψ ω outs (0 :: tAmps neg (k + 2))
    (congrArg Nat.succ (tAmps_length neg (k + 2)))

/-! ## §10. Non-vacuity: the depth-4 instance is a real, new object.

A joint witness that the deepest band actually exercised above is (a) genuinely outside the
existing four-angle IR, so this is not a re-derivation of `lowerRot`, and (b) a well-formed
program with the expected honest resource readouts. -/

/-- **Joint non-degenerate witness** at the first inexpressible depth: `π/16` is denoted
exactly by `lowerRotN`, is not the value of any `RAngle`, and the emitted program is
well-formed with `2 · (e−2) = 4` slots, one T state and one deeper magic state. -/
theorem lowerRotN_depth_four_witness :
    (∀ a : RAngle, a.val ≠ (⟨4⟩ : RAngleN).val) ∧
    PPMProg.wf (lowerRotN 1 0 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN)) = true ∧
    PPMProg.cwidth (lowerRotN 1 0 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN)) = 4 ∧
    countMagicT (lowerRotN 1 0 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN)) = 1 ∧
    deepMagicDepths 4 = [4] ∧
    rotAncN (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN) = 3 := by
  refine ⟨fun a => RAngleN_not_representable (by decide) a, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The extension is strict as a lowering, not merely as an angle alphabet: at depth `4` the
emitted program is not in the image of `lowerRot` at all — it binds four outcome slots, while
every `lowerRot` block binds at most two. -/
theorem lowerRotN_strictly_extends :
    PPMProg.cwidth (lowerRotN 1 0 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN)) = 4 ∧
    (∀ (r : Rot) (a c : Nat), PPMProg.cwidth (lowerRot a c r) ≤ 2) := by
  refine ⟨by decide, fun r a c => ?_⟩
  obtain ⟨neg, ang, axis⟩ := r
  rw [lowerRot_cwidth]
  cases ang <;> simp [rotSlots]

/-- **The deep theorem's hypotheses are jointly satisfiable.**  An explicit `π/16` instance on
one data wire — so `lowerRotN_denote_deep` is not an implication out of a contradiction. -/
theorem lowerRotN_denote_deep_instance (ω : Nat → Bool) (ψ : Fin (2 ^ 1) → ℂ) :
    (progDenote (ampsWidth 1 (0 :: tAmps false 2)) ω []
        (lowerRotN 1 0 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN))).mulVec
      (stateOver (0 :: tAmps false 2) (0 :: tAmps false 2) 1 ψ)
    = tailScal false ω 2 0 true
        • stateOver (0 :: tAmps false 2) (0 :: tailOut false ω 2 0 true) 1
            ((RotN.denote 1 (⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN)).mulVec ψ) :=
  lowerRotN_denote_deep false [⟨0, PKind.z⟩] rfl (by decide) 0 1 (by decide) ψ ω []

/-! ## §11. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_ofRot
#verify_clean FormalRV.Descent.LowerRotN.rotAncN_ofRot
#verify_clean FormalRV.Descent.LowerRotN.rotSlotsN_ofRot
#verify_clean FormalRV.Descent.LowerRotN.joint_sorted
#verify_clean FormalRV.Descent.LowerRotN.joint_width
#verify_clean FormalRV.Descent.LowerRotN.condBlock_low
#verify_clean FormalRV.Descent.LowerRotN.headBlock_low
#verify_clean FormalRV.Descent.LowerRotN.condTail_low
#verify_clean FormalRV.Descent.LowerRotN.headBlock_cwidth
#verify_clean FormalRV.Descent.LowerRotN.condBlock_cwidth
#verify_clean FormalRV.Descent.LowerRotN.condTail_cwidth
#verify_clean FormalRV.Descent.LowerRotN.cascTail_cwidth
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_cwidth
#verify_clean FormalRV.Descent.LowerRotN.cascTail_magicT
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_magicT
#verify_clean FormalRV.Descent.LowerRotN.headBlock_wf
#verify_clean FormalRV.Descent.LowerRotN.condBlock_wf
#verify_clean FormalRV.Descent.LowerRotN.condTail_wf
#verify_clean FormalRV.Descent.LowerRotN.cascTail_wf
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_wf
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_wf_zero
#verify_clean FormalRV.Descent.LowerRotN.xBlock_branch_00
#verify_clean FormalRV.Descent.LowerRotN.xBlock_branch_01
#verify_clean FormalRV.Descent.LowerRotN.xBlock_branch_10
#verify_clean FormalRV.Descent.LowerRotN.xBlock_branch_11
#verify_clean FormalRV.Descent.LowerRotN.headBlock_denote
#verify_clean FormalRV.Descent.LowerRotN.zflag_lift
#verify_clean FormalRV.Descent.LowerRotN.zflag_base
#verify_clean FormalRV.Descent.LowerRotN.projHalf_eigen
#verify_clean FormalRV.Descent.LowerRotN.extendTrace_two
#verify_clean FormalRV.Descent.LowerRotN.extendTrace_two_self
#verify_clean FormalRV.Descent.LowerRotN.extendTrace_two_lt
#verify_clean FormalRV.Descent.LowerRotN.condBlock_progDenote_run
#verify_clean FormalRV.Descent.LowerRotN.condBlock_denote_skip
#verify_clean FormalRV.Descent.LowerRotN.condTail_progDenote_run
#verify_clean FormalRV.Descent.LowerRotN.condTail_denote_skip
#verify_clean FormalRV.Descent.LowerRotN.tTheta_double
#verify_clean FormalRV.Descent.LowerRotN.tTheta_one_eq
#verify_clean FormalRV.Descent.LowerRotN.tAmps_one_eq
#verify_clean FormalRV.Descent.LowerRotN.tAmps_length
#verify_clean FormalRV.Descent.LowerRotN.tScal_eq
#verify_clean FormalRV.Descent.LowerRotN.tAnc_eq
#verify_clean FormalRV.Descent.LowerRotN.axisMat_comm_flag
#verify_clean FormalRV.Descent.LowerRotN.comm_rotOf
#verify_clean FormalRV.Descent.LowerRotN.zflag_rot
#verify_clean FormalRV.Descent.LowerRotN.condTail_denote
#verify_clean FormalRV.Descent.LowerRotN.cascTail_denote
#verify_clean FormalRV.Descent.LowerRotN.RotN_denote_deep
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_denote_deep_of_length
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_denote_deep
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_denote_deep_instance
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_depth_four_witness
#verify_clean FormalRV.Descent.LowerRotN.lowerRotN_strictly_extends

end FormalRV.Descent.LowerRotN
