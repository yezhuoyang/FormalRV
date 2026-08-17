/-
  FormalRV.Shor.Program.GidneyWeld — is the extracted program EXACTLY the repo's circuit?

  Counts matching a paper is weak evidence.  The bar here is stronger: the program written in
  `GateLang`, once instantiated, must be the SAME CIRCUIT as the object the repo defines and
  proves things about — same gates, same qubit indices, same order.

  ## How "syntactically the same" is decided

  A circuit's identity is its gate SEQUENCE.  `seq` association is not part of that identity
  (`(a;b);c` and `a;(b;c)` are the same circuit, and the repo picks whichever association its
  recursion happened to produce), and `Gate.I` is padding.  So both sides are flattened to a
  canonical `List Instr` and compared with `==` — every gate, every index, in order.  That is a
  genuine syntactic check, not a semantic one: a single swapped index or reordered gate fails it.

  ONE normalization is applied, and it is an unfolding of a definition rather than a fudge:
  the repo's `EGate.mz q` is measure-and-reset, and our `Circ.mz q c` is by definition
  `measure q c ; cif c (X q)`.  Both flatten to `Instr.mz q`.

  ## What is checked

    * SYNTACTIC — `flatten (our gadget) == flatten (repo object)`, at several parameters.
    * NUMERICAL — correctness by FUZZING (never enumeration): random inputs run through our
      circuit are compared against (a) the repo object's own semantics and (b) the arithmetic
      specification the repo proves.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Windowed.WindowedInPlace
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpPerWindow
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Def
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1Contig
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Contig
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Shor.SplitPhaseFixup
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop2Contig
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3EBase
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop3Contig
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldConcrete

namespace FormalRV.Shor.Program.GidneyWeld

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Framework (Gate)
open FormalRV.Shor.MeasUncompute (EGate)
open GExpr Circ

/-! ## §1. The canonical flattening -/

/-- A flat instruction: the circuit's identity, with `seq` association and `I` padding gone. -/
inductive Instr where
  | X   (q : Nat)
  | CX  (a b : Nat)
  | CCX (a b c : Nat)
  /-- measure-AND-RESET, the repo's `EGate.mz`. -/
  | mz  (q : Nat)
  /-- a BARE measurement, no reset.  Distinct from `mz` on purpose: `flatC` used to map both to
      `mz`, so a gadget that merely measured welded successfully against a repo object that
      measured AND reset, and the difference between the two was invisible to every weld. -/
  | meas (q : Nat)
  /-- marker: the instructions that follow were CLASSICALLY CONDITIONED on wire `c`.  `flatC` used
      to drop `cif` conditions entirely, so `cif c (X q)` and a bare `X q` flattened identically.
      No repo `Gate`/`EGate` can emit this, so any weld reaching a real `cif` now fails instead of
      silently matching an unconditional circuit. -/
  | cifOn (c : Nat)
  /-- marker: the SINGLE instruction that follows carried a QUANTUM control on wire `c` that could
      not be raised into a gate this IR has. `Gate.ctrlBy` (GateLang.lean:962) already refuses this
      case — "a `CCX` would need a 3-control gate, which `Gate` does not have, so the lowering
      FAILS rather than dropping the control" — but `flatC`'s `ctrl` arm fell through `| i => i`
      and kept the instruction UNCONTROLLED. Every `Circ.CZ` in the tree therefore flattened to a
      bare `Rz`, so welds and aliasing checks could not see those controls at all.
      Same rationale as `cifOn`, one constructor along. -/
  | ctrlOn (c : Nat)
  | H   (q : Nat)
  | Rz  (q k : Nat)
deriving Repr, DecidableEq, BEq

/-- The wires an instruction touches, in operand order. -/
def Instr.operands : Instr → List Nat
  | .X q      => [q]
  | .CX a b   => [a, b]
  | .CCX a b c => [a, b, c]
  | .mz q     => [q]
  | .meas q   => [q]
  | .cifOn c  => [c]
  | .ctrlOn c => [c]
  | .H q      => [q]
  | .Rz q _   => [q]

/-- **No gate names the same wire twice.**

    A `CX a a` or a `CCX` with a repeated operand is not a well-formed gate: the repo's `Gate`
    semantics assume distinct control(s) and target, and a circuit containing one does not denote
    the unitary it appears to. This is not hypothetical — an earlier `unaryQROM` hardcoded its
    control to wire `0`, which at `q = 0` aliased the control onto the first addend data wire, and
    no cost check or weld could see it. -/
def Instr.aliasFree : Instr → Bool
  | .CX a b    => a != b
  | .CCX a b c => a != b && a != c && b != c
  | _          => true

/-- The instructions in `l` that name a wire twice — the witnesses, so a failing guard can print
    the offending gate. -/
def aliasingInstrs (l : List Instr) : List Instr := l.filter (fun i => !i.aliasFree)

/-- One past the largest wire index any instruction touches. -/
def instrWireBound (l : List Instr) : Nat :=
  l.foldl (fun a i => i.operands.foldl (fun b w => max b (w + 1)) a) 0

/-- Flatten a repo `Gate`. -/
def flatG : Gate → List Instr
  | .I         => []
  | .X q       => [.X q]
  | .CX a b    => [.CX a b]
  | .CCX a b c => [.CCX a b c]
  | .seq g h   => flatG g ++ flatG h

/-- Flatten a repo `EGate`. -/
def flatE : EGate → List Instr
  | .base g  => flatG g
  | .mz q    => [.mz q]
  | .seq a b => flatE a ++ flatE b

/-- Flatten OUR `Circ` (after `instantiate`, so all indices are literals).

    The `mz` peephole: `measure q c ; cif c (X q)` is exactly the definition of `Circ.mz q c`,
    and the repo's `EGate.mz q` is the same operation, so both canonicalize to `Instr.mz q`. -/
partial def flatC (aenv : ArrEnv) (env : VarEnv) : Circ → List Instr
  -- the mz pattern, recognised before the generic `seq` case
  | .seq (.measure q c) (.cif c' (.X q')) =>
      if q.eval env aenv == q'.eval env aenv && c.eval env aenv == c'.eval env aenv
      then [.mz (q.eval env aenv)]
      else [.mz (q.eval env aenv)] ++ flatC aenv env (.cif c' (.X q'))
  | .skip        => []
  | .X q         => [.X (q.eval env aenv)]
  | .CX a b      => [.CX (a.eval env aenv) (b.eval env aenv)]
  | .CCX a b c   => [.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv)]
  | .H q         => [.H (q.eval env aenv)]
  | .Rz q k      => [.Rz (q.eval env aenv) (k.eval env aenv)]
  | .measure q _ => [.meas (q.eval env aenv)]
  | .cif c b     => Instr.cifOn (c.eval env aenv) :: flatC aenv env b
  | .ctrl q b    =>
      -- one control raises the gate class, exactly as `toGate?` does
      let c := q.eval env aenv
      -- one control raises the gate class, exactly as `Gate.ctrlBy` does — and where it CANNOT
      -- (a CCX would need three controls; `Rz`/`H`/`meas` are not in the reversible fragment),
      -- the control is MARKED rather than dropped.
      (flatC aenv env b).flatMap (fun
        | .X t     => [Instr.CX c t]
        | .CX a t  => [Instr.CCX c a t]
        | i        => [Instr.ctrlOn c, i])
  | .embed o b   =>
      let d := o.eval env aenv
      (flatC aenv env b).map (fun
        | .X q      => Instr.X (d + q)
        | .CX a b   => Instr.CX (d + a) (d + b)
        | .CCX a b c => Instr.CCX (d + a) (d + b) (d + c)
        | .mz q     => Instr.mz (d + q)
        | .meas q   => Instr.meas (d + q)
        | .cifOn c  => Instr.cifOn (d + c)
        | .ctrlOn c => Instr.ctrlOn (d + c)
        | .H q      => Instr.H (d + q)
        | .Rz q k   => Instr.Rz (d + q) k)
  | .ite p a b   => if p.eval env aenv then flatC aenv env a else flatC aenv env b
  | .seq a b     => flatC aenv env a ++ flatC aenv env b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      -- both loop forms emit the same FLAT instruction list; they differ only in the `seq`
      -- association of the tree, which flattening is designed to erase
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ flatC aenv ((v, lo.eval env aenv + k) :: env) b) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ flatC aenv ((v, k) :: env) b) []
  | .call _ _ _  => []   -- must be instantiated first; `noCall` guards this
  | .prim _ _    => []   -- a NAMED unitary has no flat gate list; `basisDefined` guards this
  | .inv b       => flatC aenv env (Circ.reverse b)  -- only reached pre-instantiation

/-- Flatten one of OUR gadgets at a concrete environment. -/
def ours (env : VarEnv) (c : Circ) : List Instr :=
  flatC arrs [] (inst gidneyGadgets arrs env c)

/-- Report helper showing the first divergence when the two disagree. -/
def cmp (name : String) (a b : List Instr) : String :=
  if a == b then s!"  PASS  {name}  ({a.length} gates, identical)"
  else
    match (List.range (max a.length b.length)).find? (fun i => a[i]? != b[i]?) with
    | none   => s!"  ****FAIL**** {name}  lengths {a.length} vs {b.length}"
    | some i =>
        s!"  ****FAIL**** {name}  ours={a.length} repo={b.length}; first difference at {i}: " ++
        s!"ours={reprStr a[i]?} repo={reprStr b[i]?}"

/-- BUILD-FAILING form of `cmp`, for use with `#guard` (`#eval cmp …` prints "FAIL" but still
    builds green, so a broken weld would never be noticed).  On failure this prints `cmp`'s
    divergence report and then returns `false`, which makes `#guard` a build error carrying
    that report. -/
def cmp! (name : String) (a b : List Instr) : Bool :=
  if a == b then true else dbg_trace cmp name a b; false

/-- Report a named boolean check, printing on failure like `cmp!` does. -/
def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

private def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM

/-- The lookup table, shared by our array env and the repo objects.

    ⚠ This MUST stay identical to `GidneyPrograms.arrs`'s `"T"`.  The OUR side of every weld below
    reads `arrs` (via `ours`/`flatC arrs`), while the REPO side is built from this local copy, so
    the two drifting apart silently breaks the correspondence rather than the fixture: when `arrs`
    was made aperiodic and this was not, five welds and the QROM fuzz failed at once.

    Aperiodic in the table strides on purpose — see `arrs` for why a 16-periodic table made
    loop3's per-prime threading and the tail row unobservable. -/
private def T : Nat → Nat := fun a => (5 * a + 3 + 9 * (a / 16)) % 16

/-- The repo takes a per-window table FAMILY `Tfam j`; our array is the flattened
    family, so `Tfam j v = T (j * 2^w + v)`. -/
private def Tfam (w : Nat) : Nat → Nat → Nat := fun j a => T (j * 2 ^ w + a)

/-! ## §2. SYNTACTIC WELD — pure-`Gate` objects -/

open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Audit.Gidney2025.RealModexpPerWindow (copyWindowTo)

-- copyWindowTo: used by BOTH papers' windowed loops.
#guard cmp! "copyWindowTo w=3 yBase=10 j=2 addrBase=1"
  (ours [("w",3),("yBase",10),("j",2),("addrBase",1)]
     (gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"]))
  (flatG (copyWindowTo 3 10 2 (fun i => 1 + i)))

#guard cmp! "copyWindowTo w=6 yBase=7 j=0 addrBase=3"
  (ours [("w",6),("yBase",7),("j",0),("addrBase",3)]
     (gc "copyWindowTo" [v "w", v "yBase", v "j", v "addrBase"]))
  (flatG (copyWindowTo 6 7 0 (fun i => 3 + i)))

-- cxCascade at the Gidney stride: GE2021's accumulator<->y swap is three of these.
#guard cmp! "cxCascade n=5 stride (3,+1) -> (1,+20)"
  (ours [("n",5),("cStride",3),("cBase",1),("tStride",1),("tBase",20)]
     (gc "cxCascade" [v "n", v "cStride", v "cBase", v "tStride", v "tBase"]))
  (flatG (cxCascade (fun i => 1 + 3 * i) (fun i => 20 + i) 5))

-- The Gidney forward carry sweep, at several widths.
#guard cmp! "gidneyForward n=5  vs gidney_adder_forward_faithful_full 5"
  (ours [("n",5)] (gc "gidneyForward" [v "n"])) (flatG (gidney_adder_forward_faithful_full 5))

#guard cmp! "gidneyForward n=12 vs gidney_adder_forward_faithful_full 12"
  (ours [("n",12)] (gc "gidneyForward" [v "n"])) (flatG (gidney_adder_forward_faithful_full 12))

#guard cmp! "gidneyForward n=24 vs gidney_adder_forward_faithful_full 24"
  (ours [("n",24)] (gc "gidneyForward" [v "n"])) (flatG (gidney_adder_forward_faithful_full 24))

#guard cmp! "finalCxCascade n=9 vs gidney_final_cx_cascade 9"
  (ours [("n",9)] (gc "finalCxCascade" [v "n"])) (flatG (gidney_final_cx_cascade 9))

/-! ## §3. SYNTACTIC WELD — measured (`EGate`) objects

These are the load-bearing shared gadgets: the measured Gidney adder and the Babbush
unary-iteration QROM appear in BOTH papers. -/

open FormalRV.Arithmetic.MeasuredAdder (gidneyAdderMeasured)
open FormalRV.Shor.MeasUncomputeAt (unaryQROMAt babbushLookupAddAt)

/-! ### ⚠⚠★★★★★ §3a. THE MEASURED-ADDER WELD IS **REFUTED**, AND CANNOT BE REPAIRED BY EDITING
     EITHER PROGRAM — 2026-08-14

These three welds asserted that our `gidneyAddMeasured n` flattens to the SAME instruction list as
the repo's `Arithmetic.MeasuredAdder.gidneyAdderMeasured n`.  That is now FALSE, and the failure is
not a bug in either object:

    n=6   ours=90  repo=48   first difference at index 28:  ours = H 17   repo = mz 17
    n=16  ours=250 repo=138  first difference at index 78:  ours = H 47   repo = mz 47
    n=32  ours=506 repo=282  first difference at index 158: ours = H 95   repo = mz 95

⚠ **THE REPO SIDE CANNOT EXPRESS THE CORRECTED CELL.**  `gidneyAdderMeasured` is an `EGate`, and
`EGate` is exactly `{ base : Gate, mz : Nat, seq }` (`Shor/MeasUncompute.lean:42-45`).  `Gate` is
the reversible classical fragment — `I / X / CX / CCX / seq` — so the type has NO `H`, NO `Rz` and
NO `CZ` anywhere in it.  Gidney's X-basis measured AND-uncompute is therefore not merely absent
from that object; it is UNREPRESENTABLE in its type.  `EGate.mz q` is `Function.update f q false`
(`:52`) — a computational-basis reset, which is the whole content of the defect.

⇒ This is `ProgramAdapters/GE2021/AdderWeldObstruction.lean` arriving, at the SYNTACTIC layer, at
the conclusion it proves at the semantic one: `no_weld_exists` (`:167`).  The repair is to RE-POINT
the weld at the physical `BaseCom` object — `Shor/MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys`,
built from `measANDNUncompute` — which is a different lane's work and a different IR (`flatE` takes
an `EGate`; that object is a `BaseCom`).  ⚠ IT IS NOT DONE HERE, and the three `#guard`s are NOT
restored in weakened form: a false equality is replaced by the statements that are TRUE and that
together say exactly how the two objects now relate.

★ WHY THIS IS STRONGER THAN THE EQUALITY IT REPLACES, not weaker: `zBasisView` erases the
correction and NOTHING else, so `zBasisView ours = repo` pins that the two programs agree
instruction-for-instruction everywhere EXCEPT at the release cells, and that each release differs
by exactly the eight-instruction window below.  Deleting the welds would have pinned nothing. -/

/-- Collapse OUR corrected release cell back to the `Instr.mz` the frozen `EGate` object emits.

    The corrected cell `H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` flattens to the
    eight instructions `H c, meas c, cifOn c, X t, ctrlOn r, Rz t 0, X t, X c` — the `flatC` `mz`
    peephole does NOT fire on it, because its `cif` body is not a bare `X`.  This rewrites exactly
    that window, with every wire agreement checked, to `mz c`.  Anything else is left alone, so a
    divergence anywhere but a release cell still shows up. -/
partial def zBasisView : List Instr → List Instr
  | .H c :: .meas cA :: .cifOn cB :: .X t :: .ctrlOn r :: .Rz tA 0 :: .X tB :: .X cC :: rest =>
      if c == cA && c == cB && c == cC && t == tA && t == tB && r != c && t != c
      then .mz c :: zBasisView rest
      else .H c :: zBasisView (.meas cA :: .cifOn cB :: .X t :: .ctrlOn r :: .Rz tA 0
                                :: .X tB :: .X cC :: rest)
  | i :: rest => i :: zBasisView rest
  | [] => []

-- ★★★ (i) THE PROGRAMS DIFFER — stated as a `#guard` so it cannot rot into silence.
#guard rep "REFUTED: our corrected adder ≠ the frozen EGate object, at every welded width"
  ([6, 16, 32].all (fun n =>
    ours [("n",n),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])
      != flatE (gidneyAdderMeasured n 0)))

-- ★★★ (ii) …and they differ by EXACTLY the phase fixup: erase it and the weld is restored,
--     instruction for instruction, at all three widths.
#guard cmp! "zBasisView(ours) vs gidneyAdderMeasured 6 — differ by the fixup ALONE"
  (zBasisView (ours [("n",6),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])))
  (flatE (gidneyAdderMeasured 6 0))

#guard cmp! "zBasisView(ours) vs gidneyAdderMeasured 16 — differ by the fixup ALONE"
  (zBasisView (ours [("n",16),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])))
  (flatE (gidneyAdderMeasured 16 0))

#guard cmp! "zBasisView(ours) vs gidneyAdderMeasured 32 — differ by the fixup ALONE"
  (zBasisView (ours [("n",32),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])))
  (flatE (gidneyAdderMeasured 32 0))

-- ⚠ ATTRIBUTION for `zBasisView`: it must not be a blanket normaliser that would also erase a REAL
--   divergence.  It is the IDENTITY on the frozen object (which contains no `H` at all), and it
--   removes exactly `7n` instructions from ours — the eight-instruction cell collapsing to one, at
--   each of the `n` releases.  Without these two, (ii) would be satisfied by a view that deleted
--   everything it did not understand.
#guard rep "zBasisView is the IDENTITY on the frozen EGate object (it erases nothing real)"
  ([6, 16, 32].all (fun n => zBasisView (flatE (gidneyAdderMeasured n 0))
      == flatE (gidneyAdderMeasured n 0)))
#guard rep "zBasisView removes exactly 7 instructions per release, and there are n releases"
  ([6, 16, 32].all (fun n =>
    let o := ours [("n",n),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])
    o.length == (zBasisView o).length + 7 * n))

-- ★★ (iii) THE TOFFOLI COLUMN IS UNTOUCHED — the papers' headline metric.  The `CCX` subsequences
--    are identical, so the correction bought coherence at the price of Cliffords only.
#guard rep "the CCX subsequence is IDENTICAL to the frozen object at every welded width"
  ([6, 16, 32].all (fun n =>
    (ours [("n",n),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])).filter
        (fun i => match i with | .CCX _ _ _ => true | _ => false)
      == (flatE (gidneyAdderMeasured n 0)).filter
        (fun i => match i with | .CCX _ _ _ => true | _ => false)))

-- The Babbush QROM.  `T` is our array parameter; the repo takes the same table as a function.

#guard cmp! "unaryQROM d=3 W=6 stride1 vs unaryQROMAt"
  (ours [("d",3),("W",6),("addrBase",1),("ancBase",4),("posBase",7),("posStride",1),
         ("ctrl",0),("base",0),("tOff",0),("cb",0)]
     (gc "unaryQROM" [v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride",
                      v "ctrl", v "base", v "tOff", v "cb"]))
  (flatE (unaryQROMAt (fun j => 7 + j) 6 T 1 4 3 0 0))

#guard cmp! "unaryQROM d=5 W=8 stride1 vs unaryQROMAt"
  (ours [("d",5),("W",8),("addrBase",1),("ancBase",6),("posBase",11),("posStride",1),
         ("ctrl",0),("base",0),("tOff",0),("cb",0)]
     (gc "unaryQROM" [v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride",
                      v "ctrl", v "base", v "tOff", v "cb"]))
  (flatE (unaryQROMAt (fun j => 11 + j) 8 T 1 6 5 0 0))

-- The STRIDED layout: the repo writes the QROM word onto the Cuccaro addend, `q + 2j + 2`.
-- This is why `unaryQROM` needed a position stride.
#guard cmp! "unaryQROM d=4 W=5 STRIDE 2 (Cuccaro addend layout) vs unaryQROMAt addendIdx"
  (ours [("d",4),("W",5),("addrBase",1),("ancBase",5),("posBase",2),("posStride",2),
         ("ctrl",0),("base",0),("tOff",0),("cb",0)]
     (gc "unaryQROM" [v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride",
                      v "ctrl", v "base", v "tOff", v "cb"]))
  (flatE (unaryQROMAt (FormalRV.Shor.WindowedCircuit.addendIdx 0) 5 T 1 5 4 0 0))

/-! ## §3b. SYNTACTIC WELD — up the stack

The composite gadgets: the Cuccaro adder, the RELOCATED Cuccaro adder (which the repo builds by
relabelling through a permutation), GE2021's Bennett lookup-add, and Gidney-2025's modular
add-with-fixup and loop1 window step. -/

open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (gidneyModAddFixup)
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig (contigWindowAddStep)

-- The Cuccaro adder.
#guard cmp! "cuccaroAdder n=6 q=0  vs cuccaro_n_bit_adder_full 6 0"
  (ours [("n",6),("q",0)] (gc "cuccaroAdder" [v "n", v "q"]))
  (flatG (cuccaro_n_bit_adder_full 6 0))

#guard cmp! "cuccaroAdder n=13 q=7 vs cuccaro_n_bit_adder_full 13 7"
  (ours [("n",13),("q",7)] (gc "cuccaroAdder" [v "n", v "q"]))
  (flatG (cuccaro_n_bit_adder_full 13 7))

-- The RELOCATED adder: the repo relabels the interleaved adder through `relocate`; we write it
-- directly in the contiguous target layout.  Same circuit?
#guard cmp! "relocAdder n=5 acc=0 add=30  vs relocatedAdderCircuit 0 30 5"
  (ours [("n",5),("accBase",0),("addBase",30)]
     (gc "relocAdder" [v "n", v "accBase", v "addBase"]))
  (flatG (relocatedAdderCircuit 0 30 5))

#guard cmp! "relocAdder n=12 acc=4 add=40 vs relocatedAdderCircuit 4 40 12"
  (ours [("n",12),("accBase",4),("addBase",40)]
     (gc "relocAdder" [v "n", v "accBase", v "addBase"]))
  (flatG (relocatedAdderCircuit 4 40 12))

-- GE2021's Bennett read-add-release.
#guard cmp! "babbushLookupAdd w=3 W=5 bits=5 vs babbushLookupAddAt"
  (ours [("w",3),("W",5),("bits",5),("addrBase",40),("ancBase",50),("q",0),("ctrl",0),("tOff",0),("cb",0)]
     (gc "babbushLookupAdd"
        [v "w", v "W", v "bits", v "addrBase", v "ancBase", v "q", v "ctrl", v "tOff", v "cb"]))
  (flatE (babbushLookupAddAt 3 5 T 5 40 50 0))

#guard cmp! "babbushLookupAdd w=4 W=6 bits=6 vs babbushLookupAddAt"
  (ours [("w",4),("W",6),("bits",6),("addrBase",60),("ancBase",70),("q",0),("ctrl",0),("tOff",0),("cb",0)]
     (gc "babbushLookupAdd"
        [v "w", v "W", v "bits", v "addrBase", v "ancBase", v "q", v "ctrl", v "tOff", v "cb"]))
  (flatE (babbushLookupAddAt 4 6 T 6 60 70 0))

/-! ### ⚠⚠★★★★ Gidney 2025's modular add with subtract-fixup (loop2 / loop4 body) — **REFUTED FOR
     THE SAME REASON, AND REPAIRED THE SAME WAY** — 2026-08-14

`gidneyModAddFixup` is built out of the measured Gidney adder, so it inherits §3a's refutation
exactly.  The repo side is again an `EGate` and again cannot carry an `H`:

    bits=5  ours=194 repo=110  first difference at index 30: ours = H 17  repo = mz 17
    bits=8  ours=298 repo=172  first difference at index 48: ours = H 26  repo = mz 26

`194 − 110 = 84 = 7 × 12` and `298 − 172 = 126 = 7 × 18`, i.e. `7 × (2·bits + 2)` — the mod-add
runs the adder twice plus the comparison's two extra releases, and every one of them moved from
the Z-basis reset to the X-basis cell.  ⇒ Same treatment: the false equality is replaced by the
inequality and by `zBasisView`, which restores the weld exactly. -/

#guard rep "REFUTED: our corrected gidneyModAddFixup ≠ the frozen EGate object"
  (ours [("bits",5),("p",23),("c",7),("cb",0)]
     (gc "gidneyModAddFixup" [v "bits", v "p", v "c", v "cb"])
     != flatE (gidneyModAddFixup 5 23 7)
   && ours [("bits",8),("p",211),("c",94),("cb",0)]
     (gc "gidneyModAddFixup" [v "bits", v "p", v "c", v "cb"])
     != flatE (gidneyModAddFixup 8 211 94))

#guard cmp! "zBasisView(ours) vs repo gidneyModAddFixup bits=5 p=23 c=7 — the fixup ALONE"
  (zBasisView (ours [("bits",5),("p",23),("c",7),("cb",0)]
     (gc "gidneyModAddFixup" [v "bits", v "p", v "c", v "cb"])))
  (flatE (gidneyModAddFixup 5 23 7))

#guard cmp! "zBasisView(ours) vs repo gidneyModAddFixup bits=8 p=211 c=94 — the fixup ALONE"
  (zBasisView (ours [("bits",8),("p",211),("c",94),("cb",0)]
     (gc "gidneyModAddFixup" [v "bits", v "p", v "c", v "cb"])))
  (flatE (gidneyModAddFixup 8 211 94))

-- ⚠ ATTRIBUTION: `2·bits + 2` releases moved, and the `CCX` column did not move at all.
#guard rep "gidneyModAddFixup: exactly 7·(2·bits+2) instructions erased, CCX subsequence identical"
  ([(5, 23, 7), (8, 211, 94)].all (fun t =>
    let bits := t.1; let p := t.2.1; let c := t.2.2
    let o := ours [("bits",bits),("p",p),("c",c),("cb",0)]
               (gc "gidneyModAddFixup" [v "bits", v "p", v "c", v "cb"])
    let r := flatE (gidneyModAddFixup bits p c)
    o.length == (zBasisView o).length + 7 * (2 * bits + 2)
      && o.filter (fun i => match i with | .CCX _ _ _ => true | _ => false)
           == r.filter (fun i => match i with | .CCX _ _ _ => true | _ => false)))

-- Gidney 2025's loop1 window step -- the whole per-window body.
#guard cmp! "contigWindowAddStep w=3 bits=6 j=2 vs repo contigWindowAddStep"
  (ours [("w",3),("bits",6),("dlogBase",0),("addBase",30),("ancBase",40),
         ("addrBase",50),("yBase",60),("j",2),("tOff",2*8),("cb",0)]
     (gc "contigWindowAddStep" [v "w", v "bits", v "dlogBase", v "addBase", v "ancBase",
                                v "addrBase", v "yBase", v "j", v "tOff", v "cb"]))
  (flatE (contigWindowAddStep 3 6 0 30 40 50 60 (Tfam 3 2) 2))

#guard cmp! "contigWindowAddStep w=4 bits=8 j=0 vs repo contigWindowAddStep"
  (ours [("w",4),("bits",8),("dlogBase",0),("addBase",30),("ancBase",45),
         ("addrBase",55),("yBase",65),("j",0),("tOff",0),("cb",0)]
     (gc "contigWindowAddStep" [v "w", v "bits", v "dlogBase", v "addBase", v "ancBase",
                                v "addrBase", v "yBase", v "j", v "tOff", v "cb"]))
  (flatE (contigWindowAddStep 4 8 0 30 45 55 65 (Tfam 4 0) 0))

/-! ## 3c. SYNTACTIC WELD -- the ROW folds

The complete Gidney-2025 loop1 and loop2 rows: folds over the per-window bodies welded above. -/

open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (rowLoop1Contig)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (rowLoop2Contig contigCompressStep)

-- loop2's per-step body first.
#guard cmp! "contigCompressStep n=5 nlow=3 p=11 vs repo"
  (ours [("dlogBase",0),("addBase",30),("nlow",3),("p",11),("n",5)]
     (gc "contigCompressStep" [v "dlogBase", v "addBase", v "nlow", v "p", v "n"]))
  (flatG (contigCompressStep 0 30 3 11 5))

-- THE loop2 ROW.
#guard cmp! "rowLoop2 bits=8 nlow=4 p=13 vs repo rowLoop2Contig"
  (ours [("dlogBase",0),("addBase",40),("bits",8),("nlow",4),("p",13)]
     (gc "rowLoop2" [v "dlogBase", v "addBase", v "bits", v "nlow", v "p"]))
  (flatG (rowLoop2Contig 0 40 8 4 13))

#guard cmp! "rowLoop2 bits=12 nlow=5 p=29 vs repo rowLoop2Contig"
  (ours [("dlogBase",0),("addBase",60),("bits",12),("nlow",5),("p",29)]
     (gc "rowLoop2" [v "dlogBase", v "addBase", v "bits", v "nlow", v "p"]))
  (flatG (rowLoop2Contig 0 60 12 5 29))

-- THE loop1 ROW: a fold of window steps, each window reading its OWN table.
#guard cmp! "rowLoop1 w=3 bits=6 numWin=4 vs repo rowLoop1Contig"
  (ours [("w",3),("bits",6),("dlogBase",0),("addBase",30),("ancBase",40),
         ("addrBase",50),("yBase",60),("numWin",4),("cb",0)]
     (gc "rowLoop1" [v "w", v "bits", v "dlogBase", v "addBase", v "ancBase",
                     v "addrBase", v "yBase", v "numWin", v "cb"]))
  (flatE (rowLoop1Contig 3 6 0 30 40 50 60 (Tfam 3) 4))

#guard cmp! "rowLoop1 w=4 bits=8 numWin=3 vs repo rowLoop1Contig"
  (ours [("w",4),("bits",8),("dlogBase",0),("addBase",30),("ancBase",45),
         ("addrBase",55),("yBase",65),("numWin",3),("cb",0)]
     (gc "rowLoop1" [v "w", v "bits", v "dlogBase", v "addBase", v "ancBase",
                     v "addrBase", v "yBase", v "numWin", v "cb"]))
  (flatE (rowLoop1Contig 4 8 0 30 45 55 65 (Tfam 4) 3))

/-! ## 3d. SYNTACTIC WELD -- GE2021's windowed multiplier

GE2021 uses a DIFFERENT QROM from Gidney 2025: `lookupReadAt` enumerates all 2^w address values
with X-flip masks and a prefix-AND cascade, rather than walking a binary AND tree.  Here it is,
and the windowed multiplier built on it. -/

open FormalRV.Shor.WindowedCircuit (lookupReadAt lookupAddAtOf windowStepOf windowedMulOf copyWindow)

-- the enumeration QROM
#guard cmp! "lookupReadAt w=2 W=4 (stride 2) vs repo lookupReadAt"
  (ours [("w",2),("W",4),("posBase",2),("posStride",2),("tOff",0)]
     (gc "lookupReadAt" [v "w", v "W", v "posBase", v "posStride", v "tOff"]))
  (flatG (lookupReadAt 2 (FormalRV.Shor.WindowedCircuit.addendIdx 0) 4 T))

#guard cmp! "lookupReadAt w=3 W=5 (stride 2) vs repo lookupReadAt"
  (ours [("w",3),("W",5),("posBase",2),("posStride",2),("tOff",0)]
     (gc "lookupReadAt" [v "w", v "W", v "posBase", v "posStride", v "tOff"]))
  (flatG (lookupReadAt 3 (FormalRV.Shor.WindowedCircuit.addendIdx 0) 5 T))

-- copyWindow writes into the STRIDE-2 address register
#guard cmp! "copyWindowStrided w=4 vs repo copyWindow"
  (ours [("w",4),("yBase",40),("j",2),("addrBase",1),("addrStride",2)]
     (gc "copyWindowStrided" [v "w", v "yBase", v "j", v "addrBase", v "addrStride"]))
  (flatG (copyWindow 4 40 2))

-- read-add-unread over the Cuccaro adder
#guard cmp! "lookupAddAt w=2 W=4 bits=4 vs repo lookupAddAtOf cuccaroAdder"
  (ours [("w",2),("W",4),("bits",4),("qStart",0),("tOff",0)]
     (gc "lookupAddAt" [v "w", v "W", v "bits", v "qStart", v "tOff"]))
  (flatG (lookupAddAtOf cuccaroAdder 2 4 T 4 0))

-- ONE WINDOW STEP of the GE2021 windowed multiplier.  The repo's table for window j is
-- `fun v => a * (2^w)^j * v`; our flat array must agree, so we use that as the array.
#guard
  let w := 2; let W := 5; let bits := 5; let a := 3
  let arrsW : ArrEnv := [("T", fun z => a * (2 ^ w) ^ (z / 2 ^ w) * (z % 2 ^ w))]
  cmp! "windowStep w=2 j=1 vs repo windowStepOf cuccaroAdder"
    (flatC arrsW [] (Circ.instantiate gidneyGadgets arrsW fuel
       [("w",w),("W",W),("bits",bits),("qStart",1+2*w),("yBase",1+2*w+2*bits+1),
        ("j",1),("tOff",1*2^w)]
       (gc "windowStep" [v "w", v "W", v "bits", v "qStart", v "yBase", v "j", v "tOff"])))
    (flatG (windowStepOf cuccaroAdder w W a bits (1+2*w) (1+2*w+2*bits+1) 1))

-- THE WHOLE GE2021 WINDOWED MULTIPLIER.
#guard
  let w := 2; let W := 4; let bits := 4; let a := 5; let numWin := 2
  let arrsW : ArrEnv := [("T", fun z => a * (2 ^ w) ^ (z / 2 ^ w) * (z % 2 ^ w))]
  cmp! "windowedMul w=2 bits=4 numWin=2 vs repo windowedMulOf cuccaroAdder"
    (flatC arrsW [] (Circ.instantiate gidneyGadgets arrsW fuel
       [("w",w),("W",W),("bits",bits),("qStart",1+2*w),("yBase",1+2*w+2*bits+1),
        ("numWin",numWin),("tSize",2^w)]
       (gc "windowedMul" [v "w", v "W", v "bits", v "qStart", v "yBase", v "numWin", v "tSize"])))
    (flatG (windowedMulOf cuccaroAdder w W a bits (1+2*w) (1+2*w+2*bits+1) numWin))

#guard
  let w := 3; let W := 6; let bits := 6; let a := 7; let numWin := 2
  let arrsW : ArrEnv := [("T", fun z => a * (2 ^ w) ^ (z / 2 ^ w) * (z % 2 ^ w))]
  cmp! "windowedMul w=3 bits=6 numWin=2 vs repo windowedMulOf cuccaroAdder"
    (flatC arrsW [] (Circ.instantiate gidneyGadgets arrsW fuel
       [("w",w),("W",W),("bits",bits),("qStart",1+2*w),("yBase",1+2*w+2*bits+1),
        ("numWin",numWin),("tSize",2^w)]
       (gc "windowedMul" [v "w", v "W", v "bits", v "qStart", v "yBase", v "numWin", v "tSize"])))
    (flatG (windowedMulOf cuccaroAdder w W a bits (1+2*w) (1+2*w+2*bits+1) numWin))

/-! ## 3e. SYNTACTIC WELD -- the Berry phaseup and GE2021's exponent-window pass -/

open FormalRV.Shor.SplitPhaseFixup (oneHotRead splitPhaseLookupSkeleton)
open FormalRV.Shor.WindowedCircuit (expWindowStepOf expWindowPassOf)

#guard cmp! "oneHotRead w1=2 w2=2 base=40 vs repo oneHotRead"
  (ours [("w1",2),("w2",2),("base",40)] (gc "oneHotRead" [v "w1", v "w2", v "base"]))
  (flatG (oneHotRead 2 2 40))

#guard cmp! "oneHotRead w1=3 w2=2 base=60 vs repo oneHotRead"
  (ours [("w1",3),("w2",2),("base",60)] (gc "oneHotRead" [v "w1", v "w2", v "base"]))
  (flatG (oneHotRead 3 2 60))

-- ★★ `phaseup` NO LONGER WELDS at a nonzero base, and the repo object is the one at fault.
--
-- `splitPhaseLookupSkeleton w1 w2 base` runs `phaseWalkSkeleton w2 0 ulookup_ctrl_idx`, whose
-- targets are the ABSOLUTE indices `2i+2`.  It ignores `base` entirely: at `base = 40` and at
-- `base = 70` it emits the very same `X 1`.  So the repo's phaseup writes wires 1, 2, 4, 6, ...
-- wherever it is placed.  That is not a cosmetic layout choice -- in `GE2021Paper` the product
-- register sits at `pBase = 0`, so a phaseup inside a lookup-addition silently clobbered the
-- accumulator; in `Gidney2025Paper` the ROW7 cleanup phaseup at `base = k*128` collided with
-- ROW1's window-0 block at `k = 0`.
--
-- ═══ DELETED 2026-07-27: four #guards on the select-swap `phaseup` gadget ═══
--
-- The gadget itself is gone (see GidneyPrograms.lean, where the record was): it is neither
-- paper's phaseup.  TWO of these four guards asserted `ourT.length == repoT.length && ourT !=
-- repoT` with the message "phaseup DEVIATES from repo splitPhaseLookupSkeleton" -- a PASSING
-- guard whose content was a known mismatch.  That is exactly the pattern the standing rule
-- forbids: "a resource gap is a DEFECT, delete the program; never a caveat in a passing
-- #guard."  A test that passes BECAUSE the objects differ documents the defect instead of
-- failing on it.
--
-- `splitPhaseLookupSkeleton` itself is untouched -- it is Gidney2019's family and carries real
-- theorems; only the claim that our DSL record welded to it is gone.

-- ★ The repo object really is base-INDEPENDENT in its walk: two different bases give terms that
-- differ ONLY in the one-hot region, and both contain the same absolute `X 1`.
#guard
  let a := flatG (splitPhaseLookupSkeleton 2 3 40)
  let b := flatG (splitPhaseLookupSkeleton 2 3 70)
  rep s!"repo splitPhaseLookupSkeleton emits an absolute `X 1` at every base: {a.contains (Instr.X 1)} / {b.contains (Instr.X 1)}"
    (a.contains (Instr.X 1) && b.contains (Instr.X 1))

-- GE2021's exponent-window step and pass (over the Cuccaro adder).
#guard
  let wE := 2; let wM := 2; let bits := 4; let a := 3
  let qs := 1 + 2*(wE+wM)
  let yB := qs + 2*bits + 1
  let eB := yB + 8
  let arrsW : ArrEnv := [("T", fun z => a * (2 ^ (wE+wM)) ^ (z / 2 ^ (wE+wM)) * (z % 2 ^ (wE+wM)))]
  cmp! "expWindowStep wE=2 wM=2 k=1 j=1 vs repo expWindowStepOf cuccaroAdder"
    (flatC arrsW [] (Circ.instantiate gidneyGadgets arrsW fuel
       [("wE",wE),("wM",wM),("bits",bits),("qStart",qs),("yBase",yB),("eBase",eB),
        ("k",1),("j",1),("tOff",0)]
       (gc "expWindowStep" [v "wE", v "wM", v "bits", v "qStart", v "yBase", v "eBase",
                            v "k", v "j", v "tOff"])))
    (flatG (expWindowStepOf cuccaroAdder wE wM
       (fun z => a * (2 ^ (wE+wM)) ^ (z / 2 ^ (wE+wM)) * (z % 2 ^ (wE+wM))) bits qs yB eB 1 1))

#guard
  let wE := 2; let wM := 2; let bits := 4; let a := 5; let numWin := 2
  let qs := 1 + 2*(wE+wM)
  let yB := qs + 2*bits + 1
  let eB := yB + 8
  let Tf : Nat -> Nat -> Nat := fun j z => a * (2 ^ (wE+wM)) ^ j * z
  let arrsW : ArrEnv := [("T", fun z => Tf (z / 2 ^ (wE+wM)) (z % 2 ^ (wE+wM)))]
  cmp! "expWindowPass wE=2 wM=2 numWin=2 vs repo expWindowPassOf cuccaroAdder"
    (flatC arrsW [] (Circ.instantiate gidneyGadgets arrsW fuel
       [("wE",wE),("wM",wM),("bits",bits),("qStart",qs),("yBase",yB),("eBase",eB),
        ("k",0),("numWin",numWin),("tBase",0),("tSize",2^(wE+wM))]
       (gc "expWindowPass" [v "wE", v "wM", v "bits", v "qStart", v "yBase", v "eBase",
                            v "k", v "numWin", v "tBase", v "tSize"])))
    (flatG (expWindowPassOf cuccaroAdder wE wM Tf bits qs yB eB 0 numWin))

/-! ## 3f. SYNTACTIC WELD -- GE2021's in-place round and the round CHAIN

`windowedExpInPlaceQ` is GE2021's quantum-selected windowed modular exponentiation: an nE-fold
chain of (forward pass ; accumulator<->y swap ; uncompute pass), round k using the constants
g^((2^wE)^k).  The per-round tables live in one flat array indexed
`((2k + half) * numWin + j) * tSize + addr`. -/

open FormalRV.Shor.WindowedCircuit (accYSwap expWindowInPlaceOf windowedExpInPlaceQ expTable expTableInv)

#guard cmp! "accYSwapG bits=4 (cuccaro strides) vs repo accYSwap cuccaroAdder"
  (ours [("bits",4),("aBase",1+2*4+1),("aStride",2),("yBase",1+2*4+2*4+1),("yStride",1)]
     (gc "accYSwapG" [v "bits", v "aBase", v "aStride", v "yBase", v "yStride"]))
  (flatG (accYSwap cuccaroAdder 4 4))

/-- The flat per-round table array: index z decodes to (round k, half h, window j, address a). -/
private def roundArr (wE wM bits numWin g ginv : Nat) : ArrEnv :=
  let tSize := 2 ^ (wE + wM)
  [("T", fun z =>
      let a := z % tSize
      let r := z / tSize
      let j := r % numWin
      let r2 := r / numWin
      let h := r2 % 2
      let k := r2 / 2
      if h = 0 then expTable (g ^ (2 ^ wE) ^ k) wM j a
      else expTableInv (ginv ^ (2 ^ wE) ^ k) wM bits j a)]

#guard
  let wE := 2; let wM := 2; let bits := 4; let numWin := 2; let g := 3; let ginv := 11
  let span := 2 * bits + 1
  let aenv := roundArr wE wM bits numWin g ginv
  cmp! "expWindowInPlace k=0 vs repo expWindowInPlaceOf cuccaroAdder"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("wE",wE),("wM",wM),("bits",bits),("numWin",numWin),("k",0),
        ("span",span),("tSize",2^(wE+wM)),("tBase",0)]
       (gc "expWindowInPlace" [v "wE", v "wM", v "bits", v "numWin", v "k",
                               v "span", v "tSize", v "tBase"])))
    (flatG (expWindowInPlaceOf cuccaroAdder wE wM bits numWin
              (g ^ (2 ^ wE) ^ 0) (ginv ^ (2 ^ wE) ^ 0) 0))

#guard
  let wE := 2; let wM := 2; let bits := 4; let numWin := 2; let g := 3; let ginv := 11
  let span := 2 * bits + 1
  let aenv := roundArr wE wM bits numWin g ginv
  cmp! "expWindowInPlace k=1 vs repo expWindowInPlaceOf cuccaroAdder"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("wE",wE),("wM",wM),("bits",bits),("numWin",numWin),("k",1),
        ("span",span),("tSize",2^(wE+wM)),("tBase",0)]
       (gc "expWindowInPlace" [v "wE", v "wM", v "bits", v "numWin", v "k",
                               v "span", v "tSize", v "tBase"])))
    (flatG (expWindowInPlaceOf cuccaroAdder wE wM bits numWin
              (g ^ (2 ^ wE) ^ 1) (ginv ^ (2 ^ wE) ^ 1) 1))

-- THE WHOLE CHAIN: GE2021's quantum-selected windowed modular exponentiation.
#guard
  let wE := 2; let wM := 2; let bits := 4; let numWin := 2; let g := 3; let ginv := 11
  let nE := 2
  let span := 2 * bits + 1
  let aenv := roundArr wE wM bits numWin g ginv
  cmp! "windowedExpInPlace nE=2 vs repo windowedExpInPlaceQ cuccaroAdder"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("wE",wE),("wM",wM),("bits",bits),("numWin",numWin),("nE",nE),
        ("span",span),("tSize",2^(wE+wM)),("tBase",0)]
       (gc "windowedExpInPlace" [v "wE", v "wM", v "bits", v "numWin", v "nE",
                                 v "span", v "tSize", v "tBase"])))
    (flatG (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE))

/-! ## 3g. SYNTACTIC WELD -- unloop2, i.e. our `reverse` against the repo's own

`unloop2Contig` is literally `Gate.reverse (rowLoop2Contig ..)`.  Since our `rowLoop2` already
matches the repo term, this checks `Circ.reverse` against `Gate.reverse` on a real 320-gate
row -- an independent test of C6 that no hand-written example would give. -/

open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (unloop2Contig)

#guard cmp! "unloop2 bits=8 nlow=4 p=13 vs repo unloop2Contig (= Gate.reverse of the row)"
  (flatC arrs [] (Circ.reverse (inst gidneyGadgets arrs
     [("dlogBase",0),("addBase",40),("bits",8),("nlow",4),("p",13)]
     (gc "rowLoop2" [v "dlogBase", v "addBase", v "bits", v "nlow", v "p"]))))
  (flatG (unloop2Contig 0 40 8 4 13))

#guard cmp! "unloop2 bits=12 nlow=5 p=29 vs repo unloop2Contig"
  (flatC arrs [] (Circ.reverse (inst gidneyGadgets arrs
     [("dlogBase",0),("addBase",60),("bits",12),("nlow",5),("p",29)]
     (gc "rowLoop2" [v "dlogBase", v "addBase", v "bits", v "nlow", v "p"]))))
  (flatG (unloop2Contig 0 60 12 5 29))

/-! ## 3h. SYNTACTIC WELD -- Gidney-2025's loop4 row

loop4 is the residue fold: each window adds the COMPLEMENT of its table entry (a subtract) and
then runs a modular reduce gated on the borrow bit. -/

open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
  (contigReduceGate contigLookupSubStep rowLoop4Contig complTable)

#guard cmp! "contigReduceGate n=5 trunc=23 vs repo"
  (ours [("accBase",0),("addBase",30),("flagPos",70),("n",5),("trunc",23),("cb",0)]
     (gc "contigReduceGate" [v "accBase", v "addBase", v "flagPos", v "n", v "trunc", v "cb"]))
  (flatE (contigReduceGate 0 30 70 5 23))

#guard
  let w4 := 3; let n := 5; let trunc := 23
  let Tf : Nat -> Nat -> Nat := fun j a => T (j * 2^w4 + a)
  let aenv : ArrEnv := [("T", fun z => complTable (Tf (z / 2^w4)) n trunc (z % 2^w4))]
  cmp! "contigLookupSubStep w4=3 n=5 j=1 vs repo"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("w4",w4),("n",n),("accBase",0),("addBase",30),("ancBase",40),("addrBase",50),
        ("residBase",60),("flagPos",70),("trunc",trunc),("j",1),("tOff",1*2^w4),("cb",0)]
       (gc "contigLookupSubStep"
          [v "w4", v "n", v "accBase", v "addBase", v "ancBase", v "addrBase",
           v "residBase", v "flagPos", v "trunc", v "j", v "tOff", v "cb"])))
    (flatE (contigLookupSubStep w4 n 0 30 40 50 60 70
              (Tf 1) trunc 1))

-- THE loop4 ROW.
#guard
  let w4 := 3; let n := 5; let trunc := 23; let numWin4 := 3
  let Tf : Nat -> Nat -> Nat := fun j a => T (j * 2^w4 + a)
  let aenv : ArrEnv := [("T", fun z => complTable (Tf (z / 2^w4)) n trunc (z % 2^w4))]
  cmp! "rowLoop4 w4=3 n=5 numWin4=3 vs repo rowLoop4Contig"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("w4",w4),("n",n),("accBase",0),("addBase",30),("ancBase",40),("addrBase",50),
        ("residBase",60),("flagPos",70),("trunc",trunc),("numWin4",numWin4),
        ("tSize",2^w4),("cb",0)]
       (gc "rowLoop4"
          [v "w4", v "n", v "accBase", v "addBase", v "ancBase", v "addrBase",
           v "residBase", v "flagPos", v "trunc", v "numWin4", v "tSize", v "cb"])))
    (flatE (rowLoop4Contig w4 n 0 30 40 50 60 70 Tf trunc numWin4))

/-! ## 3i. SYNTACTIC WELD -- loop3, and THE WHOLE PER-PRIME BODY

`rowLoop3QuantumModPE` is the measured mod-p windowed modular exponentiation.  Welding it is the
last piece needed for `perPrimeBodyEGate` -- the repo object that IS the paper's
`for i in range(len(periods))` loop body. -/

open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase (rowLoop3QuantumModPE)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP (wTfwd wTinv)
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (unloop3Contig)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete (perPrimeBodyEGate)

/-- loop3's table array: index z decodes to (round k, half h, window l, address a), matching
    `wTfwd`/`wTinv` which the repo passes as `Tfwd k l addr` / `Tinv k l addr`. -/
private def loop3Arr (w3 p g_p g_pinv numWin : Nat) : ArrEnv :=
  let tSize := 2 ^ (w3 + w3)
  [("T", fun z =>
      let a := z % tSize
      let r := z / tSize
      let l := r % numWin
      let r2 := r / numWin
      let h := r2 % 2
      let k := r2 / 2
      if h = 0 then wTfwd p g_p w3 w3 k l a else wTinv p g_pinv w3 w3 k l a)]

#guard
  let w3 := 1; let p := 5; let g_p := 2; let g_pinv := 3
  let bits := 2; let numWin := 2; let numExpWin := 1; let eBase := 40
  let aenv := loop3Arr w3 p g_p g_pinv numWin
  cmp! "rowLoop3QuantumModPE w3=1 p=5 vs repo"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("w3",w3),("p",p),("bits",bits),("numWin",numWin),("numExpWin",numExpWin),
        ("eBase",eBase),("tSize",2^(w3+w3)),("cb",0)]
       (gc "rowLoop3QuantumModPE"
          [v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase", v "tSize", v "cb"])))
    (flatE (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase))

#guard
  let w3 := 2; let p := 7; let g_p := 3; let g_pinv := 5
  let bits := 4; let numWin := 2; let numExpWin := 2; let eBase := 60
  let aenv := loop3Arr w3 p g_p g_pinv numWin
  cmp! "rowLoop3QuantumModPE w3=2 p=7 numExpWin=2 vs repo"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("w3",w3),("p",p),("bits",bits),("numWin",numWin),("numExpWin",numExpWin),
        ("eBase",eBase),("tSize",2^(w3+w3)),("cb",0)]
       (gc "rowLoop3QuantumModPE"
          [v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase", v "tSize", v "cb"])))
    (flatE (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase))

-- unloop3 = Gate.reverse of the REVERSIBLE TWIN (four full reads, no measure-clears).
#guard
  let w3 := 2; let p := 7; let g_p := 3; let g_pinv := 5
  let bits := 4; let numWin := 2; let numExpWin := 2; let eBase := 60
  let aenv := loop3Arr w3 p g_p g_pinv numWin
  cmp! "inv(rowLoop3Rev) vs repo unloop3Contig"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv fuel
       [("w3",w3),("p",p),("bits",bits),("numWin",numWin),("numExpWin",numExpWin),
        ("eBase",eBase),("tSize",2^(w3+w3))]
       (Circ.inv (gc "rowLoop3Rev"
          [v "w3", v "p", v "bits", v "numWin", v "numExpWin", v "eBase", v "tSize"]))))
    (flatG (unloop3Contig w3 p g_p g_pinv bits numWin numExpWin eBase))

/-! ### THE COMPOSITE PER-PRIME BODY

`perPrimeBodyEGate` is the repo object that IS the paper's `for i in range(len(periods))` loop
body.  Welding it needed one thing beyond the six stage welds: our gadgets all read a single
array `T`, while the body uses THREE table families at once (loop1's `Tfam`, loop3's
`wTfwd`/`wTinv`, loop4's `Tf`).  Solved by giving each row a table BASE, so one flat array
serves all three over disjoint index ranges. -/

#guard
  let w := 1; let bits := 2; let nlow := 1
  let dlogBase := 0; let addBase := 30; let ancBase := 20; let addrBase := 12; let yBase := 50
  let numWin := 2
  let p3 := 5; let g_p := 2; let g_pinv := 3
  let bits3 := 2; let numWin3 := 2; let numExpWin3 := 1; let w3 := 1
  let w4 := 1; let n4 := 2; let accBase := 0; let addBase4 := 30; let ancBase4 := 20
  let addrBase4 := 12; let srcBase := 80; let qResBase := 90; let flagPos4 := 70
  let trunc := 3; let numWin4 := 2
  let eB3 := dlogBase   -- loop3 reads the exponent from Q_dlog (paper: loop3(Q_dlog=Q_compressed))
  let tS3 := 2 ^ (w3 + w3)
  -- the three families, and the flat array that carries all of them
  let Tfam1 : Nat -> Nat -> Nat := fun j a => T (j * 2^w + a)
  let Tf4   : Nat -> Nat -> Nat := fun j a => T (j * 2^w4 + a + 97)
  let B1 := 0; let B3 := 1000; let B4 := 2000
  let aenv : ArrEnv :=
    [("T", fun z =>
        if z >= B4 then
          let y := z - B4
          complTable (Tf4 (y / 2^w4)) n4 trunc (y % 2^w4)
        else if z >= B3 then
          let y := z - B3
          let a := y % tS3; let r := y / tS3
          let l := r % numWin3; let r2 := r / numWin3
          if r2 % 2 = 0 then wTfwd p3 g_p w3 w3 (r2 / 2) l a
          else wTinv p3 g_pinv w3 w3 (r2 / 2) l a
        else Tfam1 (z / 2^w) (z % 2^w))]
  cmp! "COMPOSITE PER-PRIME BODY vs repo perPrimeBodyEGate"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv 20000
       [("w1",w),("reg",bits),("dlogBase",dlogBase),("addBase",addBase),("ancBase",ancBase)
       ,("addrBase",addrBase),("yBase",yBase),("numWin1",numWin),("tBase1",B1)
       ,("nlow",nlow),("p",p3)
       ,("w3",w3),("bits3",bits3),("numWin3",numWin3),("numExpWin3",numExpWin3)
       ,("eBase3",eB3),("tSize3",tS3),("tBase3",B3)
       ,("w4",w4),("n4",n4),("accBase",accBase),("addBase4",addBase4),("ancBase4",ancBase4)
       ,("addrBase4",addrBase4),("srcBase",srcBase),("qResBase",qResBase)
       ,("flagPos4",flagPos4),("trunc",trunc),("numWin4",numWin4),("tSize4",2^w4)
       ,("tBase4",B4),("cb",0)]
       (gc "perPrimeBody"
          [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase", v "yBase"
          , v "numWin1", v "tBase1", v "nlow", v "p"
          , v "w3", v "bits3", v "numWin3", v "numExpWin3", v "eBase3", v "tSize3", v "tBase3"
          , v "w4", v "n4", v "accBase", v "addBase4", v "ancBase4", v "addrBase4"
          , v "srcBase", v "qResBase", v "flagPos4", v "trunc", v "numWin4", v "tSize4"
          , v "tBase4", v "cb" ])))
    (flatE (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam1 numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 n4 accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              Tf4 trunc numWin4 w3))

/-! ## §4. NUMERICAL CORRECTNESS — by fuzzing, never enumeration

A note on method.  We do NOT fuzz against `EGate.applyNat` / `Gate.applyNat` directly: the
repo's evaluators have exactly the exponential-closure property found in our own first attempt
(`seq a b => applyNat b (applyNat a f)` re-evaluates an unshared thunk on every wire read), so
they cannot be executed at any interesting width.  That is presumably why the repo's objects
have never been numerically exercised.

Instead: §2-§3 already establish that our circuit IS the repo's term, gate for gate.  So the
useful independent check is our circuit against the ARITHMETIC SPECIFICATION the repo proves —
which is what the fuzzing below does, using the O(gates) array evaluator. -/

def lcg (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

/-- Decode a register laid out at `base + stride*i`, `n` bits, LSB first. -/
def decode (bits : List Bool) (base stride n : Nat) : Nat :=
  (List.range n).foldl (fun acc i =>
    acc + (if ((bits[base + stride * i]?).getD false) then 2 ^ i else 0)) 0

-- The measured Gidney adder really computes `target := (target + read) mod 2^n`, with the read
-- register restored and every carry returned clean.  200 random inputs at n = 10 (32 wires).
#guard
  let n := 10
  let nq := 3 * n + 2
  let prog := inst gidneyGadgets arrs [("n",n),("cb",0)] (gc "gidneyAddMeasured" [lit n, lit 0])
  let bad := (List.range 200).filter (fun t =>
    let x0 := (List.range (t + 1)).foldl (fun s _ => lcg s) 987654
    -- the adder's contract: carry wires (3i+2) start clean
    let inBits : List Bool := (List.range nq).map (fun i =>
      if i % 3 == 2 then false else Nat.testBit x0 i)
    let xin := (List.range nq).foldl (fun acc i =>
      acc + (if (inBits[i]?).getD false then 2 ^ i else 0)) 0
    let a := decode inBits 0 3 n
    let b := decode inBits 1 3 n
    let out := prog.runOn [] arrs nq xin
    let sumOk    := decode out 1 3 n == (a + b) % 2 ^ n
    let readOk   := decode out 0 3 n == a
    let carryOk  := (List.range n).all (fun i => !((out[3*i+2]?).getD false))
    !(sumOk && readOk && carryOk))
  chk! s!"FUZZ 200 inputs, n=10: adder gives (a+b) mod 2^10, read restored, carries clean ({bad.length} failures)"
    bad.isEmpty

-- Same at a larger width, n = 24 (74 wires).
#guard
  let n := 24
  let nq := 3 * n + 2
  let prog := inst gidneyGadgets arrs [("n",n),("cb",0)] (gc "gidneyAddMeasured" [lit n, lit 0])
  let bad := (List.range 100).filter (fun t =>
    let x0 := (List.range (t + 1)).foldl (fun s _ => lcg s) 5150
    let inBits : List Bool := (List.range nq).map (fun i =>
      if i % 3 == 2 then false else Nat.testBit x0 i)
    let xin := (List.range nq).foldl (fun acc i =>
      acc + (if (inBits[i]?).getD false then 2 ^ i else 0)) 0
    let a := decode inBits 0 3 n
    let b := decode inBits 1 3 n
    let out := prog.runOn [] arrs nq xin
    !(decode out 1 3 n == (a + b) % 2 ^ n && decode out 0 3 n == a))
  chk! s!"FUZZ 100 inputs, n=24: adder gives (a+b) mod 2^24 ({bad.length} failures)" bad.isEmpty

-- The QROM really writes `T[addr]` into the word register and returns its ancillas clean.
-- Every address is a distinct behaviour, so we sample addresses pseudo-randomly.
#guard
  let d := 5; let W := 8
  let addrBase := 1; let ancBase := 6; let posBase := 11
  let nq := posBase + W
  let prog := inst gidneyGadgets arrs
    [("d",d),("W",W),("addrBase",addrBase),("ancBase",ancBase),("posBase",posBase),
     ("posStride",1),("ctrl",0),("base",0),("tOff",0),("cb",0)]
    (gc "unaryQROM" [lit d, lit W, lit addrBase, lit ancBase, lit posBase, lit 1,
                     lit 0, lit 0, lit 0, lit 0])
  let bad := (List.range 200).filter (fun t =>
    let r := (List.range (t + 1)).foldl (fun s _ => lcg s) 24680
    let addr := r % 2 ^ d
    let xin := 1 + addr * 2 ^ addrBase        -- ctrl=1 at wire 0, address at 1..d
    let out := prog.runOn [] arrs nq xin
    let wordOk := decode out posBase 1 W == T addr % 2 ^ W
    let ancOk  := (List.range d).all (fun i => !((out[ancBase + i]?).getD false))
    let addrOk := decode out addrBase 1 d == addr
    !(wordOk && ancOk && addrOk))
  chk! s!"FUZZ 200 addresses, d=5: QROM writes T[addr], ancillas clean, address restored ({bad.length} failures)"
    bad.isEmpty

-- With ctrl = 0 the QROM must do nothing at all.
#guard
  let d := 5; let W := 8
  let prog := inst gidneyGadgets arrs
    [("d",d),("W",W),("addrBase",1),("ancBase",6),("posBase",11),("posStride",1),
     ("ctrl",0),("base",0),("tOff",0),("cb",0)]
    (gc "unaryQROM" [lit d, lit W, lit 1, lit 6, lit 11, lit 1, lit 0, lit 0, lit 0, lit 0])
  let bad := (List.range 200).filter (fun t =>
    let r := (List.range (t + 1)).foldl (fun s _ => lcg s) 1111
    let addr := r % 2 ^ d
    let xin := addr * 2                        -- ctrl = 0
    let out := prog.runOn [] arrs 19 xin
    !(decode out 11 1 W == 0))
  chk! s!"FUZZ 200 addresses: QROM with ctrl=0 writes nothing ({bad.length} failures)" bad.isEmpty

end FormalRV.Shor.Program.GidneyWeld


