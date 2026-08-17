/-
  FormalRV.Shor.Program.ProgramFuzz — randomized testing of the gadget library.

  ## Why this file exists

  Every defect found in this layer so far was invisible to the checks that were in place:

    * `unaryQROM`'s control hardcoded to wire `0` — a silent no-op from |0…0⟩, and at `q = 0` the
      control aliased onto its own data. Cost guards saw nothing; welds saw nothing.
    * `pLoop4Pair` / `pUnloop3Pair` / `pLoop3Startup` handing their lookup an output zone that
      overlapped their own address and ancilla registers — 3424 gates naming the same wire twice.
      Moving a register does not change a gate count, so no cost check could fail.
    * A gadget called with 7 arguments for 8 parameters, invisible because the three affected
      values were all `0` in the one environment it was tested in.
    * Two guards that were VACUOUS: one ran a circuit whose control lay outside the simulated
      register, one "verified" that measurement-reset wires end at zero.

  The common factor: each was checked at ONE hand-picked parameter setting, usually with small or
  zero values, and passed there by coincidence. The fix is not another hand-picked case. It is to
  run the gadgets over a CORPUS — many parameter settings, many inputs, invariants that must hold
  at every point, and non-vacuity checks so a test cannot pass by doing nothing.

  ## What is checked

  §2 STRUCTURAL, over random parameter tuples — no gate names a wire twice, the wire bound is
        tight, the AST-walk footprint agrees with the emitted instruction list, the circuit is
        call-free after instantiation, and it emits gates at all.
  §3 SEMANTIC, over random inputs — the Gidney adder computes `(a, b) ↦ (a, a+b mod 2^n)`, and
        the unary QROM writes `T[tOff + addr]` and leaves its address and ancillas clean.

  Both are `#guard`s, so a regression fails the build rather than printing a warning.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.GidneyWeld

namespace FormalRV.Shor.Program.ProgramFuzz

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Shor.Program.GidneyWeld
open GExpr Circ

private def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. A reproducible corpus

A linear congruential generator, so the corpus is deterministic: a failure is reproducible from
its seed alone, and the build cannot become flaky. -/

def lcg (x : Nat) : Nat := (1103515245 * x + 12345) % 2147483648

/-- `n` pseudo-random values from `seed`. -/
def corpus (seed n : Nat) : List Nat :=
  ((List.range n).foldl (fun acc _ => acc ++ [lcg (acc.getLast!)]) [lcg seed]).drop 1

/-- The fuzz table: aperiodic mod 16, so a lookup that reads the wrong row is observable. -/
def fuzzT : Nat → Nat := fun a => (5 * a + 3 + 9 * (a / 16)) % 16

def fuzzArrs : ArrEnv := [("T", fuzzT), ("Tbar", fuzzT)]

private def inst (e : VarEnv) (c : Circ) : Circ :=
  Circ.instantiate gidneyGadgets fuzzArrs 400000 e c

/-- Every structural invariant, on one instantiated circuit. Returns `(ok, report)`. -/
def structuralOK (e : VarEnv) (c : Circ) : Bool × String :=
  let ic := inst e c
  let l  := flatC fuzzArrs e ic
  let b  := Circ.wireBound e fuzzArrs ic
  let aliases := aliasingInstrs l
  let ok :=
    !ic.hasCall                                  -- fully inlined
    && aliases.isEmpty                           -- no gate names a wire twice
    && ic.wellTypedWithin b e fuzzArrs           -- every index < bound
    && !ic.wellTypedWithin (b - 1) e fuzzArrs    -- ...and the bound is TIGHT
    && instrWireBound l == b                     -- AST walk agrees with the emitted instructions
    && !l.isEmpty                                -- NON-VACUITY: it emits gates
  (ok, s!"bound={b} instrs={l.length} aliases={aliases.length}")

/-- Pack `a` (addend) and `b` (accumulator) into the Gidney adder's interleaved layout: word bit
    `j` of the addend at wire `3j`, of the accumulator at `3j+1`, carry ancilla at `3j+2`.
    Derived from the adder itself — `finalCxCascade` does `CX(3i, 3i+1)`. -/
def packGidney (n a b : Nat) : Nat :=
  (List.range n).foldl
    (fun x j => x + (a / 2 ^ j % 2) * 2 ^ (3 * j) + (b / 2 ^ j % 2) * 2 ^ (3 * j + 1)) 0

/-- Read the accumulator back out of the interleaved layout. -/
def readGidney (n : Nat) (out : List Bool) : Nat :=
  (List.range n).foldl (fun acc j => acc + (if out.getD (3 * j + 1) false then 2 ^ j else 0)) 0

/-- Run the unary QROM at a standard layout — address `[0,d)`, AND-ancillas `[d,2d)`, control
    `2d`, output at `2d+1 + 2i` — and return `(word, addressReadBack, ancillasClean)`. -/
def runLookup (d W addr tOff : Nat) (hold : Bool) : Nat × Nat × Bool :=
  let e : VarEnv :=
    [("d",d),("W",W),("addrBase",0),("ancBase",d),("posBase",2*d + 1),("posStride",2)
    ,("ctrl",2*d),("base",0),("tOff",tOff),("cb",60)]
  let out := Circ.runOn e fuzzArrs 64 (addr + (if hold then 2 ^ (2 * d) else 0))
    (inst e (gc "unaryQROM" [v "d", v "W", v "addrBase", v "ancBase", v "posBase",
                             v "posStride", v "ctrl", v "base", v "tOff", v "cb"]))
  ( (List.range W).foldl
      (fun acc i => acc + (if out.getD (2 * d + 1 + 2 * i) false then 2 ^ i else 0)) 0
  , (List.range d).foldl (fun acc i => acc + (if out.getD i false then 2 ^ i else 0)) 0
  , (List.range d).all (fun i => out.getD (d + i) false == false) )

-- The corpus is deterministic and genuinely varies.
#guard rep s!"corpus deterministic and non-constant: {corpus 7 5}"
  ((corpus 7 5).eraseDups.length == 5 && corpus 7 5 == corpus 7 5)

-- The table is aperiodic, so reading the wrong row is observable.
#guard rep "fuzzT is aperiodic mod 16 (a wrong row is observable)"
  (((List.range 32).map fuzzT).eraseDups.length ≥ 8)

/-! ## §2. STRUCTURAL fuzz — invariants every instantiated gadget must satisfy

These are exactly the properties the defects in the header violated, stated once and checked over
a corpus instead of at one hand-picked point. -/

-- The Gidney measured adder, over random widths.
#guard
  (corpus 11 24).all fun r =>
    let n := 2 + r % 12
    let (ok, rpt) := structuralOK [("n",n),("cb",0)] (gc "gidneyAddMeasured" [v "n", v "cb"])
    rep s!"STRUCT gidneyAddMeasured n={n}: {rpt}" ok

-- The unary QROM, over random address widths, word widths and register placements.
#guard
  (corpus 23 24).all fun r =>
    let d  := 1 + r % 4
    let W  := 1 + (r / 4) % 6
    let ab := (r / 32) % 40
    let e : VarEnv :=
      [("d",d),("W",W),("addrBase",ab),("ancBase",ab + d),("posBase",ab + 2*d + 1)
      ,("posStride",2),("ctrl",900),("base",0),("tOff",(r / 256) % 16),("cb",950)]
    let (ok, rpt) := structuralOK e
      (gc "unaryQROM" [v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride",
                       v "ctrl", v "base", v "tOff", v "cb"])
    rep s!"STRUCT unaryQROM d={d} W={W} addrBase={ab}: {rpt}" ok

-- ★ The SEGMENTED QROM, over random segment shapes — the gadget added for GE2021's runway
-- pieces, where a single lookup writes into disjoint Cuccaro blocks.
#guard
  (corpus 37 24).all fun r =>
    let d  := 1 + r % 4
    let sl := 1 + (r / 4) % 4
    let W  := sl * (1 + (r / 16) % 3)
    let e : VarEnv :=
      [("d",d),("W",W),("addrBase",0),("ancBase",d),("posBase",2*d + 1),("posStride",2)
      ,("segLen",sl),("segStride",2 * sl + 5),("ctrl",900),("base",0),("tOff",(r / 64) % 16)
      ,("cb",950)]
    let (ok, rpt) := structuralOK e
      (gc "unaryQROMSeg" [v "d", v "W", v "addrBase", v "ancBase", v "posBase", v "posStride",
                          v "segLen", v "segStride", v "ctrl", v "base", v "tOff", v "cb"])
    rep s!"STRUCT unaryQROMSeg d={d} W={W} segLen={sl}: {rpt}" ok

-- The Cuccaro adder, over random widths and placements.
#guard
  (corpus 53 20).all fun r =>
    let n := 2 + r % 10
    let q := (r / 16) % 30
    let (ok, rpt) := structuralOK [("n",n),("q",q)] (gc "cuccaroAdder" [v "n", v "q"])
    rep s!"STRUCT cuccaroAdder n={n} q={q}: {rpt}" ok

/-! ## §3. SEMANTIC fuzz — the gadgets compute what they claim

Structural checks cannot see a circuit that is well-formed and wrong. These run the gadget on
random inputs and compare against a classical reference. -/

-- ★★ THE ADDER COMPUTES ADDITION, on random `(n, a, b)`.
#guard
  (corpus 71 40).all fun r =>
    let n := 2 + r % 7
    let a := (r / 8) % 2 ^ n
    let b := (r / 512) % 2 ^ n
    let e : VarEnv := [("n",n),("cb",0)]
    let out := Circ.runOn e fuzzArrs (3 * n + 3) (packGidney n a b)
      (inst e (gc "gidneyAddMeasured" [v "n", v "cb"]))
    let got := readGidney n out
    rep s!"SEM adder n={n}: {a} + {b} = {got}, want {(a + b) % 2 ^ n}"
      (got == (a + b) % 2 ^ n)

-- ★ NON-VACUITY for the adder fuzz: the corpus really contains carries out of the top bit (where
-- a wrong final-carry treatment would show) and cases with a nonzero addend.
#guard
  let cases := (corpus 71 40).map fun r =>
    let n := 2 + r % 7
    (n, (r / 8) % 2 ^ n, (r / 512) % 2 ^ n)
  rep s!"adder corpus non-trivial: {(cases.filter (fun c => c.2.1 + c.2.2 ≥ 2 ^ c.1)).length} wrapping, {(cases.filter (fun c => c.2.1 != 0)).length} with a ≠ 0"
    ((cases.filter (fun c => c.2.1 + c.2.2 ≥ 2 ^ c.1)).length ≥ 3
      && (cases.filter (fun c => c.2.1 != 0)).length ≥ 25)

-- ★★ THE LOOKUP READS THE RIGHT ROW, preserves its address, and leaves its ancillas clean.
#guard
  (corpus 97 40).all fun r =>
    let d    := 1 + r % 4
    let addr := (r / 8) % 2 ^ d
    let tOff := (r / 128) % 12
    let (got, addrBack, ancClean) := runLookup d 4 addr tOff true
    rep s!"SEM lookup d={d} addr={addr} tOff={tOff}: read {got}, want {fuzzT (tOff + addr) % 16}; addr back {addrBack}, anc clean {ancClean}"
      (got == fuzzT (tOff + addr) % 16 && addrBack == addr && ancClean)

-- ★ NON-VACUITY for the lookup fuzz: with the control LOW the read writes nothing, so the test
-- above detects a real read rather than passing on an all-zero output.
#guard
  (corpus 97 12).all fun r =>
    let d    := 1 + r % 4
    let addr := (r / 8) % 2 ^ d
    let tOff := (r / 128) % 12
    let held   := (runLookup d 4 addr tOff true).1
    let unheld := (runLookup d 4 addr tOff false).1
    rep s!"NON-VACUITY lookup d={d} addr={addr}: held reads {held}, unheld reads {unheld}"
      (unheld == 0 && (fuzzT (tOff + addr) % 16 == 0 || held != 0))

-- ★ The lookup is genuinely ADDRESS-INDEXED: over the corpus, distinct addresses whose table rows
-- differ must produce distinct reads.  A constant-writing "lookup" fails this.
#guard
  let reads := (List.range 8).map (fun a => (runLookup 3 4 a 0 true).1)
  rep s!"lookup varies with address: {reads}"
    (reads.eraseDups.length ≥ 6 && reads == (List.range 8).map (fun a => fuzzT a % 16))

/-! ## §4. THE PHASEUP CONVENTION, on small examples

Gidney 2025 §"Phaseup Operation" (main.tex:1455-1462) fixes the register convention:

    address  [addrBase, addrBase + n)     input, PRESERVED
    L = the low  n//2 address qubits  ->  L* at [ppLow,  ppLow  + 2^|L|)
    H = the high n - n//2 qubits      ->  H* at [ppHigh, ppHigh + 2^|H|)
    power-product entry `S` at `ppBase + S`, `S` read as a bitmask over that half

Checked here on small `k` by RUNNING the circuit, because a wiring convention is exactly the kind
of thing that cannot be confirmed by reading a gate count. -/

-- ★ THE POWER PRODUCT IS THE POWER PRODUCT: entry `S` holds the AND of the address bits in `S`.
#guard
  ([1,2,3] : List Nat).all fun k =>
    (List.range (2 ^ k)).all fun a =>
      let e : VarEnv := [("k",k),("addrBase",0),("ppBase",8)]
      let out := Circ.runOn e fuzzArrs 32 a
        (inst e (gc "powerProduct" [v "k", v "addrBase", v "ppBase"]))
      (List.range (2 ^ k)).all fun S =>
        -- pp[S] = AND over i in S of bit i of a  (empty product = 1)
        let want := (List.range k).all (fun i => S / 2 ^ i % 2 == 0 || a / 2 ^ i % 2 == 1)
        out.getD (8 + S) false == want

-- ★ THE ADDRESS IS PRESERVED.
#guard
  ([1,2,3] : List Nat).all fun k =>
    (List.range (2 ^ k)).all fun a =>
      let e : VarEnv := [("k",k),("addrBase",0),("ppBase",8)]
      let out := Circ.runOn e fuzzArrs 32 a
        (inst e (gc "powerProduct" [v "k", v "addrBase", v "ppBase"]))
      (List.range k).all (fun i => out.getD i false == (a / 2 ^ i % 2 == 1))

-- ★ THE COST IS THE PAPER'S: `2^k - k - 1` Toffoli for a k-qubit power product.
#guard
  ([1,2,3,4,5] : List Nat).all fun k =>
    let e : VarEnv := [("k",k),("addrBase",0),("ppBase",64)]
    let c := (Circ.cost e fuzzArrs (inst e (gc "powerProduct" [v "k", v "addrBase", v "ppBase"]))).toff
    rep s!"powerProduct k={k}: {c} Toffoli, want 2^{k} - {k} - 1 = {2 ^ k - k - 1}"
      (c == 2 ^ k - k - 1)

-- ★★ THE PHASEUP COSTS WHAT THE PAPER CHARGES: `(2^|L| - |L| - 1) + (2^|H| - |H| - 1)`, which at
-- n = 6 is 8 -- the "8 CCZ states" of main.tex:1209, and the constant behind its `sqrt(2^n)`.
#guard
  ([2,3,4,5,6] : List Nat).all fun n =>
    let kL := n / 2; let kH := n - n / 2
    let e : VarEnv := [("n",n),("addrBase",0),("ppLow",64),("ppHigh",128),("tOff",0)]
    let c := (Circ.cost e fuzzArrs
      (inst e (gc "phaseupPP" [v "n", v "addrBase", v "ppLow", v "ppHigh", v "tOff"]))).toff
    rep s!"phaseupPP n={n}: {c} Toffoli, want {(2 ^ kL - kL - 1) + (2 ^ kH - kH - 1)}"
      (c == (2 ^ kL - kL - 1) + (2 ^ kH - kH - 1))

#guard
  let e : VarEnv := [("n",6),("addrBase",0),("ppLow",64),("ppHigh",128),("tOff",0)]
  let c := (Circ.cost e fuzzArrs
    (inst e (gc "phaseupPP" [v "n", v "addrBase", v "ppLow", v "ppHigh", v "tOff"]))).toff
  rep s!"★ phaseup at n=6 costs {c} -- the paper's 8 CCZ states (main.tex:1209)" (c == 8)

-- ★★★ NOTHING IS AT AN ABSOLUTE WIRE.  Move every base and the footprint must move with it: this
-- is the property `oneHotRead`/`grayWalkOneHot` violated (tree indices `2i+1`, `2i+2`, root
-- `parent = 0`), which made every phaseup read and clobber whatever sat at wire 0.
#guard
  let foot (aB pL pH : Nat) : List Nat :=
    let e : VarEnv := [("n",4),("addrBase",aB),("ppLow",pL),("ppHigh",pH),("tOff",0)]
    ((Circ.wires e fuzzArrs
      (inst e (gc "phaseupPP" [v "n", v "addrBase", v "ppLow", v "ppHigh", v "tOff"]))).eraseDups)
  let a := foot 0 64 128
  let b := foot 200 264 328          -- everything shifted by 200
  rep s!"phaseupPP is fully re-basable: min wire {a.foldl min 9999} -> {b.foldl min 9999}"
    (a.foldl min 9999 == 0 && b.foldl min 9999 == 200
      && (b.map (fun q => q - 200)).mergeSort (· ≤ ·) == a.mergeSort (· ≤ ·))

-- ★ ...and it never touches a wire outside its three declared regions.
#guard
  let e : VarEnv := [("n",4),("addrBase",200),("ppLow",264),("ppHigh",328),("tOff",0)]
  let ws := (Circ.wires e fuzzArrs
    (inst e (gc "phaseupPP" [v "n", v "addrBase", v "ppLow", v "ppHigh", v "tOff"]))).eraseDups
  let inRegion (q : Nat) : Bool :=
    (200 ≤ q && q < 204) || (264 ≤ q && q < 268) || (328 ≤ q && q < 332)
  rep s!"phaseupPP stays inside address/L*/H*: stray = {ws.filter (fun q => !inRegion q)}"
    (ws.all inRegion)

end FormalRV.Shor.Program.ProgramFuzz
