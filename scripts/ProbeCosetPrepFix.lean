/-
  scripts/ProbeCosetPrepFix.lean — ★★★ THE COSET-PREP FIX, MEASURED ON THE CIRCUIT.

  `60_GE2021.prog`'s `cosetPrepFromZero` prepared Zalka's coset state (`main.tex:541`) by running an
  in-place multiply-by-`N` whose FIRST multiply-accumulate looped `for 0 ≤ i < bits` — while the
  register it reads holds `j < 2^cm` (it has just come off `|0⟩` + `hadamards(regBase, cm)`), so
  every trip `cm ≤ i < bits` is a controlled adder on a |0⟩ control: the IDENTITY.

  This prices the CIRCUIT at three widths, so the `resource` line's new closed form
  `toffCosetPrep(bits, cm) = 2*bits*(cm + bits + 1)` is checked against what the gadget bodies
  actually cost rather than against itself.

  ⚠ THE SECOND MULTIPLY-ACCUMULATE IS NOT NARROWED AND MUST NOT BE.  After `accYSwapG` the source
  register holds `N*j mod 2^bits`, which is FULL WIDTH.  `mulInPlaceConst` and `mulAccConst` are
  UNTOUCHED — narrowing the shared `define` would fix this caller and break that spec.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/ProbeCosetPrepFix.lean
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env gG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs gD from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

-- ★ THE SIBLING LANE.  `80_CainXu2026.prog` carries the SAME construction under the same names
--   (its `define`s spell the width `b`/`cmm`), so the same narrowing applies and is checked here
--   rather than assumed to transfer.
prog_env cG from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"

def dumpDef (nm : String) : IO Unit :=
  match gD.find? (fun p => p.1 == nm) with
  | none   => IO.println s!"── define {nm}: NOT FOUND"
  | some d => IO.println s!"── define {nm} params={d.2.params}\n     {repr d.2.body}"

def dumpBody (nm : String) : IO Unit :=
  match GadgetEnv.find gG nm with
  | none   => IO.println s!"── gadget {nm}: NOT FOUND"
  | some d => IO.println s!"── gadget {nm} params={d.params}\n     {repr d.body}"

def price (nm : String) (args : List GExpr) (f : Nat) : Option Cost :=
  Circ.cost? [] [] (elabAt gG [] f [] (Circ.call nm args MapExpr.idM))

/-- `cosetPrepFromZero(bits, cm, N, Ninv, k, regBase, accBase, addBase)` at a layout that satisfies
    the block's own `requires`: `regBase + bits ≤ accBase ≤ accBase + bits ≤ addBase`. -/
def coset (bits cm nn ninv k : Nat) (f : Nat) : Option Cost :=
  price "cosetPrepFromZero"
    [.lit bits, .lit cm, .lit nn, .lit ninv, .lit k,
     .lit 0, .lit bits, .lit (2*bits)] f

def popCountN (x n : Nat) : Nat := (List.range n).foldl (fun a i => a + (x >>> i) % 2) 0
def cliffCtrlAddConstN (b cst : Nat) : Nat := 2 * popCountN cst b + 4 * b
def cliffMulAccConstN (b cst : Nat) : Nat :=
  (List.range b).foldl (fun a i => a + cliffCtrlAddConstN b ((cst * 2^i) % 2^b)) 0
def cliffMulAccConstLowN (b cst low : Nat) : Nat :=
  (List.range low).foldl (fun a i => a + cliffCtrlAddConstN b ((cst * 2^i) % 2^b)) 0
def cliffMulFromLowN (b cst cstInv low : Nat) : Nat :=
  cliffMulAccConstLowN b cst low + 3 * b + cliffMulAccConstN b ((2^b - cstInv) % 2^b)
def cliffCosetPrepN (b cm nn ninv k : Nat) : Nat :=
  cm + cliffMulFromLowN b nn ninv cm + (2 * popCountN k b + 4 * b)

def row (bits cm nn ninv k f : Nat) : IO Unit := do
  let predicted := 2 * bits * (cm + bits + 1)          -- toffCosetPrep(bits, cm), NEW
  let old       := 4 * bits * bits + 2 * bits          -- toffCosetPrep(bits),     SHIPPED
  let pcliff    := cliffCosetPrepN bits cm nn ninv k   -- cliffCosetPrep(bits,cm,N,Ninv,k), NEW
  match coset bits cm nn ninv k f with
  | none   => IO.println s!"  bits={bits} cm={cm}: REFUSED TO PRICE at fuel {f} (raise the fuel)"
  | some c =>
    IO.println s!"  bits={bits} cm={cm} N={nn} k={k}: circuit toff={c.toff}  \
t={c.t}  cliff={c.cliff}  rot={c.rot}  meas={c.meas}"
    IO.println s!"      toffCosetPrep(bits,cm) = 2*bits*(cm+bits+1) = {predicted}   \
MATCH={c.toff == predicted}"
    IO.println s!"      t = 7*toffCosetPrep       = {7*predicted}   MATCH={c.t == 7*predicted}"
    IO.println s!"      cliffCosetPrep(bits,cm,N,Ninv,k) = {pcliff}   MATCH={c.cliff == pcliff}"
    IO.println s!"      was toffCosetPrep(bits)  = 4b²+2b = {old}   \
saving = {old - predicted} ({old}/{predicted})"

def main : IO Unit := do
  IO.println "════ the parsed defines (the resource side) ════"
  dumpDef "toffMulAccConst"
  dumpDef "toffMulAccConstLow"
  dumpDef "toffMulFromLow"
  dumpDef "toffCosetPrep"
  dumpDef "cliffMulAccConstLow"
  dumpDef "cliffMulFromLow"
  dumpDef "cliffCosetPrep"
  IO.println "\n════ the parsed bodies (the circuit side) ════"
  dumpBody "mulAccConstLow"
  dumpBody "mulFromLowConst"
  dumpBody "cosetPrepFromZero"
  dumpBody "mulInPlaceConst"
  IO.println "\n════ CIRCUIT PRICE vs the new resource closed form, three widths ════"
  -- N odd and N*2^cm < 2^bits so the coset does not wrap; Ninv = N⁻¹ mod 2^bits.
  row 3 2 3 3 1 24        -- 3*3 = 9 = 1 mod 8
  row 4 2 3 11 1 26       -- 3*11 = 33 = 1 mod 16
  row 5 2 3 11 1 28       -- 3*11 = 33 = 1 mod 32
  row 6 3 5 13 1 32       -- 5*13 = 65 = 1 mod 64
  IO.println "\n════ THE SIBLING LANE: 80_CainXu2026.prog, same four widths ════"
  for (bits, cm, nn, ninv, f) in
      [(3,2,3,3,24), (4,2,3,11,26), (5,2,3,11,28), (6,3,5,13,32)] do
    let predicted := 2 * bits * (cm + bits + 1)
    let pcliff    := cliffCosetPrepN bits cm nn ninv 1
    match Circ.cost? [] [] (elabAt cG [] f []
            (Circ.call "cosetPrepFromZero"
              [.lit bits, .lit cm, .lit nn, .lit ninv, .lit 1,
               .lit 0, .lit bits, .lit (2*bits)] MapExpr.idM)) with
    | none   => IO.println s!"  bits={bits} cm={cm}: REFUSED TO PRICE at fuel {f}"
    | some c =>
      IO.println s!"  bits={bits} cm={cm}: toff={c.toff} (pred {predicted}, \
MATCH={c.toff == predicted})  cliff={c.cliff} (pred {pcliff}, MATCH={c.cliff == pcliff})  \
was {4*bits*bits + 2*bits}"
  IO.println "\n════ CONTROL: mulInPlaceConst is UNTOUCHED — still 2*bits*(2*bits) ════"
  for b in [3, 4, 5] do
    match price "mulInPlaceConst"
            [.lit b, .lit 3, .lit 3, .lit 0, .lit b, .lit (2*b)] 24 with
    | none   => IO.println s!"  bits={b}: REFUSED"
    | some c => IO.println s!"  bits={b}: toff={c.toff}  toffMulInPlace = 2*b*(2*b) = {2*b*(2*b)}  \
MATCH={c.toff == 2*b*(2*b)}"
