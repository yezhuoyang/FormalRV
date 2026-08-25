/-
★ FUEL-BOUNDARY PROBE for `unaryQROMSegCoh` (GE2021 §15).

Settles ONE question by measurement: when `elabAt` is given LESS fuel than the
`off + 6·d + 14` the §15 column demands, does `Circ.cost?` return `none` (a SAFE refusal)
or a WRONG `some` (a silent miscount a downstream column could pin)?

⚠ Read-only probe.  Does NOT import `ResourceProof` (another agent is editing it) and does not
edit `ResourceProof.lean` or `60_GE2021.prog`.  It re-parses the artifact itself, which also
independently re-establishes that the gadget body is genuinely self-recursive.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FormalRV.QParam
-- ⚠ `Circ`/`Cost`/`ArrEnv` live HERE, not in `FormalRV.QParam` — `GateLang.lean` is filed under
--   `Shor/`.  Without this open they elaborate as autoImplicits and the probe measures nothing.
open FormalRV.Shor.Program.GateLang

namespace QROMFuelBoundary

prog_env qbGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

/-- the non-bit-symmetric witness table §15c uses. -/
def tb : Nat → Nat := fun j => (7 * j + 3) % 8

def arrs : ArrEnv := [("T", tb)]

/-- the depth-`d` QROM call: 3-bit window, table offset 5 — exactly §15c's instance. -/
def callAt (d : Nat) : Circ :=
  Circ.call "unaryQROMSegCoh"
    [.lit d, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
     .lit 0, .lit 0] MapExpr.idM

def elabD (d f : Nat) : Circ := elabAt qbGadgets arrs f [] (callAt d)

def costAt (d f : Nat) : Option Cost := Circ.cost? [] arrs (elabD d f)

def fmt : Option Cost → String
  | none   => "none"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} meas={c.meas}"

/-- count occurrences of a `call` to `nm` in a circuit term. -/
def countCalls (nm : String) : Circ → Nat
  | .call n _ _      => if n == nm then 1 else 0
  | .cif _ b         => countCalls nm b
  | .ctrl _ b        => countCalls nm b
  | .embed _ b       => countCalls nm b
  | .ite _ a b       => countCalls nm a + countCalls nm b
  | .seq a b         => countCalls nm a + countCalls nm b
  | .forRange _ _ _ b => countCalls nm b
  | _                => 0

/-- the §15 fuel formula at `off = 0`. -/
def predicted (d : Nat) : Nat := 6 * d + 14

/-- structural census: how many of each interesting node survive in an elaborated term. -/
def census : Circ → (Nat × Nat × Nat × Nat)   -- (CX, forRange, ite, call)
  | .CX _ _          => (1, 0, 0, 0)
  | .call _ _ _      => (0, 0, 0, 1)
  | .forRange _ _ _ b =>
      let (a, r, i, c) := census b; (a, r + 1, i, c)
  | .ite _ x y       =>
      let (a1, r1, i1, c1) := census x
      let (a2, r2, i2, c2) := census y
      (a1 + a2, r1 + r2, i1 + i2 + 1, c1 + c2)
  | .seq x y         =>
      let (a1, r1, i1, c1) := census x
      let (a2, r2, i2, c2) := census y
      (a1 + a2, r1 + r2, i1 + i2, c1 + c2)
  | .cif _ b         => census b
  | .ctrl _ b        => census b
  | .embed _ b       => census b
  | _                => (0, 0, 0, 0)

def censusStr (c : Circ) : String :=
  let (a, r, i, k) := census c
  s!"CX={a} forRange={r} ite={i} call={k}"

end QROMFuelBoundary

-- (1) IS THE BODY SELF-RECURSIVE?  Measured off the parse, not the name.
open QROMFuelBoundary in
#eval show IO Unit from do
  match GadgetEnv.find qbGadgets "unaryQROMSegCoh" with
  | none => IO.println "NO SUCH GADGET"
  | some dd =>
    let n := countCalls "unaryQROMSegCoh" dd.body
    IO.println s!"params             = {dd.params}"
    IO.println s!"body.hasCall       = {dd.body.hasCall}"
    IO.println s!"SELF-calls in body = {n}"

-- (2) THE FUEL BOUNDARY: is under-fuel a `none` or a WRONG `some`?
open QROMFuelBoundary in
#eval show IO Unit from do
  for d in [0, 1, 2, 3] do
    IO.println s!"=== d = {d} | §15 predicted fuel (off=0) = {predicted d} | hasCall-free at? ==="
    let mut firstSome : Option Nat := none
    let mut firstGround : Option Nat := none
    for f in List.range 34 do
      let c := costAt d f
      let g := (elabD d f).hasCall
      if c.isSome && firstSome.isNone then firstSome := some f
      if !g && firstGround.isNone then firstGround := some f
      IO.println s!"    fuel {f}: {fmt c}   hasCall={g}"
    IO.println s!"  -> first fuel giving `some`      = {firstSome}"
    IO.println s!"  -> first fuel fully ground       = {firstGround}"
    IO.println s!"  -> cost at predicted fuel        = {fmt (costAt d (predicted d))}"
    IO.println s!"  -> cost at predicted fuel + 50   = {fmt (costAt d (predicted d + 50))}"

-- (3) THE CULPRIT: at d=1 fuel 9 the term is GROUND yet costs 12; at fuel 10 it costs 11.
--     A ground term's cost must not move with fuel, so census the survivors.
open QROMFuelBoundary in
#eval show IO Unit from do
  for (d, lo, hi) in [(1, 7, 11), (2, 13, 17)] do
    IO.println s!"=== d={d} structural census across the anomalous window ==="
    for f in List.range (hi - lo + 1) do
      let fu := lo + f
      IO.println s!"    fuel {fu}: {fmt (costAt d fu)}  |  {censusStr (elabD d fu)}"

-- (4) IS THE LOOP VARIABLE `j` LEFT FREE IN THE RESIDUAL CELL?
--     If the cost of a FIXED, call-free term moves when we bind `j` in the env, then `cost?` was
--     reading a free `j` as 0 — a WRONG `some`, not a refusal.
open QROMFuelBoundary in
#eval show IO Unit from do
  for (d, fu) in [(1, 8), (1, 9), (1, 10), (2, 15), (2, 16)] do
    let t := elabD d fu
    let base := Circ.cost? [] arrs t
    IO.println s!"d={d} fuel={fu}  env=[]      -> {fmt base}   ({censusStr t})"
    for jv in [0, 1, 2] do
      let r := fmt (Circ.cost? [("j", jv)] arrs t)
      IO.println s!"           env=[j:={jv}]  -> {r}"
