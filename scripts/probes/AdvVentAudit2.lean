/-
  scripts/probes/AdvVentAudit2.lean — THE PART THE FIXER'S TABLE DID NOT COVER.

  `cliffVent` has FOUR consumers.  Commit `1a80ee5a` tripled its `czVent` term and measured only
  the two whose CIRCUITS it also changed (`gLoop4Step`, `gUnloop3Step`).  This prices the other
  two — `gUnloop3`'s tail vent (inside `cliffU3`) and `tailAfterPrimes` (inside `cliffTail`) —
  against BOTH the old and the new closed form, off both texts.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/probes/AdvVentAudit2.lean
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def idm : MapExpr := .gen (.var "#i")
def tanfSyn : Nat → Nat := fun z => (z * z * 11 + z * 7 + 3) % 65521
def tbarSyn : Nat → Nat := fun z => (z * z * 31 + z * 17 + 5) % 65521
def tbarSat : Nat → Nat := fun _ => 65535

def pcBelow (W a : Nat) : Nat := (List.range W).foldl (fun s i => s + (a >>> i) % 2) 0
def toffLk (a : Nat) : Nat := 2 ^ a - a - 1
def cliffPPTotal (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2
def cxTable (tanf : Nat → Nat) (a W tOff : Nat) : Nat :=
  (List.range (2 ^ a)).foldl (fun s S => s + pcBelow W (tanf (tOff + S))) 0
def cliffLk (tanf : Nat → Nat) (a W tOff : Nat) : Nat := cliffPPTotal a + cxTable tanf a W tOff
def czVent (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  (List.range W).foldl (fun acc b =>
    acc + (List.range (2 ^ (n / 2))).foldl (fun a mL =>
      a + pcBelow (2 ^ (n - n / 2)) (tbar (tOff + b * 2 ^ (n / 2) + mL))) 0) 0
def cliffVentK (k : Nat) (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  cliffPPTotal (n / 2) + cliffPPTotal (n - n / 2) + k * czVent tbar n W tOff
def cliffAdd (n : Nat) : Nat := 14 * n - 15
def cliffCmp (n : Nat) : Nat := 13 * n - 3
def cliffBack (bits p : Nat) : Nat := 2 * pcBelow (bits + 1) p + 14 * bits + 2

/-- `cliffU3Step`, parameterised by the CZ price `k` (1 = old, 3 = new). -/
def cliffU3StepK (k : Nat) (tanf tbar : Nat → Nat) (wW ellW md tOff : Nat) : Nat :=
  4*wW + cliffLk tanf (2*wW) (ellW+1) tOff + cliffAdd (ellW+1) + 2*(ellW+1) + cliffBack ellW md + 3
  + cliffLk tanf (2*wW) (ellW+1) (tOff + 2^(2*wW)) + cliffCmp (ellW+1) + 2*(ellW+1)
  + cliffVentK k tbar (2*wW) (ellW+1) (tOff*4096) + k * czVent tbar (2*wW) (ellW+1) ((tOff + 2^(2*wW))*4096)
/-- OLD `cliffU3Step`: ONE vent, aimed at `vOff`, CZ at price 1. -/
def cliffU3StepOld (tanf tbar : Nat → Nat) (wW ellW md tOff vOff : Nat) : Nat :=
  4*wW + cliffLk tanf (2*wW) (ellW+1) tOff + cliffAdd (ellW+1) + 2*(ellW+1) + cliffBack ellW md + 3
  + cliffLk tanf (2*wW) (ellW+1) (tOff + 2^(2*wW)) + cliffCmp (ellW+1) + 2*(ellW+1)
  + cliffVentK 1 tbar (2*wW) (ellW+1) (vOff*4096)

def sumR (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun s i => s + f i) 0

/-- NEW `cliffU3`. -/
def cliffU3New (tanf tbar : Nat → Nat) (wW WA WB ellW md tOff vC : Nat) : Nat :=
  sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepK 3 tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + k)*2^(2*wW))))
  + sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepK 3 tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + WB + k)*2^(2*wW))))
  + (WA - 2)*4*(ellW+1) + 3*(ellW+1) + 4*wW + cliffVentK 3 tbar (2*wW) (ellW+1) (vC*4096)
/-- NEW SHAPE but the tail vent left at CZ price ONE — the control that says whether the
    tripling at THAT site was needed. -/
def cliffU3NewTail1 (tanf tbar : Nat → Nat) (wW WA WB ellW md tOff vC : Nat) : Nat :=
  sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepK 3 tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + k)*2^(2*wW))))
  + sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepK 3 tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + WB + k)*2^(2*wW))))
  + (WA - 2)*4*(ellW+1) + 3*(ellW+1) + 4*wW + cliffVentK 1 tbar (2*wW) (ellW+1) (vC*4096)
/-- OLD `cliffU3`. -/
def cliffU3Old (tanf tbar : Nat → Nat) (wW WA WB ellW md tOff vA vC : Nat) : Nat :=
  sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepOld tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + k)*2^(2*wW))
                                          (tOff + 2*((u+2)*(2*WB) + k)*2^(2*wW))))
  + sumR (WA - 2) (fun u => sumR WB (fun k =>
      cliffU3StepOld tanf tbar wW ellW md (tOff + 2*((u+2)*(2*WB) + WB + k)*2^(2*wW))
                                          (vA + 2^(2*wW) + ((u+2)*WB + k)*2^(2*wW))))
  + (WA - 2)*4*(ellW+1) + 3*(ellW+1) + 4*wW + cliffVentK 1 tbar (2*wW) (ellW+1) (vC*4096)

def cliffL1 (tanf : Nat → Nat) (WW wW mW DW tOff : Nat) : Nat :=
  sumR WW (fun j => 2*(min wW (mW - j*wW)) + cliffLk tanf wW DW (tOff + j*2^wW) + cliffAdd DW + 2*DW)
def cliffTailK (k : Nat) (tanf tbar : Nat → Nat) (W1 w1 m D tOff : Nat) : Nat :=
  cliffL1 tanf W1 w1 m D tOff + D + sumR W1 (fun j => 2*w1 + cliffVentK k tbar w1 D (j*2^w1*4096))

def costOf (genv : GadgetEnv) (ae : ArrEnv) (env : VarEnv) (nm : String) (fuel : Nat)
    (args : List Nat) : IO (Option Cost) := do
  let c := elabAt genv ae fuel env (Circ.call nm (args.map GExpr.lit) idm)
  if c.hasCall then IO.println s!"    ⚠ {nm}: RESIDUAL CALL at fuel {fuel}"
  pure (Circ.cost? env ae c)
def fmt : Option Cost → String
  | none => "NONE" | some x => s!"toff={x.toff} t={x.t} cliff={x.cliff} meas={x.meas}"
def cliffOf : Option Cost → Nat | none => 0 | some x => x.cliff

def loadEnv (p : String) : IO (Option GadgetEnv) := do
  let txt ← FormalRV.ProgramSource.readText p
  match Exercise.Parser.parseChecked txt with
  | .error e => IO.println s!"  ✗ REFUSED {p}: {e}"; pure none
  | .ok fl => IO.println s!"  ✓ {p}: {fl.env.length}g/{fl.specs.length}s"; pure (some fl.env)

def OLD := "C:/Users/yezhu/AppData/Local/Temp/claude/c--Users-yezhu-Documents-FormalRV/448b6f16-d487-4408-bbe2-3725f53b97f9/scratchpad/g25_old.prog"
def NEW := "FormalRV/Audit/Gidney2025/Gidney2025.prog"

def verdict (a b : Nat) : String := if a == b then "MATCH" else "*** MISMATCH ***"

def main : IO Unit := do
  let some gOld ← loadEnv OLD | pure ()
  let some gNew ← loadEnv NEW | pure ()
  for (tbnm, tbar) in [("pseudo-random", tbarSyn), ("saturated", tbarSat)] do
    let ae : ArrEnv := [("Tanf", tanfSyn), ("Tbar", tbar)]
    IO.println s!"\n╔════ Tbar = {tbnm} ════"
    IO.println "\n── §A `gUnloop3` WHOLE (its TAIL vent's price was tripled; tail circuit UNCHANGED)"
    for (w3, W3a, W3b, ell) in [(1, 3, 1, 3), (2, 3, 1, 4), (1, 4, 2, 3)] do
      let tOff := 8192; let ventC := 300; let ventA := 400
      let resBase := 66
      let helpBase := resBase + 3*(ell+2); let addrBase := helpBase + 3*(ell+2)
      let ppBase := addrBase + 2*w3
      let args := [w3, W3a, W3b, ell, 7, 0, resBase, addrBase, ppBase, helpBase,
                   tOff, ventC, ventA, 0, 0]
      let co ← costOf gOld ae [] "gUnloop3" 2000 args
      let cn ← costOf gNew ae [] "gUnloop3" 2000 args
      let fo := cliffU3Old tanfSyn tbar w3 W3a W3b ell 7 tOff ventA ventC
      let fn := cliffU3New tanfSyn tbar w3 W3a W3b ell 7 tOff ventC
      let f1 := cliffU3NewTail1 tanfSyn tbar w3 W3a W3b ell 7 tOff ventC
      IO.println s!"  w3={w3} W3a={W3a} W3b={W3b} ell={ell}"
      IO.println s!"    OLD circ {fmt co}  | OLD cliffU3 = {fo}   {verdict (cliffOf co) fo}"
      IO.println s!"    NEW circ {fmt cn}  | NEW cliffU3 = {fn}   {verdict (cliffOf cn) fn}"
      IO.println s!"    control: NEW shape with the TAIL vent left at CZ=1 → {f1}   {verdict (cliffOf cn) f1}"
    IO.println "\n── §B `tailAfterPrimes` (circuit UNCHANGED; `cliffTail`'s vent price tripled)"
    for (w1, D, W1, mm) in [(2, 2, 2, 4), (3, 3, 2, 6), (2, 3, 3, 6)] do
      let env : VarEnv := [("P", 1), ("m", mm), ("D", D), ("w1", w1), ("W1", W1),
                           ("primeStride", 1), ("expBase", 0), ("dlogBase", mm),
                           ("addrBase", mm + 3*D + 4), ("ppBase", mm + 3*D + 4 + w1 + 2),
                           ("top", 4096), ("recTop", 4096)]
      let cn ← costOf gNew ae env "tailAfterPrimes" 2000 [0]
      let fo := cliffTailK 1 tanfSyn tbar W1 w1 mm D 1
      let fn := cliffTailK 3 tanfSyn tbar W1 w1 mm D 1
      IO.println s!"  w1={w1} D={D} W1={W1} m={mm}   circ {fmt cn}"
      IO.println s!"    OLD cliffTail (CZ@1) = {fo}   {verdict (cliffOf cn) fo}"
      IO.println s!"    NEW cliffTail (CZ@3) = {fn}   {verdict (cliffOf cn) fn}"
