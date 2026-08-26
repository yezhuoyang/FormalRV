/-
  scripts/ProbeVentAim.lean — SCRATCH PROBE for the vent-aim audit.

  MEASURES, at several widths, the ELABORATED cost of `gLoop4Step` and `gUnloop3Step`, and the
  per-cube CZ census `czVent` that `70_Gidney2025.prog:113` defines.

  ⚠ Reads the `.prog` OFF DISK through `parseChecked` at RUN time, so it is never stale w.r.t. the
  artifact the way an `import` of `ResourceProof` would be.

  ⚠ THE ARRAYS ARE SYNTHETIC AND FIXED.  `FormalRV.Shor.Program.Gidney2025Direct` (which binds
  `Tbar` to `ventTbar`, the paper's transform) is NOT importable right now: `GidneyWeld.lean:463`
  fails a `#guard` in the committed tree, which is somebody else's red window.  Nothing measured
  here depends on WHICH bits are in the tables — the quantity under test is
  `Δcliff = czVent(n, W, <second cube>)`, an identity between the emitted CZs and the `define`,
  and it must hold for EVERY table.  A half-dense pseudo-random table is the sharper test:
  a saturated or empty one would make both sides agree for the wrong reason.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamSpec.Core
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def idm : MapExpr := .gen (.var "#i")

def tanfSyn : Nat → Nat := fun z => (z * z * 11 + z * 7 + 3) % 65521
def tbarSyn : Nat → Nat := fun z => (z * z * 31 + z * 17 + 5) % 65521
def tbarSat : Nat → Nat := fun _ => 65535

/-- `czVent(n, W, tOff)` transcribed from `70_Gidney2025.prog:113`. -/
def czVentAt (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  let kL := n / 2
  let kH := n - n / 2
  (List.range W).foldl (fun acc b =>
    acc + (List.range (2 ^ kL)).foldl (fun a mL =>
      a + (List.range (2 ^ kH)).foldl (fun s i =>
        s + (tbar (tOff + b * 2 ^ kL + mL) >>> i) % 2) 0) 0) 0

/-! ### The `define` chain, transcribed, so the WHOLE `clifford` line can be checked -- not just
    the delta.  ⚠ `-` is ℕ-monus in the DSL, and `Nat.sub` here is too. -/
def pcBelow (W a : Nat) : Nat := (List.range W).foldl (fun s i => s + (a >>> i) % 2) 0
def toffLk (a : Nat) : Nat := 2 ^ a - a - 1
def cliffPPTotal (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2
def cxTable (tanf : Nat → Nat) (a W tOff : Nat) : Nat :=
  (List.range (2 ^ a)).foldl (fun s S => s + pcBelow W (tanf (tOff + S))) 0
def cliffLk (tanf : Nat → Nat) (a W tOff : Nat) : Nat := cliffPPTotal a + cxTable tanf a W tOff
def cliffAdd (n : Nat) : Nat := 14 * n - 15
def cliffCmp (n : Nat) : Nat := 13 * n - 3
def cliffBack (bits p : Nat) : Nat := 2 * pcBelow (bits + 1) p + 14 * bits + 2

def costOf (genv : GadgetEnv) (ae : ArrEnv) (nm : String) (fuel : Nat) (args : List Nat) :
    IO (Option Cost) := do
  let c := elabAt genv ae fuel [] (Circ.call nm (args.map GExpr.lit) idm)
  if c.hasCall then IO.println s!"    ⚠ {nm}: RESIDUAL CALL at fuel {fuel}"
  pure (Circ.cost? [] ae c)

def show1 (tag : String) (c : Option Cost) : IO Unit :=
  match c with
  | none => IO.println s!"    {tag}: cost? = NONE"
  | some x => IO.println s!"    {tag}: toff={x.toff} t={x.t} cliff={x.cliff} rot={x.rot} meas={x.meas}"

def main : IO Unit := do
  let src ← SourceLoad.loadProg "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  match Exercise.Parser.parseChecked src with
  | .error e => IO.println s!"✗ parseChecked REFUSED: {e}"
  | .ok fl =>
    IO.println s!"✓ parseChecked OK — {fl.env.length} gadgets, {fl.specs.length} specs"
    let genv := fl.env
    for (tbnm, tbar) in [("pseudo-random", tbarSyn), ("saturated", tbarSat)] do
      let ae : ArrEnv := [("Tanf", tanfSyn), ("Tbar", tbar)]
      IO.println s!"\n╔══ Tbar = {tbnm} ══"
      IO.println "\n== gLoop4Step (w4 = vent address width, f+1 = vent bands) =="
      for (w4, f) in [(2, 4), (3, 6), (4, 5), (3, 10)] do
        let tOff := 4096            -- any cube base; cube B is `tOff + 2^w4`
        let accBase := 60
        let addrBase := accBase + 3 * (f + 2)
        let ppBase := addrBase + w4
        let c ← costOf genv ae "gLoop4Step" 400
                  [w4, f, 733, 0, accBase, addrBase, ppBase, 0, tOff, 0]
        IO.println s!"  -- w4={w4} f={f} tOff={tOff}"
        show1 "gLoop4Step" c
        let czA := czVentAt tbar w4 (f + 1) (tOff * 4096)
        let czB := czVentAt tbar w4 (f + 1) ((tOff + 2 ^ w4) * 4096)
        IO.println s!"    czVent[cube A]={czA}  czVent[cube B]={czB}"
        -- `cliffVent(n,W,t)` with the CZ priced at 3, then the SECOND cube's CZ layer.
        let cliffVentA := cliffPPTotal (w4 / 2) + cliffPPTotal (w4 - w4 / 2) + 3 * czA
        let line := 2 * w4 + cliffLk tanfSyn w4 (f + 1) tOff + cliffAdd (f + 1) + 2 * (f + 1)
                    + cliffBack f 733 + cliffLk tanfSyn w4 (f + 1) (tOff + 2 ^ w4)
                    + cliffCmp (f + 1) + 2 * (f + 1) + cliffVentA + 3 * czB
        IO.println s!"    cliffL4Step(CZ@3, two cubes) = {line}"
      IO.println "\n== gUnloop3Step (2·w3 = vent address width, ell+1 = vent bands) =="
      for (w3, ell) in [(1, 4), (2, 6), (2, 16), (3, 5)] do
        let tOff := 8192
        let resBase := 66
        let helpBase := resBase + 3 * (ell + 2)
        let addrBase := helpBase + 3 * (ell + 2)
        let ppBase := addrBase + 2 * w3
        let rOff := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * ell + 5 + 2 * (2 ^ w3 - w3 - 1)
        let c ← costOf genv ae "gUnloop3Step" 400
                  [w3, ell, 7, 0, resBase, addrBase, ppBase, helpBase, 2, 0, tOff, rOff, 0]
        IO.println s!"  -- w3={w3} ell={ell} tOff={tOff}"
        show1 "gUnloop3Step" c
        let n := 2 * w3
        let czA := czVentAt tbar n (ell + 1) (tOff * 4096)
        let czB := czVentAt tbar n (ell + 1) ((tOff + 2 ^ n) * 4096)
        IO.println s!"    czVent[cube A]={czA}  czVent[cube B]={czB}"
        let cliffVentA := cliffPPTotal (n / 2) + cliffPPTotal (n - n / 2) + 3 * czA
        let line := 4 * w3 + cliffLk tanfSyn n (ell + 1) tOff + cliffAdd (ell + 1) + 2 * (ell + 1)
                    + cliffBack ell 7 + 3 + cliffLk tanfSyn n (ell + 1) (tOff + 2 ^ n)
                    + cliffCmp (ell + 1) + 2 * (ell + 1) + cliffVentA + 3 * czB
        IO.println s!"    cliffU3Step(CZ@3, two cubes) = {line}"
