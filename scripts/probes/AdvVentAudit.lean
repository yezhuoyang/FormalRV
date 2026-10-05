/-
  scripts/probes/AdvVentAudit.lean — ADVERSARIAL RE-MEASUREMENT of commit `1a80ee5a` (the vent-aim fix).

  Prices the SAME gadgets off BOTH the pre-fix and post-fix `.prog` text, read from disk, and
  compares each against an INDEPENDENT transcription of the `define` chain.  The point is not to
  reproduce the fixer's table: it is to check the two things a fixer's own table cannot show —
  (a) that the toffoli/t/meas columns did not move, and
  (b) that the THREE OTHER consumers of `cliffVent` (whose circuits did NOT change but whose
      price was tripled) still agree with their circuits.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/probes/AdvVentAudit.lean
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def idm : MapExpr := .gen (.var "#i")

/-! ### synthetic arrays — the identity under test must hold for EVERY table -/
def tanfSyn : Nat → Nat := fun z => (z * z * 11 + z * 7 + 3) % 65521
def tbarSyn : Nat → Nat := fun z => (z * z * 31 + z * 17 + 5) % 65521
def tbarSat : Nat → Nat := fun _ => 65535
def tbarSparse : Nat → Nat := fun z => if z % 5 == 0 then 1 else 0

/-! ### the `define` chain, transcribed from `Gidney2025.prog` lines 108-179 -/
def pcBelow (W a : Nat) : Nat := (List.range W).foldl (fun s i => s + (a >>> i) % 2) 0
def toffLk (a : Nat) : Nat := 2 ^ a - a - 1
def cliffPPTotal (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2
def cxTable (tanf : Nat → Nat) (a W tOff : Nat) : Nat :=
  (List.range (2 ^ a)).foldl (fun s S => s + pcBelow W (tanf (tOff + S))) 0
def cliffLk (tanf : Nat → Nat) (a W tOff : Nat) : Nat := cliffPPTotal a + cxTable tanf a W tOff
def toffVent (n : Nat) : Nat := toffLk (n / 2) + toffLk (n - n / 2)
def czVent (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  (List.range W).foldl (fun acc b =>
    acc + (List.range (2 ^ (n / 2))).foldl (fun a mL =>
      a + pcBelow (2 ^ (n - n / 2)) (tbar (tOff + b * 2 ^ (n / 2) + mL))) 0) 0
/-- OLD `cliffVent`: CZ priced at ONE. -/
def cliffVentOld (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  cliffPPTotal (n / 2) + cliffPPTotal (n - n / 2) + czVent tbar n W tOff
/-- NEW `cliffVent`: CZ priced at THREE (`crzCost 0 = {cliff := 3}`). -/
def cliffVentNew (tbar : Nat → Nat) (n W tOff : Nat) : Nat :=
  cliffPPTotal (n / 2) + cliffPPTotal (n - n / 2) + 3 * czVent tbar n W tOff
def cliffAdd (n : Nat) : Nat := 14 * n - 15
def cliffCmp (n : Nat) : Nat := 13 * n - 3
def cliffBack (bits p : Nat) : Nat := 2 * pcBelow (bits + 1) p + 14 * bits + 2

def toffL4Step (wW fW : Nat) : Nat := 2 * toffLk wW + 3 * fW + 1 + toffVent wW
def measL4Step (wW fW : Nat) : Nat := 2 * toffLk wW + 5 * fW + 4 + toffVent wW
def toffU3Step (wW ellW : Nat) : Nat := 2 * toffLk (2*wW) + 3 * ellW + 1 + toffVent (2*wW)
def measU3Step (wW ellW : Nat) : Nat := 2 * toffLk (2*wW) + 5 * ellW + 5 + toffVent (2*wW)

def cliffL4StepOld (tanf tbar : Nat → Nat) (wW fW tr tOff : Nat) : Nat :=
  2*wW + cliffLk tanf wW (fW+1) tOff + cliffAdd (fW+1) + 2*(fW+1) + cliffBack fW tr
  + cliffLk tanf wW (fW+1) (tOff + 2^wW) + cliffCmp (fW+1) + 2*(fW+1)
  + cliffVentOld tbar wW (fW+1) (tOff*4096)
def cliffL4StepNew (tanf tbar : Nat → Nat) (wW fW tr tOff : Nat) : Nat :=
  2*wW + cliffLk tanf wW (fW+1) tOff + cliffAdd (fW+1) + 2*(fW+1) + cliffBack fW tr
  + cliffLk tanf wW (fW+1) (tOff + 2^wW) + cliffCmp (fW+1) + 2*(fW+1)
  + cliffVentNew tbar wW (fW+1) (tOff*4096) + 3 * czVent tbar wW (fW+1) ((tOff + 2^wW)*4096)

def cliffU3StepOld (tanf tbar : Nat → Nat) (wW ellW md tOff vOff : Nat) : Nat :=
  4*wW + cliffLk tanf (2*wW) (ellW+1) tOff + cliffAdd (ellW+1) + 2*(ellW+1) + cliffBack ellW md + 3
  + cliffLk tanf (2*wW) (ellW+1) (tOff + 2^(2*wW)) + cliffCmp (ellW+1) + 2*(ellW+1)
  + cliffVentOld tbar (2*wW) (ellW+1) (vOff*4096)
def cliffU3StepNew (tanf tbar : Nat → Nat) (wW ellW md tOff : Nat) : Nat :=
  4*wW + cliffLk tanf (2*wW) (ellW+1) tOff + cliffAdd (ellW+1) + 2*(ellW+1) + cliffBack ellW md + 3
  + cliffLk tanf (2*wW) (ellW+1) (tOff + 2^(2*wW)) + cliffCmp (ellW+1) + 2*(ellW+1)
  + cliffVentNew tbar (2*wW) (ellW+1) (tOff*4096) + 3 * czVent tbar (2*wW) (ellW+1) ((tOff + 2^(2*wW))*4096)

def costOf (genv : GadgetEnv) (ae : ArrEnv) (env : VarEnv) (nm : String) (fuel : Nat)
    (args : List Nat) : IO (Option Cost) := do
  let c := elabAt genv ae fuel env (Circ.call nm (args.map GExpr.lit) idm)
  if c.hasCall then IO.println s!"    ⚠ {nm}: RESIDUAL CALL at fuel {fuel}"
  pure (Circ.cost? env ae c)

def fmt : Option Cost → String
  | none => "NONE"
  | some x => s!"toff={x.toff} t={x.t} cliff={x.cliff} rot={x.rot} meas={x.meas}"

def cliffOf : Option Cost → Nat | none => 0 | some x => x.cliff
def toffOf  : Option Cost → Nat | none => 0 | some x => x.toff
def tOf     : Option Cost → Nat | none => 0 | some x => x.t
def measOf  : Option Cost → Nat | none => 0 | some x => x.meas

def loadEnv (p : String) : IO (Option GadgetEnv) := do
  let txt ← FormalRV.ProgramSource.readText p
  match Exercise.Parser.parseChecked txt with
  | .error e => IO.println s!"  ✗ parseChecked REFUSED {p}: {e}"; pure none
  | .ok fl =>
      IO.println s!"  ✓ {p}: {fl.env.length} gadgets / {fl.specs.length} specs"
      pure (some fl.env)

def OLD := "C:/Users/yezhu/AppData/Local/Temp/claude/c--Users-yezhu-Documents-FormalRV/448b6f16-d487-4408-bbe2-3725f53b97f9/scratchpad/g25_old.prog"
def NEW := "FormalRV/Audit/Gidney2025/Gidney2025.prog"

def main : IO Unit := do
  IO.println "══ parse both texts ══"
  let some gOld ← loadEnv OLD | pure ()
  let some gNew ← loadEnv NEW | pure ()

  for (tbnm, tbar) in [("pseudo-random", tbarSyn), ("saturated", tbarSat), ("sparse", tbarSparse)] do
    let ae : ArrEnv := [("Tanf", tanfSyn), ("Tbar", tbar)]
    IO.println s!"\n╔════════ Tbar = {tbnm} ════════"

    IO.println "\n── §1 gLoop4Step ── (circuit CHANGED: a second `when` loop was added)"
    for (w4, f) in [(2, 4), (3, 6), (4, 5), (3, 10), (2, 7), (4, 3)] do
      let tOff := 4096; let accBase := 60
      let addrBase := accBase + 3*(f+2); let ppBase := addrBase + w4
      let args := [w4, f, 733, 0, accBase, addrBase, ppBase, 0, tOff, 0]
      let co ← costOf gOld ae [] "gLoop4Step" 400 args
      let cn ← costOf gNew ae [] "gLoop4Step" 400 args
      let fo := cliffL4StepOld tanfSyn tbar w4 f 733 tOff
      let fn := cliffL4StepNew tanfSyn tbar w4 f 733 tOff
      let czB := czVent tbar w4 (f+1) ((tOff + 2^w4)*4096)
      IO.println s!"  w4={w4} f={f}"
      IO.println s!"    OLD circ {fmt co}   |  OLD form cliff={fo}  {if cliffOf co == fo then "MATCH" else "*** MISMATCH ***"}"
      IO.println s!"    NEW circ {fmt cn}   |  NEW form cliff={fn}  {if cliffOf cn == fn then "MATCH" else "*** MISMATCH ***"}"
      IO.println s!"    Δtoff={toffOf cn - toffOf co}/{toffOf co - toffOf cn}  Δt={tOf cn - tOf co}/{tOf co - tOf cn}  Δmeas={measOf cn - measOf co}/{measOf co - measOf cn}  Δcliff={cliffOf cn - cliffOf co}  3*czVent(cubeB)={3*czB}  {if cliffOf cn - cliffOf co == 3*czB && cliffOf co ≤ cliffOf cn then "EXACT" else "*** NOT 3*czVent ***"}"
      IO.println s!"    spec toffL4Step={toffL4Step w4 f} measL4Step={measL4Step w4 f}  {if toffOf cn == toffL4Step w4 f && measOf cn == measL4Step w4 f then "toff/meas column GREEN" else "*** toff/meas column RED ***"}"

    IO.println "\n── §2 gUnloop3Step ── (circuit CHANGED; `ventOff` parameter REMOVED)"
    for (w3, ell) in [(1, 4), (2, 6), (2, 16), (3, 5), (1, 9)] do
      let tOff := 8192; let resBase := 66
      let helpBase := resBase + 3*(ell+2); let addrBase := helpBase + 3*(ell+2)
      let ppBase := addrBase + 2*w3
      let rOff := 2*(2^(2*w3) - 2*w3 - 1) + 5*ell + 5 + 2*(2^w3 - w3 - 1)
      -- OLD took `ventOff` between `tOff` and `rOff`; the old call sites passed `tOff` in HalfA.
      let argsOld := [w3, ell, 7, 0, resBase, addrBase, ppBase, helpBase, 2, 0, tOff, tOff, rOff, 0]
      let argsNew := [w3, ell, 7, 0, resBase, addrBase, ppBase, helpBase, 2, 0, tOff, rOff, 0]
      let co ← costOf gOld ae [] "gUnloop3Step" 400 argsOld
      let cn ← costOf gNew ae [] "gUnloop3Step" 400 argsNew
      let fo := cliffU3StepOld tanfSyn tbar w3 ell 7 tOff tOff
      let fn := cliffU3StepNew tanfSyn tbar w3 ell 7 tOff
      let czB := czVent tbar (2*w3) (ell+1) ((tOff + 2^(2*w3))*4096)
      IO.println s!"  w3={w3} ell={ell}"
      IO.println s!"    OLD circ {fmt co}   |  OLD form cliff={fo}  {if cliffOf co == fo then "MATCH" else "*** MISMATCH ***"}"
      IO.println s!"    NEW circ {fmt cn}   |  NEW form cliff={fn}  {if cliffOf cn == fn then "MATCH" else "*** MISMATCH ***"}"
      IO.println s!"    Δtoff={toffOf cn - toffOf co}/{toffOf co - toffOf cn}  Δt={tOf cn - tOf co}/{tOf co - tOf cn}  Δmeas={measOf cn - measOf co}/{measOf co - measOf cn}  Δcliff={cliffOf cn - cliffOf co}  3*czVent(cubeB)={3*czB}"
      IO.println s!"    spec toffU3Step={toffU3Step w3 ell} measU3Step={measU3Step w3 ell}  {if toffOf cn == toffU3Step w3 ell && measOf cn == measU3Step w3 ell then "toff/meas column GREEN" else "*** toff/meas column RED ***"}"

    IO.println "\n── §3 THE OTHER `cliffVent` CONSUMERS — circuits UNCHANGED, price TRIPLED ──"
    IO.println "    (a) `gUnloop3` tail vent: `cliffVent(2*w3, ell+1, vC*4096)`"
    for (w3, ell) in [(1, 3), (2, 4)] do
      let tOff := 8192; let ventC := 300; let ventA := 400
      let resBase := 66
      let helpBase := resBase + 3*(ell+2); let addrBase := helpBase + 3*(ell+2)
      let ppBase := addrBase + 2*w3
      let args := [w3, 3, 1, ell, 7, 0, resBase, addrBase, ppBase, helpBase, tOff, ventC, ventA, 0, 0]
      let co ← costOf gOld ae [] "gUnloop3" 900 args
      let cn ← costOf gNew ae [] "gUnloop3" 900 args
      IO.println s!"      w3={w3} ell={ell}  OLD {fmt co}"
      IO.println s!"                        NEW {fmt cn}   circuitΔcliff={cliffOf cn - cliffOf co}/{cliffOf co - cliffOf cn}"
      let vOldTail := cliffVentOld tbar (2*w3) (ell+1) (ventC*4096)
      let vNewTail := cliffVentNew tbar (2*w3) (ell+1) (ventC*4096)
      IO.println s!"        cliffVent(tail) OLD={vOldTail} NEW={vNewTail}  Δ={vNewTail - vOldTail}"

    IO.println "    (b) `tailAfterPrimes` vent: `cliffVent(w1, D, j*2^w1*4096)` inside `cliffTail`"
    for (w1, D, W1, mm) in [(2, 2, 2, 4), (3, 3, 2, 6)] do
      let env : VarEnv := [("P", 1), ("m", mm), ("D", D), ("w1", w1), ("W1", W1),
                           ("primeStride", 1), ("expBase", 0), ("dlogBase", mm),
                           ("addrBase", mm + 3*D + 4), ("ppBase", mm + 3*D + 4 + w1 + 2),
                           ("top", 4096), ("recTop", 4096)]
      let co ← costOf gOld ae env "tailAfterPrimes" 900 [0]
      let cn ← costOf gNew ae env "tailAfterPrimes" 900 [0]
      IO.println s!"      w1={w1} D={D} W1={W1}  OLD {fmt co}"
      IO.println s!"                            NEW {fmt cn}   circuitΔcliff={cliffOf cn - cliffOf co}/{cliffOf co - cliffOf cn}"
      let tailOld := (List.range W1).foldl (fun s j => s + 2*w1 + cliffVentOld tbar w1 D (j*2^w1*4096)) 0
      let tailNew := (List.range W1).foldl (fun s j => s + 2*w1 + cliffVentNew tbar w1 D (j*2^w1*4096)) 0
      IO.println s!"        Σ_j (2*w1 + cliffVent) OLD={tailOld} NEW={tailNew}"
