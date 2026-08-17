import FormalRV.Shor.Program.GE2021Paper

/-!
  ★ RE-MEASUREMENT: does every live `ge2021Unlookup` receive the SAME table slice as the
  `unaryQROMSegCoh` read it inverts, at the shipped `fullEnvG`?

  Method: walk the FROZEN program exactly as `Circ.instantiate` would — bind each gadget's params to
  its evaluated arguments, unroll every `forRange` at the concrete bound, take the `ite` branch the
  predicate selects — but instead of BUILDING a circuit, STOP at `unaryQROMSegCoh` /
  `ge2021Unlookup` and record the value of their own `"tOff"` parameter.

  The slice index is looked up BY PARAMETER NAME in the shipped gadget's `params`, not hard-coded,
  so a re-ordering of the argument list cannot make this measurement silently read the wrong slot.
-/

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper (ge2021FullShor fullEnvG)

abbrev genv : GadgetEnv := FormalRV.Shor.Program.GE2021Paper.env

/-- Value of gadget `n`'s parameter `p`, given the call's argument list and the caller's env. -/
def sliceOf (n : String) (args : List GExpr) (env : VarEnv) : Option Nat := do
  let d ← genv.find n
  let i ← d.params.idxOf? "tOff"
  let a ← args[i]?
  pure (a.eval env arrs)

/-- Ordered log of every `unaryQROMSegCoh` / `ge2021Unlookup` reached, with its own slice. -/
partial def walk (env : VarEnv) : Circ → List (String × Nat)
  | .call n args =>
      if n == "unaryQROMSegCoh" || n == "ge2021Unlookup" then
        [(n, (sliceOf n args env).getD 999999)]
      else
        match genv.find n with
        | some d => walk ((d.params.zip (args.map (fun e => e.eval env arrs))) ++ env) d.body
        | none   => []
  | .seq a b => walk env a ++ walk env b
  | .cif _ b => walk env b
  | .ctrl _ b => walk env b
  | .embed _ b => walk env b
  | .inv b => walk env b
  | .ite p a b => if p.eval env arrs then walk env a else walk env b
  | .forRange v lo hi b =>
      (List.range (hi.eval env arrs - lo.eval env arrs)).flatMap
        (fun k => walk ((v, lo.eval env arrs + k) :: env) b)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env arrs - lo.eval env arrs)).flatMap
        (fun k => walk ((v, lo.eval env arrs + k) :: env) b)
  | .forRangeDown v hi b =>
      (List.range (hi.eval env arrs)).flatMap
        (fun k => walk ((v, hi.eval env arrs - 1 - k) :: env) b)
  | _ => []

def sites : List (String × Nat) := walk fullEnvG ge2021FullShor

/-- Pair up consecutive (read, unlookup) entries and report agreement. -/
def pairs : List (Nat × Nat × Bool) :=
  let rec go : List (String × Nat) → List (Nat × Nat × Bool)
    | (a, ta) :: (b, tb) :: rest =>
        if a == "unaryQROMSegCoh" && b == "ge2021Unlookup" then
          (ta, tb, ta == tb) :: go rest
        else go ((b, tb) :: rest)
    | _ => []
  go sites

#eval s!"total sites logged           = {sites.length}"
#eval s!"reads                        = {(sites.filter (fun p => p.1 == "unaryQROMSegCoh")).length}"
#eval s!"unlookups                    = {(sites.filter (fun p => p.1 == "ge2021Unlookup")).length}"
#eval s!"the ordered log              = {sites}"
#eval s!"read/unlookup PAIRS          = {pairs.length}"
#eval s!"pairs (readSlice, unlSlice, agree) = {pairs}"
#eval s!"ALL PAIRS AGREE              = {pairs.all (·.2.2)}"
#eval s!"distinct slices exercised    = {(pairs.map (·.1)).eraseDups}"
#eval s!"nonzero slices among them    = {(pairs.map (·.1)).filter (· != 0) |>.length}"

/-- ⚠ NEGATIVE CONTROL: the same walk against a gadget env whose `gLaRunwayAt` drops `tOff` from the
unlookup call — i.e. the program as it stood BEFORE the repair.  If the measurement above cannot
tell that program from this one, it is measuring nothing. -/
def brokenGadgets : GadgetEnv :=
  { name := "gLaRunwayAt"
  , params := ["w","W","bits","gSep","pieceLen","addrBase","ancBase","ppLow","ppHigh","q"
              ,"ctrl","tOff","cb"]
  , doc := "PRE-REPAIR control: unlookup called WITHOUT the table slice"
  , body :=
      Circ.call "unaryQROMSegCoh"
        [ .var "w", .var "W", .var "addrBase", .var "ancBase"
        , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1))
                                      (.var "gSep")) (.var "pieceLen")), .lit 1
        , .var "gSep", .add (.var "pieceLen") (.lit 1)
        , .var "ctrl", .lit 0, .var "tOff", .var "cb" ]
      |>.seq (Circ.call "gRunwayAdd"
        [ .var "bits", .var "gSep", .var "pieceLen", .var "q" ])
      |>.seq (Circ.call "ge2021Unlookup"
        [ .var "W"
        , .add (.var "q") (.mul (.div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1))
                                      (.var "gSep")) (.var "pieceLen"))
        , .lit 1, .var "gSep", .add (.var "pieceLen") (.lit 1)
        , .var "w", .var "addrBase", .var "ppLow", .var "ppHigh", .lit 0 ]) } :: genv

def sliceOfB (n : String) (args : List GExpr) (env : VarEnv) : Option Nat := do
  let d ← brokenGadgets.find n
  let i ← d.params.idxOf? "tOff"
  let a ← args[i]?
  pure (a.eval env arrs)

partial def walkB (env : VarEnv) : Circ → List (String × Nat)
  | .call n args =>
      if n == "unaryQROMSegCoh" || n == "ge2021Unlookup" then
        [(n, (sliceOfB n args env).getD 999999)]
      else
        match brokenGadgets.find n with
        | some d => walkB ((d.params.zip (args.map (fun e => e.eval env arrs))) ++ env) d.body
        | none   => []
  | .seq a b => walkB env a ++ walkB env b
  | .cif _ b => walkB env b
  | .ctrl _ b => walkB env b
  | .embed _ b => walkB env b
  | .inv b => walkB env b
  | .ite p a b => if p.eval env arrs then walkB env a else walkB env b
  | .forRange v lo hi b =>
      (List.range (hi.eval env arrs - lo.eval env arrs)).flatMap
        (fun k => walkB ((v, lo.eval env arrs + k) :: env) b)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env arrs - lo.eval env arrs)).flatMap
        (fun k => walkB ((v, lo.eval env arrs + k) :: env) b)
  | .forRangeDown v hi b =>
      (List.range (hi.eval env arrs)).flatMap
        (fun k => walkB ((v, hi.eval env arrs - 1 - k) :: env) b)
  | _ => []

def sitesB : List (String × Nat) := walkB fullEnvG ge2021FullShor

def pairsB : List (Nat × Nat × Bool) :=
  let rec go : List (String × Nat) → List (Nat × Nat × Bool)
    | (a, ta) :: (b, tb) :: rest =>
        if a == "unaryQROMSegCoh" && b == "ge2021Unlookup" then
          (ta, tb, ta == tb) :: go rest
        else go ((b, tb) :: rest)
    | _ => []
  go sitesB

#eval s!"CONTROL pre-repair pairs     = {pairsB}"
#eval s!"CONTROL all agree (must be false) = {pairsB.all (·.2.2)}"
#eval s!"CONTROL mismatching sites    = {(pairsB.filter (fun p => !p.2.2)).length} of {pairsB.length}"

/-! ## ★ AND THE DECODE IS EXACT AT ALL 12 SLICES

Matching slice ARGUMENTS is necessary, not sufficient: `arrs` binds `Tbar` to
`tbarFamGE tSrc 1 2 10`, which recovers the slice as `row / 10`.  That only agrees with the row the
gadget emits — `tOff*(W*2^(w/2)) + i*2^(w/2) + l` — when `W * 2^(w/2) = 10`.  Checked directly. -/

open FormalRV.Shor.Program.GidneyPrograms (tSrc tbarGEAt)

def TbarOf (r : Nat) : Nat := ((arrs.find? (fun p => p.1 == "Tbar")).map (fun p => p.2 r)).getD 0

def strideG : Nat := (GExpr.var "W").eval fullEnvG arrs * 2 ^ ((GExpr.var "w").eval fullEnvG arrs / 2)

#eval s!"emitted stride W*2^(w/2) at fullEnvG = {strideG}  (arrs hard-codes rowsPerSlice = 10)"
#eval s!"decode exact at all 12 live slices  = {(pairs.map (fun p => p.1)).all (fun t =>
        (List.range strideG).all (fun r => TbarOf (t * strideG + r) == tbarGEAt tSrc 1 2 t r))}"
#eval s!"⚠ CONTROL at a WRONG stride (11): exact = {(pairs.map (fun p => p.1)).all (fun t =>
        (List.range strideG).all (fun r => TbarOf (t * 11 + r) == tbarGEAt tSrc 1 2 t r))}"
#eval s!"slice 32 fixup rows = {(List.range strideG).map (fun r => TbarOf (32 * strideG + r))}"
#eval s!"slice  0 fixup rows = {(List.range strideG).map (fun r => TbarOf r)}"
