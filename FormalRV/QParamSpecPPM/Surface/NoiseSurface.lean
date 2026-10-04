import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# The global noise specification of a `.qppm`, by location

A paper artifact declares, once for all its gadgets, the logical error at each kind of location of
the machine's run and the counts its program's logical error is charged for:

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …
            N_T = …
            N_I = …
            NL_g(params) = …
            NT_g(params) = …

`Φ~` is the machine's realisation of one instruction whose ideal channel is `Φ`: the ideal step
followed by a noise channel `N`, trace preserving and within `2·p` of the identity in the trace
norm on every state `ρ` of the whole machine, `p` the rate of the location's kind — `pL` for a
logical measurement or `|Y+>` preparation, `pT` for a distilled magic state.  An idle location (one
carrier for one round) carries such a noise channel of rate `pI`; a Pauli-frame update none.  `N_L`
counts the program's steps charged `pL` (those under a `when` included), `N_T` its magic states,
`N_I` bounds its idle locations; `NL_g`, `NT_g` are the counts of gadget `g`, and a synthesis
request of depth `d` is charged `synthBits[d]` and `tSynth[d]`.  The program's row then bounds its
logical error by its own term: `2 * (pL * N_L + pT * N_T + pI * N_I)` in the trace norm and
`pL * N_L + pT * N_T + pI * N_I` on an outcome probability, beside the synthesis error.

The semantics is `Descent/Passes/LocatedNoise.lean` (`LocRates`, `LocNoise`, `LocatedAs`); the counts' soundness
is `Descent/Passes/NoiseRender.lean`.  This module is the reader: `noiseOf` parses the block, and
`qppm_noise_def` makes the parse of an artifact's block a Lean constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.NoiseSurface

/-- ★ **A parsed noise specification.** -/
structure NoiseSpec where
  /-- the rate declarations, verbatim -/
  rates : List String
  /-- the program's `pL` step count -/
  nL : SExpr
  /-- the program's `pT` step count -/
  nT : SExpr
  /-- the program's bound on its idle locations -/
  nI : SExpr
  /-- the count functions `NL_g`, `NT_g` -/
  defs : DefEnv

/-- ★ The rate declarations every paper artifact states. -/
def paperRates : List String :=
  ["measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)",
   "prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)",
   "idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)",
   "frame                      : Φ~ = Φ"]

/-- The block: the `noise` line and its indented continuation, trimmed, the keyword dropped. -/
def blockLines (src : String) : List String := Id.run do
  let ls := (src.splitOn "\n").map (fun l ↦ l.replace "\r" "")
  let mut out : List String := []
  let mut inBlock := false
  for l in ls do
    if l.startsWith "noise" then
      inBlock := true
      out := out ++ [(l.drop 5).toString.trimAscii.toString]
    else if inBlock then
      if l.startsWith " " && !l.trimAscii.toString.isEmpty then
        out := out ++ [l.trimAscii.toString]
      else inBlock := false
  return out

/-- `name = e`: the right-hand side. -/
def valueOf (name : String) (l : String) : Option String :=
  if l.startsWith (name ++ " = ") then some (l.drop (name.length + 3)).toString else none

/-- ★ **Parse the noise specification** of an artifact's text. -/
def noiseOf (pc : PCtx) (src : String) : Except String NoiseSpec := do
  let ls := blockLines src
  if ls.isEmpty then throw "no `noise` block"
  let rates := ls.take 4
  let some nLt := (ls.drop 4).head? >>= valueOf "N_L" | throw "expected `N_L = …`"
  let some nTt := (ls.drop 5).head? >>= valueOf "N_T" | throw "expected `N_T = …`"
  let some nIt := (ls.drop 6).head? >>= valueOf "N_I" | throw "expected `N_I = …`"
  let nL ← parseExpr pc (SpecParse.normOps nLt)
  let nT ← parseExpr pc (SpecParse.normOps nTt)
  let nI ← parseExpr pc (SpecParse.normOps nIt)
  let mut defs : DefEnv := []
  for l in ls.drop 7 do
    let r ← parseDefineHead ("define " ++ l)
    let body ← parseExpr pc (SpecParse.normOps r.body)
    defs := defs ++ [(r.name, { params := r.args.map String.trim, second := [], body })]
  return ⟨rates, nL, nT, nI, defs⟩

def noiseOfFile (path : String) : IO NoiseSpec := do
  let src ← FormalRV.ProgramSource.readText path
  let f ← match FormalRV.QParamPPM.Parser.parseFile src with
    | .error e => throw <| IO.userError s!"{path}: {e}"
    | .ok f => pure f
  let pc ← match SpecParse.pctxOf f with
    | .error e => throw <| IO.userError s!"{path}: {e}"
    | .ok pc => pure pc
  match noiseOf pc src with
  | .error e => throw <| IO.userError s!"{path}: noise: {e}"
  | .ok n => return n

instance : ToExpr NoiseSpec where
  toExpr n := mkApp5 (mkConst ``NoiseSpec.mk) (toExpr n.rates) (toExpr n.nL) (toExpr n.nT)
    (toExpr n.nI) (toExpr n.defs)
  toTypeExpr := mkConst ``NoiseSpec

/-- `qppm_noise_def n from "…qppm"` declares `n : NoiseSpec` as the parse of that artifact's
`noise` block. -/
syntax (name := qppmNoiseDef) "qppm_noise_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qppmNoiseDef]
def elabQppmNoiseDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_noise_def $nm:ident from $path:str) => do
      let n ← liftM (m := IO) (noiseOfFile path.getString)
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        Lean.addAndCompile (.defnDecl {
          name, levelParams := [], type := mkConst ``NoiseSpec, value := toExpr n,
          hints := .abbrev, safety := .safe })
  | _ => throwUnsupportedSyntax

private def sample : String :=
  "params  n\n\nnoise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)\n" ++
  "        prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)\n" ++
  "        idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)\n" ++
  "        frame                      : Φ~ = Φ\n" ++
  "        N_L = Σ i < n . NL_g(i)\n        N_T = 3\n        N_I = V\n" ++
  "        NL_g(k) = 2 + synthBits[k]\n        NT_g(k) = 1\n\ngadget g(k):\n"

#guard (blockLines sample).length == 9
#guard match noiseOf {} sample with
  | .ok n => n.rates == paperRates && n.defs.length == 2 &&
      (match n.nL with | .sum "i" (.var "n") (.app "NL_g" [.var "i"]) => true | _ => false) &&
      (match n.nT, n.nI with | .lit 3, .var "V" => true | _, _ => false) &&
      (match n.defs.head? with
        | some ("NL_g", d) => d.params == ["k"] &&
            (match d.body with | .add (.lit 2) (.idx "synthBits" (.var "k")) => true | _ => false)
        | _ => false)
  | .error _ => false
-- No block, no specification.
#guard !(noiseOf {} "params n\n").isOk
-- A block without `N_I` (the product-form block) is refused.
#guard !(noiseOf {} (sample.replace "        N_I = V\n" "")).isOk

end FormalRV.QParamSpecPPM.NoiseSurface
