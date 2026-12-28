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
            faults                     : Φ~ = (1-q)·Φ + q·Ψ at every location, independently, Ψ any channel; Λ >= Σ q/(1-q)
            success                    : Pr[ P ]  ≥  exp(-Λ) * (b)
            shots                      : <= 1 / (exp(-Λ) * (b))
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

A paper program's block also states the obligations of its row under independent stochastic
faults (`faults`, `success`, `shots`, after `N_I`): every location of the run, whatever happened
before it, runs its ideal step with probability at least `1 - q`, `q` its rate, and otherwise any
channel; with `Λ` at least `Σ q/(1 - q)` over the run's locations, the row's outcome `Pr[ P ] ≥ b`
(`b` the source bound less the synthesis error) holds as `Pr[ P ] ≥ exp(-Λ) * (b)`, and the expected
number of runs up to the first one that meets `P` is at most `1 / (exp(-Λ) * (b))`.  Their
semantics is `FormalRV/Descent/Passes/Noise/LocatedStochastic.lean` (`FaultAs`, `fault_event_ge`)
and `Shor/OrderFinding/RepeatedRuns.lean` (`expected_shots_le`); each paper's `StochasticSuccess`
module proves them of its artifact.

The semantics is `FormalRV/Descent/Passes/Noise/LocatedNoise.lean` (`LocRates`, `LocNoise`,
`LocatedAs`); the counts' soundness is `FormalRV/Descent/Passes/Noise/NoiseRender.lean`.  This
module is the reader: `noiseOf` parses the block, and `qppm_noise_def` makes the parse of an
artifact's block a Lean constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.NoiseSurface

/-- **A parsed noise specification.** -/
structure NoiseSpec where
  /-- the rate declarations, verbatim -/
  rates : List String
  /-- the program's `pL` step count -/
  nL : SExpr
  /-- the program's `pT` step count -/
  nT : SExpr
  /-- the program's bound on its idle locations -/
  nI : SExpr
  /-- the stochastic fault model, verbatim, when the block states the fault-free obligations -/
  faults : Option String
  /-- the outcome `Pr[ P ] ≥ b` whose bound the `success` line multiplies by `exp(-Λ)` -/
  success : Option Outcomes
  /-- the bound `b` of `shots : <= 1 / (exp(-Λ) * (b))` -/
  shots : Option SExpr
  /-- the count functions `NL_g`, `NT_g` -/
  defs : DefEnv

/-- The rate declarations every paper artifact states. -/
def paperRates : List String :=
  ["measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)",
   "prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)",
   "idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)",
   "frame                      : Φ~ = Φ"]

/-- The stochastic fault model every paper artifact states. -/
def paperFaults : String :=
  "Φ~ = (1-q)·Φ + q·Ψ at every location, independently, Ψ any channel; Λ >= Σ q/(1-q)"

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

/-- `key : text`: the text, when the line is that key's. -/
def keyed (key : String) (l : String) : Option String :=
  if l.startsWith (key ++ " ") then
    match l.splitOn " : " with
    | k :: rest => if k.trimAscii.toString == key then some (" : ".intercalate rest) else none
    | [] => none
  else none

/-- `pre ++ x ++ post` gives `x`. -/
def between (pre post s : String) : Option String :=
  if s.startsWith pre && s.endsWith post && pre.length + post.length ≤ s.length then
    some ((s.drop pre.length).toString.dropEnd post.length).toString
  else none

/-- The fault-free obligations: the model, the outcome `Pr[ P ] ≥ b` of
`Pr[ P ]  ≥  exp(-Λ) * (b)`, and the bound `b` of `<= 1 / (exp(-Λ) * (b))`, which must be the
same `b`. -/
def faultsOf (pc : PCtx) (model success shots : String) :
    Except String (String × Outcomes × SExpr) := do
  let some (pr, b) := (match success.splitOn "  ≥  exp(-Λ) * (" with
      | [pr, rest] => (between "" ")" rest).map (pr, ·)
      | _ => none) | throw "expected `success : Pr[ P ]  ≥  exp(-Λ) * (b)`"
  let some b' := between "<= 1 / (exp(-Λ) * (" "))" shots
    | throw "expected `shots : <= 1 / (exp(-Λ) * (b))`"
  if b' != b then throw "the `shots` bound is not the `success` bound"
  let o ← parseOutcomes pc (SpecParse.normOps (pr ++ "  ≥  " ++ b))
  let e ← parseExpr pc (SpecParse.normOps b)
  return (model, o, e)

/-- **Parse the noise specification** of an artifact's text. -/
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
  -- the fault-free obligations, all three or none, right after `N_I`
  let parsed : Option String × Option Outcomes × Option SExpr × List String ← match ls.drop 7 with
    | f :: s :: sh :: more =>
        match keyed "faults" f, keyed "success" s, keyed "shots" sh with
        | some m, some su, some sh' => do
            let (m, o, e) ← faultsOf pc m su sh'
            pure (some m, some o, some e, more)
        | none, none, none => pure (none, none, none, ls.drop 7)
        | _, _, _ => throw "expected the three lines `faults`, `success`, `shots` together"
    | more =>
        if more.any (fun l ↦ (keyed "faults" l).isSome || (keyed "success" l).isSome ||
            (keyed "shots" l).isSome) then
          throw "expected the three lines `faults`, `success`, `shots` together"
        else pure (none, none, none, more)
  let (faults, success, shots, rest) := parsed
  let mut defs : DefEnv := []
  for l in rest do
    let r ← parseDefineHead ("define " ++ l)
    let body ← parseExpr pc (SpecParse.normOps r.body)
    defs := defs ++ [(r.name, { params := r.args.map (·.trimAscii.copy), second := [], body })]
  return ⟨rates, nL, nT, nI, faults, success, shots, defs⟩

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
  toExpr n := mkAppN (mkConst ``NoiseSpec.mk) #[toExpr n.rates, toExpr n.nL, toExpr n.nT,
    toExpr n.nI, toExpr n.faults, toExpr n.success, toExpr n.shots, toExpr n.defs]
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
-- No fault-free obligations in the sample.
#guard match noiseOf {} sample with
  | .ok n => n.faults.isNone && n.success.isNone && n.shots.isNone
  | .error _ => false

private def faultLines (b b' : String) : String :=
  "        faults                     : " ++ paperFaults ++ "\n" ++
  "        success                    : Pr[ c[0, 1) = 0 ]  ≥  exp(-Λ) * (" ++ b ++ ")\n" ++
  "        shots                      : <= 1 / (exp(-Λ) * (" ++ b' ++ "))\n"
private def faulted (b b' : String) : String :=
  sample.replace "        N_I = V\n" ("        N_I = V\n" ++ faultLines b b')

-- The three lines are read: the model verbatim, the outcome kept and its bound.
#guard match noiseOf {} (faulted "1/2 - e" "1/2 - e") with
  | .ok n => n.faults == some paperFaults && n.defs.length == 2 &&
      (match n.success, n.shots with
        | some (.prCmp _ (.lit 0) .ge (.sub _ (.var "e"))), some (.sub _ (.var "e")) => true
        | _, _ => false)
  | .error _ => false
-- A `shots` bound that is not the `success` bound is refused.
#guard !(noiseOf {} (faulted "1/2 - e" "1/2")).isOk
-- One of the three lines alone is refused.
#guard !(noiseOf {} (sample.replace "        N_I = V\n"
  ("        N_I = V\n        faults                     : " ++ paperFaults ++ "\n"))).isOk

end FormalRV.QParamSpecPPM.NoiseSurface
