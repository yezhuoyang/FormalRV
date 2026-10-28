/-
Exports the gate-level circuit that the pass chain produces from `src` under the Clifford+T
policy and under truncation, for `simcirc.py`, into `compiler/_scratch/cliffordt/`.  Run from
the repository root:
`lake env lean --tstack=4000000 scripts/cliffordt/ExportCirc.lean`.
-/
import FormalRV.Descent.Passes.CliffordT.CliffordTPolicy
import FormalRV.Descent.Passes.Ground.GroundEndpoint
import FormalRV.Descent.Passes.Budget.BudgetCount

set_option maxRecDepth 100000
namespace ExportCirc
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamPPM.ToCirc

partial def ctor : Circ → List String
  | .seq a b => ctor a ++ ctor b
  | .cif _ b => "cif" :: ctor b
  | .embed _ b => "embed" :: ctor b
  | .ctrl _ b => "ctrl" :: ctor b
  | .X _ => ["X"] | .H _ => ["H"] | .Rz _ _ => ["Rz"] | .CX _ _ => ["CX"] | .CCX _ _ _ => ["CCX"]
  | .measure _ _ => ["measure"] | .skip => ["skip"] | .prim n _ => ["prim " ++ n]
  | .call n _ _ => ["call " ++ n] | .ite _ a b => "ite" :: ctor a ++ ctor b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => "loop" :: ctor b

/-- A 3-qubit QFT-like source with controlled rotations of depth up to 4. -/
def src : Circ :=
  .seq (.H (.lit 0)) (.seq (.ctrl (.lit 1) (.Rz (.lit 0) (.lit 3)))
    (.seq (.ctrl (.lit 2) (.Rz (.lit 0) (.lit 4))) (.seq (.H (.lit 1))
      (.ctrl (.lit 2) (.Rz (.lit 1) (.lit 3))))))

def pipeline (c : Circ) : Except String (Nat × Nat × Circ) := do
  let some T := compileK c | throw "compile fails"
  let some G := inst [] [] 50 [] (printed T) | throw "inst fails"
  let some G' := rsv (CliffordT.ctPolicy []) G | throw "rsv fails"
  let some (outs, b, _) := scopeL [] 100000 (.lit 0) [] G' | throw "scope fails"
  let some circ := toCircFresh (.lit 3) (.lit 100000) (.lit 400000) (QParamPPMAST.seqAll outs)
    | throw "alloc fails"
  return (countAll G, b.eval [] [], circ)

partial def emit : Circ → List String
  | .seq a b => emit a ++ emit b
  | .cif c b => [s!"IF {c.eval [] []}"] ++ emit b ++ ["END"]
  | .X q => [s!"X {q.eval [] []}"]
  | .H q => [s!"H {q.eval [] []}"]
  | .Rz q k => [s!"RZ {q.eval [] []} {k.eval [] []}"]
  | .CX a b => [s!"CX {a.eval [] []} {b.eval [] []}"]
  | .CCX a b t => [s!"CCX {a.eval [] []} {b.eval [] []} {t.eval [] []}"]
  | .measure q c => [s!"M {q.eval [] []} {c.eval [] []}"]
  | .skip => []
  | _ => ["UNSUPPORTED"]

def exportTo (path : String) (pol : Synthesis.Policy) (c : Circ) : IO Unit := do
  let some T := compileK c | IO.println "compile fails"
  let some G := inst [] [] 50 [] (printed T) | IO.println "inst fails"
  let some G' := rsv pol G | IO.println "rsv fails"
  let some (outs, b, _) := scopeL [] 100000 (.lit 0) [] G' | IO.println "scope fails"
  let some circ := toCircFresh (.lit 3) (.lit 100000) (.lit 400000) (QParamPPMAST.seqAll outs)
    | IO.println "alloc fails"
  IO.FS.createDirAll "compiler/_scratch/cliffordt"
  IO.FS.writeFile path (String.intercalate "
" (emit circ))
  IO.println s!"{path}: requests {countAll G}, sites {b.eval [] []}"

partial def reqs : QParamPPMAST → List (Nat × Bool × Nat)
  | .ppmRot neg P e _ _ _ _ _ => [(e.eval [] [], neg, P.length)]
  | .app a b => reqs a ++ reqs b
  | .cond _ b | .embed _ b => reqs b
  | .condNot _ b => reqs b
  | _ => []

def ratF (x : ℚ) : Float := Float.ofInt x.num / Float.ofNat x.den

#eval match compileK src with
  | none => IO.println "compile fails"
  | some T =>
    match inst [] [] 50 [] (printed T) with
    | none => IO.println "inst fails"
    | some G =>
      let rs := G.flatMap reqs
      let ct : List Float := rs.map fun (x : Nat × Bool × Nat) ↦
        let e := x.1; let neg := x.2.1; let w := x.2.2
        if w = 0 ∨ e ≤ 3 then (0 : Float) else match CliffordTCerts.cert e neg with
          | some c => ratF c.eps * 1e10
          | none =>
            let a := 3.141592653589793 / Float.pow 2 (Nat.toFloat e)
            (2 : Float) * Float.sin a * (Float.sin a + Float.cos a)
      let tr : List Float := rs.map fun (x : Nat × Bool × Nat) ↦
        let a := 3.141592653589793 / Float.pow 2 (Nat.toFloat x.1)
        (2 : Float) * Float.abs (Float.sin a) * (Float.abs (Float.sin a) + Float.abs (Float.cos a))
      IO.println s!"requests (depth, neg, axis weight): {rs}
ct eps per request (units of 1e-10): {ct}
sum ctEps (units of 1e-10) = {ct.foldl (· + ·) 0}; sum truncEps = {tr.foldl (· + ·) 0}"
#eval exportTo "compiler/_scratch/cliffordt/circ_ct.txt" (CliffordT.ctPolicy []) src
#eval exportTo "compiler/_scratch/cliffordt/circ_trunc.txt" Synthesis.truncate src

end ExportCirc
