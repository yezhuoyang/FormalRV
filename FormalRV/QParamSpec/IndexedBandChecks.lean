import FormalRV.QParamSpec.Congr.RenameCongr
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Verifier.ProofGate

/-!
# Checks for mapped (indexed) bands in the spec language

This module proves how a mapped band `c[map k < n . position]` lays out its wires: `mapped_wires`
unfolds `Band.wires` for `Band.mapped`, with `mapped_length`, `mapped_zero` and `mapped_binder` as
consequences, and `range_wires` restates the wires of an ordinary range band. Its `#eval` checks run
the parser on mapped bands, require refusals for a quantum band in `given`, a classical band in a
quantum writer and a non-identifier binder, and parse the audited paper sources and the
parameter-dependent third-loop record selection with the mapped-band extension.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.IndexedBandChecks

open FormalRV.QParamSpec.CtxCongr FormalRV.QParamSpec.DefCongr FormalRV.QParamSpec.RenameCongr

theorem mapped_wires (de : DefEnv) (F : Nat) (c : Ctx) (sp : Space)
    (index : String) (count position : SExpr) :
    (Band.mapped sp index count position).wires de F c =
      (List.range (toN (SExpr.evalF de F c count))).map (fun k : Nat ↦
        (if sp == .c then c.recBase else 0) +
          toN (SExpr.evalF de F (c.withVar index (k : ℂ)) position)) := rfl

theorem mapped_length (de : DefEnv) (F : Nat) (c : Ctx) (sp : Space)
    (index : String) (count position : SExpr) :
    ((Band.mapped sp index count position).wires de F c).length =
      toN (SExpr.evalF de F c count) := by simp [mapped_wires]

theorem mapped_zero (de : DefEnv) (F : Nat) (c : Ctx) (sp : Space)
    (index : String) (position : SExpr) :
    (Band.mapped sp index (.lit 0) position).wires de F c = [] := by
  simp [mapped_wires, SExpr.evalF, toN, toI]

theorem mapped_binder (de : DefEnv) (F : Nat) (c : Ctx) (index : String) (count : SExpr) :
    (Band.mapped .q index count (.var index)).wires de F c =
      List.range (toN (SExpr.evalF de F c count)) := by
  simp [Band.wires, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toN, toI]

theorem range_wires (de : DefEnv) (F : Nat) (c : Ctx) (sp : Space) (lo hi : SExpr) :
    (Band.range sp lo hi).wires de F c =
      (List.range (toN (SExpr.evalF de F c hi) - toN (SExpr.evalF de F c lo))).map
        (fun j ↦ (if sp == .c then c.recBase else 0) + toN (SExpr.evalF de F c lo) + j) := rfl

#verify_clean mapped_wires
#verify_clean mapped_length
#verify_clean mapped_zero
#verify_clean mapped_binder
#verify_clean range_wires
#verify_clean CtxCongr.band_wires_congr
#verify_clean DefCongr.band_wires_defEnv_congr
#verify_clean RenameCongr.band_wires_rename

open FormalRV.QParamSpec.Parser in
#eval do
  let band ← IO.ofExcept (parseBand {} "c[map k < n . base + 3*k]")
  match band with
  | .mapped .c "k" (.var "n") (.add (.var "base") (.mul (.lit 3) (.var "k"))) => pure ()
  | _ => throw (IO.userError "mapped-band parser returned the wrong AST")
  let condition ← IO.ofExcept (parseGiven {} "c[map k < n . base + 3*k] = m")
  match condition with
  | (.mapped .c "k" (.var "n") _, .var "m") => pure ()
  | _ => throw (IO.userError "given did not preserve the mapped-band condition")
  match parseGiven {} "q[map k < n . k] = m" with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "given accepted a quantum band")
  match parseWriterAtom {} "|0⟩_c[map k < n . k]" with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "a quantum writer accepted a classical mapped band")
  match parseBand {} "c[map k+1 < n . k]" with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "mapped-band parser accepted a non-identifier binder")
  IO.println "Indexed-band parser checks passed."

end FormalRV.QParamSpec.IndexedBandChecks

open FormalRV.QParamSpec in
#eval show IO Unit from do
  let papers : List String := [
    "FormalRV/Audit/GidneyEkera2021/GE2021.prog",
    "FormalRV/Audit/CainXu2026/CainXu2026.prog",
    "FormalRV/Audit/Gidney2025/Gidney2025.prog"]
  for path in papers do
    let source ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path
    let specs ← IO.ofExcept (Parser.parseSpecFile source)
    let _ ← IO.ofExcept (FormalRV.QParamSpec.ProgParser.parseChecked source)
    IO.println s!"Audited source parses with mapped-band extension: {path}, {specs.specs.length} rows."
  let bandText := "c[map k < (W3a-2)*W3b + (W3a-2)*(ell+1) . " ++
    "if k < (W3a-2)*W3b then recBase+k-top else " ++
    "cb+(2^(2*w3)-2*w3-1)+((k-(W3a-2)*W3b)//(ell+1))*" ++
    "(W3b*(2^(2*w3)-2*w3+3*ell)+ell+1)+" ++
    "W3b*(2^(2*w3)-2*w3+3*ell)+(k-(W3a-2)*W3b)%(ell+1)-top]"
  let band ← IO.ofExcept (Parser.parseBand {} bandText)
  match band with
  | .mapped .c "k" _ (.iteCmp .lt _ _ _ _) => pure ()
  | _ => throw (IO.userError "third-loop mapped selection did not parse as specified")
  IO.println "Parameter-dependent third-loop record selection parses."
