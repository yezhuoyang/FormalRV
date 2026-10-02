import FormalRV.QParamSys.FromSys
import FormalRV.Verifier.ProofGate

/-! Reuse a saved gadget library only after comparing every field with the parsed caller file.
The command imports source data, not a resource certificate. It neither expands caller loops
nor constructs another copy of a saved gadget's instruction tree. Parsing is the same trusted
elaboration boundary as `sys_def`; subsequent resource proofs remain kernel checked.
-/
namespace FormalRV.QParamSpecSys.GadgetSourceReuse
open FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option autoImplicit false

def agrees (file : SysFile) (library : List SysGadget) : Bool :=
  !library.isEmpty && library.all (fun gadget ↦
    decide (file.gadgets.find? (fun actual ↦ actual.name == gadget.name) = some gadget))

/-- Successful reuse preserves the complete definition resolved at every saved name. -/
theorem preserves (file : SysFile) (library : List SysGadget)
    (accepted : agrees file library = true) (gadget : SysGadget) (member : gadget ∈ library) :
    file.gadgets.find? (fun actual ↦ actual.name == gadget.name) = some gadget := by
  simp only [agrees, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact accepted.2 gadget member

/-- Refuse an empty reuse claim so that a successful import always checks a gadget. -/
theorem nonempty (file : SysFile) (library : List SysGadget)
    (accepted : agrees file library = true) : library ≠ [] := by
  intro empty
  simp [agrees, empty] at accepted

open Lean Elab Command Term in
syntax "sys_reuse_gadgets " ident " from " str " using " term : command

open Lean Elab Command Term in
elab_rules : command
  | `(sys_reuse_gadgets $name:ident from $path:str using $input:term) => do
    let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString
    let .ok file := parseFile text | throwError "gadget reuse: source parse failed"
    liftTermElabM do
      let type := toTypeExpr (List SysGadget)
      let expression ← Term.elabTermEnsuringType input type
      Term.synthesizeSyntheticMVarsNoPostponing
      let expression ← instantiateMVars expression
      let library ← unsafe Meta.evalExpr (List SysGadget) type expression
      unless agrees file library do
        throwError "gadget reuse: empty library, missing name, or changed gadget definition"
      withOptions (Lean.Elab.async.set · false) do
        Lean.addAndCompile (.defnDecl {
          name := (← getCurrNamespace) ++ name.getId, levelParams := [], type,
          value := expression, hints := .regular 0, safety := .safe })
      logInfo m!"gadget reuse: all definition fields matched for {library.map (·.name)}"

#verify_clean agrees
#verify_clean preserves
#verify_clean nonempty
end FormalRV.QParamSpecSys.GadgetSourceReuse
