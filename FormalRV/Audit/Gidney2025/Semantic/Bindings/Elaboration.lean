import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParam.Elab

/-!
# Shared elaboration bridge for the parsed Gidney2025 environment

This lemma is shared by semantic and resource proofs. It retains its original namespace and
signature, but no longer requires importing the resource derivation of `gOnePrime`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-- ★★ **AN ARGUMENT LIST MAY BE REPLACED BY ITS OWN LITERALISATION.**  `Circ.instantiate`'s
    `.call` arm reads `args` only through `args.map (fun e => .lit (e.eval env aenv))`, so a call
    whose arguments are `.var`s elaborates to the same term as the call whose arguments are the
    `.lit`s of their values.  ⚠ THE `find` HYPOTHESIS IS LOAD-BEARING: on the `none` branch the
    arm hands the call BACK unchanged, arguments and all, and the two sides differ. -/
theorem elab_call_lit_args {n : String} {d : GadgetDef} {aenv : ArrEnv} {f : Nat} {env : VarEnv}
    (h : GadgetEnv.find gGadgets n = some d) (args : List GExpr) {m : MapExpr}
    (hm : m.isId = true) (hr : isRev n = false := by rfl) :
    elabAt gGadgets aenv (f + 1) env (.call n args m)
      = elabAt gGadgets aenv (f + 1) env
          (.call n (args.map (fun e => GExpr.lit (e.eval env aenv))) m) := by
  rw [FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h args hm hr,
      FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h (args.map (fun e => GExpr.lit (e.eval env aenv))) hm hr]
  have hff : ((fun e => GExpr.lit (GExpr.eval env aenv e)) ∘
              (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)))
           = (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)) := by
    funext e; rfl
  simp only [List.map_map, hff]

end FormalRV.Audit.Gidney2025.ResourceProof
