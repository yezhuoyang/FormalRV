import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailRow

/-!
★ **Gidney2025's `gLoop1` ROW AT ITS PARSED CALL** — the coherent `∀ i . ∀α` row
(`HoareLoop1Contract.parsed_contract`, bound to the parsed BODY) restated at a literal
`.call "gLoop1" args .idM`, for any caller arguments evaluating to the unit's formals, in the
shape the other Gidney rows carry (`HoareLoop4LoopCells.parsed_contract`,
`HoareUnloop3TopCells.parsed_contract`).  The call inlines the body at the parameter
substitution (`elab_call_idM`), and the substituted body lowers window by window to the same
command the `Block` is proved for (`HoareTailRow.iteration_instantiated_lower_parent`, the tail
row's own lowering of the first loop's call at its substituted body).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop1CallContract

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets gL1Req)
open HoareTailRow (loopParams loopSubst loop1_defines iteration_instantiated_lower_parent)

/-- ★ the parsed `gLoop1` call, at any caller arguments evaluating to its formals -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hD : 2 ≤ v "D") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = loopParams.map v) :
    (elabAt gGadgets aenv (G + 28) env (.call "gLoop1" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (HoareLoop1Lowering.command v aenv) := by
  obtain ⟨d, hd, hparams, hbody⟩ := loop1_defines
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      loopParams.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 27) env hd args rfl, hparams, hbody, hl]
  change (elabAt gGadgets aenv (G + 27) env
    (HoareLoop1Lowering.body.substE (loopSubst v))).toBaseCom aenv (v "dim") env 0 = _
  rw [HoareLoop1Lowering.body_shape]
  show (elabAt gGadgets aenv ((G + 26) + 1) env (.forRange "j" (.lit 0) (.lit (v "W1"))
    (HoareLoop1CopyContract.iteration.substE (loopSubst v)))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [HoareLoop1Lowering.command, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W1")
    (fun j _ ↦ iteration_instantiated_lower_parent G v j aenv env hD)


#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareLoop1CallContract
