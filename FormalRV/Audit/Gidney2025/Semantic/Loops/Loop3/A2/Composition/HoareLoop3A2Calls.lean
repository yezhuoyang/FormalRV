import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings

/-!
# Parsed call closure of the A2 candidate

This module checks the parsed candidate's call closure. The A2 edit changes the parent, and all six
called gadgets elaborate in the candidate's gadget table `candidate` exactly as in `gGadgets`: the
cascade, the power product, the subtraction, the X-readout, the release and the add-back (`cascade`,
`product`, `subtract`, `readout`, `release`, `addback`). The equalities concern actual elaboration, not
a replacement interpreter or a source-name census.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Calls

open FormalRV.QParam FormalRV.Shor.Program.GateLang
open ResourceProof (gGadgets)

prog_env candidate from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

theorem cascade (G : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    elabAt candidate aenv (G + 32) env (.call "cxCascade" args .idM) =
      elabAt gGadgets aenv (G + 32) env (.call "cxCascade" args .idM) := by rfl

theorem product (G : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    elabAt candidate aenv (G + 32) env (.call "powerProduct" args .idM) =
      elabAt gGadgets aenv (G + 32) env (.call "powerProduct" args .idM) := by rfl

theorem subtract (G : Nat) (aenv : ArrEnv) (env : VarEnv) (bits cb : GExpr) :
    elabAt candidate aenv (G + 32) env (.call "gidneyModAddSub" [bits, cb] .idM) =
      elabAt gGadgets aenv (G + 32) env (.call "gidneyModAddSub" [bits, cb] .idM) := by rfl

theorem readout (G : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    elabAt candidate aenv (G + 32) env (.call "mxDescending" args .idM) =
      elabAt gGadgets aenv (G + 32) env (.call "mxDescending" args .idM) := by rfl

theorem release (G : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    elabAt candidate aenv (G + 32) env (.call "powerProductRelease" args .idM) =
      elabAt gGadgets aenv (G + 32) env (.call "powerProductRelease" args .idM) := by rfl

theorem addback (G : Nat) (aenv : ArrEnv) (env : VarEnv) (bits p rOff cb : GExpr) :
    elabAt candidate aenv (G + 32) env (.call "gidneyModAddBackRec" [bits, p, rOff, cb] .idM) =
      elabAt gGadgets aenv (G + 32) env
        (.call "gidneyModAddBackRec" [bits, p, rOff, cb] .idM) := by rfl

#verify_clean cascade
#verify_clean product
#verify_clean subtract
#verify_clean readout
#verify_clean release
#verify_clean addback

end FormalRV.Audit.Gidney2025.HoareLoop3A2Calls
