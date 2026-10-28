import FormalRV.QParam.Elab

/-!
# Third-step argument expressions and bindings

This module defines the third step's argument expressions and natural argument bindings:
`HoareLoop3AdderReadout.callEnv` is the call's variable environment and `HoareLoop3CopyContract.args` the copy
call's argument list for either address half.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

open FormalRV.Shor.Program.GateLang

namespace HoareLoop3AdderReadout

def callEnv (v : String → Nat) : VarEnv :=
  [("ell", v "ell"), ("w3", v "w3"), ("helpBase", v "helpBase"), ("cb", v "cb"),
   ("modulus", v "modulus"), ("rslot", v "rslot"), ("dlogBase", v "dlogBase"),
   ("resBase", v "resBase"), ("addrBase", v "addrBase"), ("ppBase", v "ppBase"),
   ("j", v "j"), ("k", v "k"), ("tOff", v "tOff")]

end HoareLoop3AdderReadout

namespace HoareLoop3CopyContract

def args (high : Bool) : List GExpr := [.var "w3", .lit 3,
  .add (.add (.var (if high then "dlogBase" else "resBase"))
    (.mul (.lit 3) (.mul (.var (if high then "j" else "k")) (.var "w3")))) (.lit 1),
  .lit 1, if high then .add (.var "addrBase") (.var "w3") else .var "addrBase"]

end HoareLoop3CopyContract

end FormalRV.Audit.Gidney2025
