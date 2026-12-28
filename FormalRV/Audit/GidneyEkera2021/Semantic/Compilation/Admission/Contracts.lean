import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Contracts

/-!
# GE2021 admission contracts

One `Contract` per gadget of `GE2021.prog`: a precondition on its formals, and a rank that
bounds its call depth.  `Q` is the quantum width (every gate and measured qubit lies below it)
and `D` the data width (every record lies in `[Q, D)`).  Every call is identity-placed, so every
precondition fixes the placement offset to `0`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Contracts`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission
open FormalRV.Audit.GidneyEkera2021.Compilation (geSourceGadgets)

variable (Q D : Nat)

variable (ae : ArrEnv)

/-! ## The obligations -/

/-- **A gadget meets its contract**: its body is admitted under its precondition, every call
in it discharged by the callee's contract below the gadget's rank. -/
abbrev GadgetOK (g : String) : Prop := GadgetK geSourceGadgets (SynthOK D ae) D ae
    (SharedGadgets.Compilation.Admission.K Q D) g

attribute [admission_library] FormalRV.Audit.GidneyEkera2021.Compilation.geSourceGadgets

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
