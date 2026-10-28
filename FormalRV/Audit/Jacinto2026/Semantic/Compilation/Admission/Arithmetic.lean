import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Contracts
import FormalRV.Audit.Jacinto2026.Semantic.Composition.AdderLower

/-!
# Jacinto2026 admission: the measured adder

The inlined adder's wires are `jcTri(tB, yB, cB)` at `3i`, `3i + 1`, `3i + 2`: `tB + i`, `yB + i`,
`cB + i` (`Driver.div3_*`).  The carry tail is a leaf; the adder calls it at its own record base.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.Jacinto2026.Compilation
open FormalRV.Audit.Jacinto2026.Driver (div3_1 div3_2)

variable (Q D : Nat) (ae : ArrEnv)

theorem ok_carryTail : GadgetOK Q D ae "jcCarryTail" := by
  gadget_intro
  obtain ⟨rfl, h1, hn, hy, hc, hyc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

theorem ok_adder : GadgetOK Q D ae "jcAdder" := by
  gadget_intro
  obtain ⟨rfl, h2, hn, ht, hy, hc, hty, htc, hyc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, div3_1, div3_2]
  obl
  callk
  all_goals omega

end FormalRV.Audit.Jacinto2026.Compilation.Admission
