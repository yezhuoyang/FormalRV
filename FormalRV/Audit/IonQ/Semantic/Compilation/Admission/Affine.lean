import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Square
import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Gcd

/-!
# IonQ admission: the point addition

The masked addition and the point addition `iqAffineAdd` on the program's registers: its call
sites against the contracts of the tiers below, the fifteen gates of the phase fix under parities
of the lookups' cleared records, and its records within `bAff` (`Contracts.lenAffine`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addMask : GadgetOK Q D ae "iqAddMask" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 16000000 in
theorem ok_affineAdd : GadgetOK Q D ae "iqAffineAdd" := by
  gadget_start
  have hp := Nat.one_le_two_pow (n := u "wWin")
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  -- what is left: the lookups' last record (`e ≤ D + 1`), the records a parity reads, the body
  -- of a parity (a `CZ` on two wires, off the records it reads), and the phase lookup's step `k`
  -- of the budgets only the point addition's own is read here (`omega` is slow beside the others)
  all_goals (
    obtain ⟨-, -, -, hA⟩ := hB
    first
    | (clear hL
       refine Nat.le_trans ?_ (Nat.add_le_add_right (Rcd.out (by assumption)) 1)
       omega)
    | (rename_i r hr
       simp only [paritySel, List.mem_map, List.mem_filter, List.mem_range] at hr
       obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hr
       simp [nexpr_eval, hu] at hi ⊢
       arith)
    | (simp [parBodyOK, srcL, srcI, parLeaf, leafFree, leafWires,
         FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, paritySel, hu]
       refine ⟨?_, fun x hx ↦ Or.inr ?_⟩ <;> obl)
    | (rename_i k hk
       have F := mul_succ_le k (2 ^ (u "wWin" - 1)) (u "wWin" - 1) hk
       arith))

#verify_clean ok_addMask
#verify_clean ok_affineAdd

end FormalRV.Audit.IonQ.Compilation.Admission
