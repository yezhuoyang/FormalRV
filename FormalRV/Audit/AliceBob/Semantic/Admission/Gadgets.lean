import FormalRV.Audit.AliceBob.Semantic.Admission.Contracts

/-!
# AliceBob admission: the five gadgets written for this program

Each of `abReduce`, `abUnreduce`, `abOnePrime`, `abPrimes` and `abApproxModexp` meets its contract
in `abGadgets` (`GadgetKP`): its body is admitted under its precondition, every call in it
discharged by the callee's contract in `ABK`. The proofs follow Gidney2025's
`Compilation/Admission/Loops` (`ok_loop2`, `ok_unloop2`) and `Compilation/Admission/Primes`
(`ok_onePrime`, `ok_primes`, `ok_approx`).

* `abReduce` and `abUnreduce` call `gLoop2Step` and `gUnloop2Step` on a `cl`-bit window at each of
  their `D - cl` steps. A step's wires end at `dlogBase + 3*(D - u)`, respectively
  `dlogBase + 3*(u + cl + 1)`, inside the dlog register, and its `2*cl - 1` records lie in the
  gadget's `(D-cl)*(D+cl-2)` (`reduce_rec`).
* `abOnePrime` calls the first loop, the reduction, the third and fourth loops, the reverse third
  loop and the inverse reduction with the record bases of `gOnePrime`, and `accYSwapG` twice on
  the wires `dlogBase + 3*cl + 1` and `dlogBase + 3*(D+1) + 1`, which are distinct and inside the
  dlog register because `cl ≤ D`.
* `abPrimes` and `abApproxModexp` are `gPrimes` and `gApproxModexp` with the calls `abOnePrime` and
  `abPrimes`.

No clause of the `requires` enters here: the preconditions are layout facts.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation.Admission
open FormalRV.Audit.AliceBob.Semantic (abGadgets)
open FormalRV.QParamSpecPPM

/-- The records of the reduction and of its inverse through step `u`: every step is on a `cl`-bit
window and writes `2*cl - 1` records. -/
theorem reduce_rec {u Dn cl : Nat} (hu : u < Dn - cl) (hcl : 2 ≤ cl) :
    u * (2 * cl - 1) + 2 * cl ≤ (Dn - cl) * (Dn + cl - 2) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, Dn = cl + u + 1 + t := ⟨Dn - cl - u - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, cl = c + 2 := ⟨cl - 2, by omega⟩
  have e1 : 2 * (c + 2) - 1 = 2 * c + 3 := by omega
  have e3 : c + 2 + u + 1 + t - (c + 2) = u + 1 + t := by omega
  have e4 : c + 2 + u + 1 + t + (c + 2) - 2 = 2 * c + u + t + 3 := by omega
  rw [e1, e3, e4]
  nlinarith

variable (Q D : Nat) (ae : ArrEnv)

/-- The reduction of the exponent meets the second loop's contract. -/
theorem ok_abReduce : GadgetKP abGadgets (SynthOK D ae) D ae (ABK Q D) "abReduce" := by
  ab_gadget_intro
  obtain ⟨rfl, hcl, hclD, hdb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro u hu
  have := reduce_rec hu hcl
  ab_call
  all_goals obl'

/-- The inverse reduction meets the reverse second loop's contract. -/
theorem ok_abUnreduce : GadgetKP abGadgets (SynthOK D ae) D ae (ABK Q D) "abUnreduce" := by
  ab_gadget_intro
  obtain ⟨rfl, hcl, hclD, hdb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro u hu
  have := reduce_rec hu hcl
  ab_call
  all_goals obl'

set_option maxHeartbeats 1000000 in
/-- The body of one prime meets `gOnePrime`'s contract. -/
theorem ok_abOnePrime : GadgetKP abGadgets (SynthOK D ae) D ae (ABK Q D) "abOnePrime" := by
  ab_gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h0 := mul_le_of_le (lk "w3") hpre.1.2.2.2.2.2.2.1
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (ab_call; all_goals obl')

/-- The loop over the primes meets `gPrimes`'s contract. -/
theorem ok_abPrimes : GadgetKP abGadgets (SynthOK D ae) D ae (ABK Q D) "abPrimes" := by
  ab_gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  have h1 := mul_step (pWE env) hk
  have h2 := mul_step (rsE env) hk
  simp only [pWE, rsE, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, r1W, l2W, l3W, r4W, u3W]
    at h1 h2
  ab_call
  all_goals obl'

/-- The approximate modexp meets `gApproxModexp`'s contract. -/
theorem ok_abApprox : GadgetKP abGadgets (SynthOK D ae) D ae (ABK Q D) "abApproxModexp" := by
  ab_gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (ab_call; all_goals obl')

#verify_clean reduce_rec
#verify_clean ok_abReduce
#verify_clean ok_abUnreduce
#verify_clean ok_abOnePrime
#verify_clean ok_abPrimes
#verify_clean ok_abApprox

end FormalRV.Audit.AliceBob.Semantic.Admission
