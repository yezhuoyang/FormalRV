import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Gadgets
import FormalRV.Audit.Textbook.Semantic.Compilation.EndpointCT

/-!
# Textbook Shor admission: the library, the program, and the endpoint at every parameter point

`libK`: every gadget of the control-eliminated unit meets its contract.  `main_admitted`: the
program body is admitted against the contracts at every parameter point with `4·bits + 6 ≤ rec`,
the quantum width `rec + m` and a data width covering the `m` records.
`elaborated_admitted` states it for the unit control elimination produces, to call depth 9.

`vanilla_endpoint_ct_of_layout` then discharges the admission hypothesis of `vanilla_endpoint_ct`:
at every such point the channel of `Textbook.qppm` is an observable capsule for the
control-eliminated program's, within the Clifford+T budget.

The row's `requires` states `m + 4·bits + 3 ≤ rec`, three wires fewer than control elimination
uses: the copied control, its scratch and the outer control sit on wires `m + 4·bits + 3`,
`+ 4` and `+ 5`.  They are below `rec + m` because `3 ≤ m`, which the row's own guard gives
(`four_le_exponent`: an element `a ≠ 1` below `N` and `N² < 2^m` force `4 ≤ m`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps)
open FormalRV.Examples.Shor.Compilation (elaborated witness)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem all_ok : ∀ g ∈ vaLib.map (·.name), GadgetOK Q D ae g := by
  rw [show vaLib.map (·.name) = ["nparH", "modMulMCP", "modMulInPlace", "modMulConst", "cAddModN",
    "condAdd", "adder", "majChain", "MAJ", "umaChainRev", "UMA", "compareConst", "condSub",
    "ctrlCompare", "qftInv", "swapW", "measurePhase", "qubitSwap", "revRegSwap", "encodeAdapter",
    "prepMasked", "prepConst", "swapAccMult", "majChainInv", "MAJinv", "!ctl!swapAccMult",
    "!ctl!ctrlCompare", "!ctl!condSub", "!ctl!MAJinv", "!ctl!majChainInv", "!ctl!prepConst",
    "!ctl!compareConst", "!ctl!UMA", "!ctl!umaChainRev", "!ctl!MAJ", "!ctl!majChain",
    "!ctl!adder", "!ctl!prepMasked", "!ctl!condAdd", "!ctl!cAddModN", "!ctl!modMulConst",
    "!ctl!modMulInPlace", "!ctl!qubitSwap", "!ctl!revRegSwap", "!ctl!encodeAdapter",
    "!ctl!modMulMCP"] from rfl]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨ok_nparH Q D ae hQD, gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), ok_qftInv Q D ae hQD, ok_swapW Q D ae hQD,
    ok_measurePhase Q D ae, gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), ok_swapAccMult Q D ae, ok_ctrlCompare Q D ae hQD,
    ok_condSub Q D ae, ok_MAJinv Q D ae hQD, ok_majChainInv Q D ae, ok_prepConst Q D ae hQD,
    ok_compareConst Q D ae hQD, ok_UMA Q D ae hQD, ok_umaChainRev Q D ae, ok_MAJ Q D ae hQD,
    ok_majChain Q D ae, ok_adder Q D ae, ok_prepMasked Q D ae hQD, ok_condAdd Q D ae,
    ok_cAddModN Q D ae hQD, ok_modMulConst Q D ae, ok_modMulInPlace Q D ae,
    ok_qubitSwap Q D ae hQD, ok_revRegSwap Q D ae, ok_encodeAdapter Q D ae,
    ok_modMulMCP Q D ae hQD⟩

include hQD in
/-- ★★★ **The control-eliminated library meets its admission contracts.** -/
theorem libK : LibKP vaLib (SynthOK D ae) D ae (K Q D) :=
  libKP_of_names (all_ok Q D ae hQD)

/-- ★★★ **The program body is admitted against the contracts**, at every parameter point whose
record base leaves room for the three wires control elimination adds. -/
theorem main_admitted (env : VarEnv) (m bits rec : Nat)
    (hm : (GExpr.var "m").eval env ae = m) (hb : (GExpr.var "bits").eval env ae = bits)
    (hr : (GExpr.var "rec").eval env ae = rec)
    (hQ : Q = rec + m) (hrec : 4 * bits + 6 ≤ rec) (hD : rec + m + m ≤ D) :
    ∀ R, dict vaMain = some R →
      AdmitL (CallKP vaLib ae (K Q D) 9) (SynthOK D ae) D ae env 0 R := by
  intro R hR
  simp only [vaMain] at hR
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  have em : lk "m" = m := by simpa [nexpr_eval] using hm
  have eb : lk "bits" = bits := by simpa [nexpr_eval] using hb
  have er : lk "rec" = rec := by simpa [nexpr_eval] using hr
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl
  all_goals (first | (callk; all_goals obl) | (callk_shift; all_goals obl))

/-- ★★★★ **The control-eliminated program is admitted at every such parameter point**, to call
depth 9: the hypothesis `vanilla_endpoint_ct` takes. -/
theorem elaborated_admitted (env : VarEnv) (m bits rec : Nat)
    (hm : (GExpr.var "m").eval env ae = m) (hb : (GExpr.var "bits").eval env ae = bits)
    (hr : (GExpr.var "rec").eval env ae = rec)
    (hrec : 4 * bits + 6 ≤ rec) (hD : rec + m + m ≤ D) :
    ∀ R, dict elaborated.2 = some R →
      AdmitL (AdmitCall elaborated.1 (SynthOK D ae) D ae 9) (SynthOK D ae) D ae env 0 R := by
  rw [lib_eq, main_eq]
  intro R hR
  exact admit_of_contractsP (libK (rec + m) D ae (by omega)) 9 env 0 R
    (main_admitted (rec + m) D ae env m bits rec hm hb hr rfl hrec hD R hR)

/-- ★ **The row's guard gives four exponent qubits**: an element `a ≠ 1` below `N`, and
`N² < 2^m`. -/
theorem four_le_exponent {a N m : Nat} (ha : 0 < a) (haN : a < N) (ha1 : a % N ≠ 1)
    (hN : N ^ 2 < 2 ^ m) : 4 ≤ m := by
  rw [Nat.mod_eq_of_lt haN] at ha1
  have h3 : 3 ≤ N := by omega
  have h9 : 9 ≤ N ^ 2 := by nlinarith
  by_contra hlt
  have hm : m ≤ 3 := by omega
  have : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hm
  omega

/-- ★★★★ **`Textbook.qppm` under the Clifford+T policy, at every parameter point of the row's
layout.**  With the row's `m + 4·bits + 3 ≤ rec` and `3 ≤ m`, the data width `rec + 2·m` and any
layout it fits, the artifact's channel is an observable capsule for the control-eliminated
program's, within the certified Clifford+T budget. -/
theorem vanilla_endpoint_ct_of_layout :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      vaArtifact.gadgets = printedLib L ∧ vaArtifact.prog = printed T ∧
      ∀ (ae : ArrEnv) (dim Bmax Rmax ab mb ma : Nat) (env : VarEnv) (m bits rec : Nat),
        (GExpr.var "m").eval env ae = m → (GExpr.var "bits").eval env ae = bits →
        (GExpr.var "rec").eval env ae = rec →
        3 ≤ m → m + 4 * bits + 3 ≤ rec →
        rec + m + m ≤ ab → ab + Bmax ≤ mb → mb + Rmax ≤ ma → ma < dim →
        Endpoint elaborated.1 (ctPolicy ae) (ctEps ae) L ae dim (rec + m + m) Bmax Rmax ab mb ma
          env elaborated.2 T := by
  obtain ⟨L, T, hG, hP, hend⟩ := vanilla_endpoint_ct
  refine ⟨L, T, hG, hP, ?_⟩
  intro ae dim Bmax Rmax ab mb ma env m bits rec hm hb hr h3 hrec hD hA hR hM
  exact hend ae dim (rec + m + m) Bmax Rmax ab mb ma env 9 hD hA hR hM
    (elaborated_admitted (rec + m + m) ae env m bits rec hm hb hr (by omega) le_rfl)

/-- Anti-vacuity: the unit's witness point (`m=4, bits=3, rec=19`) meets the hypotheses on the
parameters. -/
theorem witness_meets_layout :
    (GExpr.var "m").eval witness [] = 4 ∧ (GExpr.var "bits").eval witness [] = 3 ∧
      (GExpr.var "rec").eval witness [] = 19 ∧ 3 ≤ 4 ∧ 4 + 4 * 3 + 3 ≤ 19 := by
  decide

#verify_clean libK
#verify_clean main_admitted
#verify_clean elaborated_admitted
#verify_clean four_le_exponent
#verify_clean vanilla_endpoint_ct_of_layout

end FormalRV.Audit.Vanilla.Compilation.Admission
