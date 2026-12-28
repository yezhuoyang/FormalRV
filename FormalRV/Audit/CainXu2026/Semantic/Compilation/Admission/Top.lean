import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Adders
import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Lookup
import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Qcla
import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.ModExp
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Contracts.HoareArithmeticAdmission
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTAdmission

/-!
# CainXu2026 admission: the library and the program

`libK`: every gadget of `CainXu2026.prog` meets its contract.  `main_admitted`: the program
body is admitted against the contracts at every parameter point whose layout meets the row's
`requires` (`TopGeometry`, the window and runway facts and the decoded lookup's fit, decoded from
the source), with the
quantum width `ctrlWire + 1` and a data width covering the record register.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission FormalRV.Audit.SharedGadgets.Admission
open FormalRV.Audit.CainXu2026.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

/-- A gadget the program never calls meets its `False` contract. -/
theorem ok_unused (g : String) (h : ∀ e o, ¬ (K Q D g).pre e o) : GadgetOK Q D ae g :=
  fun _ _ _ _ env off hp ↦ absurd hp (h env off)

include hQD in
theorem all_ok : ∀ g ∈ cxSourceGadgets.map (·.name), GadgetOK Q D ae g := by
  rw [show cxSourceGadgets.map (·.name) = ["qclaInitG", "qclaInitP", "qclaPLevel", "qclaGLevel",
    "qclaCLevel", "qclaPRounds", "qclaPRoundsInv", "qclaGRounds", "qclaGRoundsInv",
    "qclaCRounds", "qclaCRoundsInv", "qclaCarry", "qclaCarryInv", "qclaSumOut", "qclaSumIn",
    "qclaNotB", "qclaCompute", "qclaComputeInv", "qclaOutOfPlace", "qclaInPlace",
    "qclaInPlaceStd", "qclaOutOfPlaceStd", "qclaPieceAdd", "qclaRunwayAdd", "qclaPieceAddC",
    "qclaRunwayAddC", "hadamards", "cuccaroMAJ", "cuccaroUMA", "relocMajChain",
    "relocUmaChainRev", "relocAdder", "cPrepMasked", "cPrepConst", "ctrlAddConst",
    "addConstInto", "mulAccConst", "mulAccConstLow", "cxCascade", "accYSwapG",
    "mulInPlaceConst", "mulFromLowConst", "cosetPrepFromZero", "copyWindowTo",
    "decQROMCopies", "decQROMCopiesInv", "decQROMLevel", "decQROMUnlevel", "decQROMWrite",
    "decodedQROMSegCoh", "powerProduct", "powerProductRelease", "maskedPhaseParity",
    "cxPhaseFixup", "cxUnlookup", "cxLaRunwayAt", "cxLaAt", "cxMultiplyAdd", "cxMultiplication",
    "cxModExp", "cxIQFTRead", "cxIQFT", "cxExpMeasure"] from rfl]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨ok_initG Q D ae hQD, ok_initP Q D ae hQD, ok_pLevel Q D ae hQD, ok_gLevel Q D ae hQD,
    ok_cLevel Q D ae hQD, ok_pRounds Q D ae, ok_pRoundsInv Q D ae, ok_gRounds Q D ae,
    ok_gRoundsInv Q D ae, ok_cRounds Q D ae, ok_cRoundsInv Q D ae, ok_carry Q D ae,
    ok_carryInv Q D ae, ok_unused Q D ae _ (fun _ _ h ↦ h), ok_sumIn Q D ae hQD,
    ok_notB Q D ae hQD, ok_unused Q D ae _ (fun _ _ h ↦ h), ok_computeInv Q D ae,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_inPlace Q D ae, ok_unused Q D ae _ (fun _ _ h ↦ h),
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_unused Q D ae _ (fun _ _ h ↦ h),
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_pieceAddC Q D ae, ok_runwayAddC Q D ae,
    ok_hadamards Q D ae hQD, ok_MAJ Q D ae hQD, ok_UMA Q D ae hQD, ok_majChain Q D ae,
    ok_umaChain Q D ae, ok_relocAdder Q D ae, ok_cPrepMasked Q D ae hQD,
    ok_cPrepConst Q D ae hQD, ok_ctrlAddConst Q D ae, ok_addConstInto Q D ae,
    ok_mulAccConst Q D ae, ok_mulAccConstLow Q D ae, ok_cxCascade Q D ae hQD,
    ok_accYSwapG Q D ae, ok_unused Q D ae _ (fun _ _ h ↦ h), ok_mulFromLowConst Q D ae,
    ok_coset Q D ae, ok_copyWindow Q D ae hQD, ok_copies Q D ae hQD, ok_copiesInv Q D ae hQD,
    ok_level Q D ae hQD, ok_unlevel Q D ae hQD, ok_write Q D ae hQD, ok_decQrom Q D ae,
    ok_powerProduct Q D ae hQD,
    ok_powerProductRelease Q D ae hQD, ok_parity Q D ae hQD, ok_phaseFix Q D ae hQD,
    ok_unlookup Q D ae, ok_runwayAt Q D ae, ok_laAt Q D ae, ok_mulAdd Q D ae, ok_mult Q D ae,
    ok_modExp Q D ae, ok_iqftRead Q D ae hQD, ok_iqft Q D ae, ok_expMeas Q D ae⟩

include hQD in
/-- **The CainXu2026 library meets its admission contracts.** -/
theorem libK : LibK cxSourceGadgets (SynthOK D ae) D ae (K Q D) := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ cxSourceGadgets := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using List.find?_some hd
  exact all_ok Q D ae hQD g (hname ▸ List.mem_map_of_mem hmem) d hd R hR env off hpre

/-- The source's record span of the lookup-add chain, in the shape the program text evaluates
to. -/
theorem chain_eq (we wm W nm nw : Nat) :
    ResourceProof.measLaChainN we wm W nm nw = nm * (2 * nw * span (we + wm) W) := by
  have hX : ResourceProof.measLookupAddN (we + wm) W = span (we + wm) W := by
    unfold ResourceProof.measLookupAddN ResourceProof.qromN ResourceProof.measUnlookupN
      ResourceProof.measPPReleaseN ResourceProof.toffPPN ResourceProof.halfLoN
      ResourceProof.halfHiN span
    have := Nat.lt_two_pow_self (n := (we + wm) / 2)
    have := Nat.lt_two_pow_self (n := we + wm - (we + wm) / 2)
    have := Nat.one_le_two_pow (n := we + wm)
    omega
  unfold ResourceProof.measLaChainN
  rw [hX]
  ring

theorem par_two (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a

/-- **The program body is admitted against the contracts**, at every parameter point meeting
the row's layout. -/
theorem main_admitted (v : String → Nat) (env : VarEnv)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env ae = v name)
    (hg : HoareModExpInputLayout.TopGeometry v) (hpl : 2 < v "pieceLen")
    (hwin : v "numWinMul" * v "wMul" ≤ HoareModExpInput.registerWidth v)
    (hfitD : 2 ^ (v "wExp" + v "wMul" + 1) - 1 ≤ HoareModExpInput.registerWidth v)
    (hrun : 0 < v "wMul" ∧ 0 < v "wExp" ∧ v "W" ≤ v "bits")
    (hnE : v "nA" + v "ehL" ≤ v "numMults" * v "wExp")
    (hQ : Q = v "ctrlWire" + 1) (hD : v "ctrlWire" + 1 + v "recSlots" ≤ D) :
    ∀ R, dict cxSourceProgram = some R →
      AdmitL (CallK cxSourceGadgets ae (K Q D) (v "wExp" + v "wMul" + 12)) (SynthOK D ae) D ae
        env 0 R := by
  intro R hR
  obtain ⟨hcm, hpad, hgap, hpiece, hdw, hwa, haz, hzs, hso, hse, hec, hcc, hslots, hfit, hwidth⟩ :=
    hg
  obtain ⟨hwM, hwE, hW⟩ := hrun
  rw [hwidth] at hdw hwa haz hslots hwin hfitD
  simp only [ResourceProof.zoneStrideN, ResourceProof.halfLoN, ResourceProof.halfHiN] at hzs
  rw [chain_eq] at hslots
  simp only [span] at hslots
  have hP : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by
    rw [hgap]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  simp only [cxSourceProgram] at hR
  simp [dict, fuse] at hR
  subst hR
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  repeat' apply And.intro
  all_goals (try callk)
  all_goals (simp only [e "bits" (by decide), e "cm" (by decide),
    e "pBase" (by decide), e "accBase" (by decide), e "addBase" (by decide),
    e "wBase" (by decide), e "expWire" (by decide), e "numMults" (by decide), e "wExp" (by decide),
    e "ctrlWire" (by decide), e "wMul" (by decide), e "W" (by decide), e "gSep" (by decide),
    e "pieceLen" (by decide), e "addrZone" (by decide), e "recBase" (by decide),
    e "ancZone" (by decide), e "numWinMul" (by decide), e "nA" (by decide), e "ehL" (by decide)])
  all_goals (try (rcases par_two (v "numMults") with h | h <;>
    simp only [h, hP, zero_mul, one_mul, add_zero]))
  all_goals obl

end FormalRV.Audit.CainXu2026.Compilation.Admission
