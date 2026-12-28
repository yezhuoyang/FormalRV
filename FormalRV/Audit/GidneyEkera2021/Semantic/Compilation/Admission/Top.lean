import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Adders
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Lookup
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.ModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq

/-!
# GE2021 admission: the library and the program

`libK`: every gadget of `GE2021.prog` meets its contract.  `main_admitted`: the program body is
admitted against the contracts at every parameter point whose layout meets the row's `requires`
(`Runway.RwTopReq`, decoded from the source by the audit's own decoder), with the quantum width
`ctrl + 1` and a data width covering the record register.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Audit.SharedGadgets FormalRV.Audit.SharedGadgets.Compilation.Admission
open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission FormalRV.Audit.SharedGadgets.Admission
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

/-- A gadget the program never calls meets its `False` contract. -/
theorem ok_unused (g : String) (h : ∀ e o, ¬ (K Q D g).pre e o) : GadgetOK Q D ae g :=
  fun _ _ _ _ env off hp ↦ absurd hp (h env off)

include hQD in
theorem all_ok : ∀ g ∈ geSourceGadgets.map (·.name), GadgetOK Q D ae g := by
  rw [show geSourceGadgets.map (·.name) = ["cosetPrepFromZero", "gePrepareRunways",
    "geInsertRunways", "geInsertRunway", "geShiftUp", "geSubRunway", "mulInPlaceConst",
    "mulAccConst", "mulAccConstLow", "mulFromLowConst", "ctrlAddConst", "addConstInto",
    "cPrepMasked", "cPrepConst", "cxCascade", "accYSwapG", "relocAdder", "relocMajChain",
    "relocUmaChainRev", "cuccaroMAJ", "cuccaroUMA", "hadamards", "holdCtrl", "gModExpIdealLoaded",
    "gMultiplicationRwLoaded", "gMultiplyAddRwLoaded", "gLaRwAtLoaded", "copyWindowTo",
    "geFoldOne", "geUnfoldOne", "geFoldRunways", "geUnfoldRunways", "geCopyFoldedWindow",
    "gLaRunwayAt", "gRunwayAdd", "unaryQROMSegCoh", "ge2021UnlookPhaseup", "maskedPhaseParity",
    "ge2021Unlookup", "powerProduct", "powerProductRelease", "gIdealIQFT", "gIdealIQFTRead",
    "gExpAllMeasure", "readout"] from rfl]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨ok_coset Q D ae, ok_prepareRunways Q D ae, ok_insertRunways Q D ae,
    ok_insertRunway Q D ae, ok_shiftUp Q D ae, ok_subRunway Q D ae,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_mulAccConst Q D ae,
    ok_mulAccConstLow Q D ae, ok_mulFromLowConst Q D ae, ok_ctrlAddConst Q D ae,
    ok_addConstInto Q D ae, ok_cPrepMasked Q D ae hQD, ok_cPrepConst Q D ae hQD,
    ok_cxCascade Q D ae hQD, ok_accYSwapG Q D ae, ok_relocAdder Q D ae, ok_majChain Q D ae,
    ok_umaChain Q D ae, ok_MAJ Q D ae hQD, ok_UMA Q D ae hQD, ok_hadamards Q D ae hQD,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_modExp Q D ae, ok_mult Q D ae, ok_mulAdd Q D ae,
    ok_laRwAt Q D ae, ok_copyWindow Q D ae hQD, ok_foldOne Q D ae, ok_unfoldOne Q D ae,
    ok_foldRunways Q D ae, ok_unfoldRunways Q D ae, ok_copyFolded Q D ae hQD,
    ok_runwayAt Q D ae, ok_runwayAdd Q D ae,
    ok_qrom Q D ae hQD, ok_phaseup Q D ae hQD, ok_parity Q D ae hQD, ok_unlookup Q D ae,
    ok_powerProduct Q D ae hQD, ok_powerProductRelease Q D ae hQD, ok_iqft Q D ae,
    ok_iqftRead Q D ae hQD, ok_expMeas Q D ae, ok_readout Q D ae⟩

include hQD in
/-- **The GE2021 library meets its admission contracts.** -/
theorem libK : LibK geSourceGadgets (SynthOK D ae) D ae (K Q D) := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ geSourceGadgets := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using List.find?_some hd
  exact all_ok Q D ae hQD g (hname ▸ List.mem_map_of_mem hmem) d hd R hR env off hpre

/-- The source's record span of one lookup-add, in the shape the program text evaluates to. -/
theorem chain_eq (we wm W nm nw : Nat) :
    ResourceProof.measLaChainN we wm W nm nw =
      2 * nm * nw * (2 ^ (we + wm) - 1 + W + (2 ^ ((we + wm) / 2) - (we + wm) / 2 - 1) +
        (2 ^ (we + wm - (we + wm) / 2) - (we + wm - (we + wm) / 2) - 1)) := by
  unfold ResourceProof.measLaChainN ResourceProof.measLookupAddN ResourceProof.measUnlookN
  congr 1
  omega

theorem ring4 (a b c : Nat) : a * (2 * (b * c)) = 2 * a * b * c := by ring

/-- **The program body is admitted against the contracts**, at every parameter point meeting
the row's layout. -/
theorem main_admitted (v : String → Nat) (T tb : Nat → Nat) (env : VarEnv)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env ae = v name)
    (Rq : FormalRV.Audit.SharedGadgets.Runway.RwTopReq v T tb)
    (hQ : Q = v "ctrl" + 1) (hD : v "ctrl" + 1 + v "recSlots" ≤ D) :
    ∀ R, dict geSourceProgram = some R →
      AdmitL (CallK geSourceGadgets ae (K Q D) (v "wExp" + v "wMul" + 9)) (SynthOK D ae) D ae
        env 0 R := by
  intro R hR
  have hpw := Rq.pw
  have hwo := Rq.wo
  have hoz := Rq.oz
  have hzx := Rq.zx
  have hxc := Rq.xc
  have hoa := Rq.oa
  have hac := Rq.ac
  have hcd := Rq.cd
  have hrecS := Rq.recS
  have hpiece := Rq.piece
  have hcmG := Rq.cmG
  have hcm := Rq.cm
  have hb := Rq.bits
  have hWP := Rq.WP
  have hwE := Rq.wE
  have hwM := Rq.wM
  simp only [FormalRV.Audit.SharedGadgets.Runway.rwP, chain_eq] at hpw hwo hoz hrecS hWP
  have hg : 0 < v "gSep" := by omega
  have hP1 : 1 ≤ (v "bits" + v "gSep" - 1) / v "gSep" := pieces_pos hb hg
  have hcov : v "bits" ≤ v "gSep" * ((v "bits" + v "gSep" - 1) / v "gSep") := pieces_cover hg
  have hL1 : (v "bits" + v "gSep" - 1) / v "gSep" * (v "gSep" + v "cm") ≤
      (v "bits" + v "gSep" - 1) / v "gSep" * (v "pieceLen" + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hL2 : v "bits" + v "cm" ≤ (v "bits" + v "gSep" - 1) / v "gSep" * (v "gSep" + v "cm") := by
    nlinarith
  have hnE : v "nA" + v "ehL" ≤ v "numMults" * v "wExp" := by
    have h1 := Nat.div_add_mod (v "nA" + v "ehL" + v "wExp" - 1) (v "wExp")
    have h2 := Nat.mod_lt (v "nA" + v "ehL" + v "wExp" - 1) hwE
    rw [← Rq.nMc, Nat.mul_comm] at h1
    omega
  simp only [geSourceProgram] at hR
  simp [dict, fuse] at hR
  subst hR
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  repeat' apply And.intro
  all_goals (try callk)
  all_goals (simp only [e "bits" (by decide), e "cm" (by decide),
    e "pBase" (by decide), e "outBase" (by decide), e "addBase" (by decide),
    e "wBase" (by decide), e "expWire" (by decide), e "numMults" (by decide), e "wExp" (by decide),
    e "ctrl" (by decide), e "wMul" (by decide), e "W" (by decide), e "gSep" (by decide),
    e "pieceLen" (by decide), e "addrZone" (by decide), e "numWinMul" (by decide),
    e "nA" (by decide), e "ehL" (by decide)])
  all_goals (try rw [ring4])
  all_goals (try (rcases Nat.mod_two_eq_zero_or_one (v "numMults") with h | h <;>
    simp only [h, zero_mul, one_mul, add_zero]))
  all_goals obl

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
