import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.Descent.Passes.CczLeaf.LocLevel
import FormalRV.Descent.Passes.CliffordTEndpoint

/-!
# The Clifford+T endpoints under the window rule

`ground_endpoint_ct_with`: `ground_endpoint_ct` with or without `S-CCZ` and `S-CCX`.  ⚠ Not for
`S-ACCX` (`tof = .auto`): its leaf rule `rotsSound_accx` and the data condition of its template are
not proved, so every theorem here takes `tof ≠ .auto`.  `callW_with` and
`groundOKB_of_admitted_with`: the checker holds for an admitted, fitted artifact compiled with the
option.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom

/-- ★★★★★★★ **The pass chain's endpoint under the Clifford+T policy, with or without `S-CCZ` and `S-CCX`.** -/
theorem CliffordT.ground_endpoint_ct_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) (gs : GadgetEnv) (genvC : PPMGadgetEnv)
    (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz tof gs genvC)
    (hT : compileKW ccz tof c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    Endpoint gs (CliffordT.ctPolicy ae) (CliffordT.ctEps ae) genvC ae dim D Bmax Rmax ab mb ma
      env c T :=
  ground_endpoint_synth_with ccz tof htof gs (CliffordT.ctPolicy ae) (CliffordT.ctEps ae) genvC ae dim D
    Bmax Rmax ab mb ma env c T (CliffordT.ct_cert_checked genvC ae dim D Bmax Rmax) hgs hlibC hT
    hshift (CliffordT.ctPolicy_callFree ae) hD hA hR hM n hadm

variable {ae : ArrEnv} {D : Nat}

/-- ★★★ **The call rule of the data condition, discharged, with the option.** -/
theorem callW_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) {gs : GadgetEnv} {genvC : PPMGadgetEnv}
    (hlib : LibCompiledW ccz tof gs genvC) :
    ∀ n, CallW genvC ae D (AdmitCall gs (SynthOK D ae) D ae n)
  | 0 => fun _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off hadm
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨pg, hpg, hpar, hcomp, hshift⟩ := hlib g d hd
      have ih := callW_with ccz tof htof hlib n
      have hpl : groundPlace env ae MapExpr.idM = some none := by
        simp [groundPlace, MapExpr.idM]
      rcases hcase with ⟨rfl, hR⟩ | ⟨o, ho, hR⟩
      · obtain ⟨G, hG, hd'⟩ := compile_W_at_with ih ccz tof htof d.body pg.body hcomp _ off hR
        have hi := Inst.call (s := none) hpg (by rw [hpar]; exact har) hpl
          (by rw [hpar]; exact hG)
        exact ⟨G, by simpa using hi, hd'⟩
      · obtain ⟨G, hG, hd'⟩ := compile_W_at_with ih ccz tof htof d.body pg.body hcomp _ (off + o.eval env ae) hR
        have hi := Inst.call (s := none) hpg (by rw [hpar]; exact har) hpl
          (by rw [hpar]; exact hG)
        have hin : W genvC ae D env (off + o.eval env ae) (.call g as .idM) :=
          ⟨G, by simpa using hi, hd'⟩
        obtain ⟨G2, hG2, hd2⟩ := W.embed (o := o) hin
        refine ⟨G2, ?_, hd2⟩
        obtain ⟨f, hf⟩ := hG2
        cases f with
        | zero => simp [inst] at hf
        | succ f =>
          cases f with
          | zero => simp [inst] at hf
          | succ f =>
            rw [inst_placed genvC ae f env g as m o ho] at hf
            exact ⟨f + 1, hf⟩

/-- ★★★★★ **The checker holds for every admitted, fitted artifact**, with or without `S-CCZ` and `S-CCX`. -/
theorem groundOKB_of_admitted_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) (gs : GadgetEnv) (genvC : PPMGadgetEnv)
    (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hlibC : LibCompiledW ccz tof gs genvC) (hT : compileKW ccz tof c = some T)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (f F b r : Nat)
    (hfit : groundFit (CliffordT.ctPolicy ae) (printedLib genvC) f F ae ab mb ma env (printed T) =
      some (b, r)) (hb : b ≤ Bmax) (hr : r ≤ Rmax) :
    groundOKB (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env (printed T) =
      true := by
  obtain ⟨G, hG, hd⟩ := compile_W_at_with (callW_with ccz tof htof hlibC n) ccz tof htof c T hT env 0 hadm
  have hp := inst_printed genvC ae env T G hG
  refine groundOKB_of_data hD hA hR hM (ctPolicy_ok ae D) hfit hb hr (fun G0 hG0 x hx ↦ ?_)
  have e : G0 = G.map measNorm := Inst.unique ⟨f, hG0⟩ hp
  subst e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact DOK_measNorm y 0 (hd y hy)

/-- ★★★★★ **For an admitted, fitted artifact the located noise model is satisfiable and trace
preserving**, with no per-point hypothesis: the artifact has a meaning, its ideal run is a located
realisation with no idle location and preserves trace, and it passes the checker — so every
located realisation of it preserves trace (`locatedGround_trace_eq`). -/
theorem located_ideal_of_admitted_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) {rs : LocRates} (hrs : rs.Nonneg) (gs : GadgetEnv)
    (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv)
    (c : Circ) (T : QParamPPMAST) (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz tof gs genvC)
    (hT : compileKW ccz tof c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (f F b r : Nat)
    (hfit : groundFit (CliffordT.ctPolicy ae) (printedLib genvC) f F ae ab mb ma env (printed T) =
      some (b, r)) (hb : b ≤ Bmax) (hr : r ≤ Rmax) :
    groundOKB (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env (printed T) =
        true ∧
      ∃ actual : BaseCom dim,
        groundDenote (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env
          (printed T) = some actual ∧
        LocatedGround rs (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env
          (printed T) (c_eval actual) 0 ∧
        ∀ ρ : Square dim, (c_eval actual ρ).trace = ρ.trace := by
  have hok := groundOKB_of_admitted_with ccz tof htof gs genvC ae dim D Bmax Rmax ab mb ma env c T hlibC hT hD hA
    hR hM n hadm f F b r hfit hb hr
  obtain ⟨-, hall⟩ := CliffordT.ground_endpoint_ct_with ccz tof htof gs genvC ae dim D Bmax Rmax ab mb ma env c T
    hgs hlibC hT hshift hD hA hR hM n hadm
  obtain ⟨actual, Cs, ε, Gp, hden, -, -, -, -⟩ := hall f F b r hfit hb hr
  obtain ⟨hLG, htr⟩ := locatedGround_ideal hrs hden hok
  exact ⟨hok, actual, hden, hLG, htr⟩

#verify_clean CliffordT.ground_endpoint_ct_with
#verify_clean callW_with
#verify_clean groundOKB_of_admitted_with
#verify_clean located_ideal_of_admitted_with

end FormalRV.Descent.Passes
