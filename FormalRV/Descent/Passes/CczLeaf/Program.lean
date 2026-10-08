import FormalRV.Descent.Passes.CczLeaf.Call
import FormalRV.Descent.Passes.GroundProgram

/-!
# A whole artifact under the window rule

The library compiled with or without `S-CCZ` and `S-CCX` (`compileGadgetsW`, `libCompiledW_raw`), and the
endpoints (`ground_endpoint_calls_with`, `ground_endpoint_synth_with`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

/-- The printed library, compiled with the option. -/
def compileGadgetsW (ccz : Bool) (tof : TofForm) : GadgetEnv → Option (List PPMGadget)
  | [] => some []
  | g :: gs =>
      match compileKW ccz tof g.body, compileGadgetsW ccz tof gs with
      | some T, some ts => some (⟨g.name, g.params, printed T⟩ :: ts)
      | _, _ => none

theorem compileGadgetsW_false : ∀ gs : GadgetEnv, compileGadgetsW false .off gs = compileGadgets gs
  | [] => rfl
  | g :: gs => by
      simp only [compileGadgetsW, compileGadgets, compileKW_false, compileGadgetsW_false gs]; rfl

/-- ★ **A body compiled with the options reuses no resource**: in every execution no ancilla site
is prepared twice and no outcome record is written twice (`alloc_fits`). -/
theorem compileKW_no_reuse {ccz : Bool} {tof : TofForm} {c : Circ} {T : QParamPPMAST}
    (h : compileKW ccz tof c = some T) (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv T env).Nodup := by
  simp only [compileKW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨R, -, ⟨T', σ'⟩, ha, rfl⟩ := h
  rw [allocL_eq] at ha
  exact (alloc_fits ha ρ aenv env).1

/-- ★ **Nor does its printed form.** -/
theorem printedW_no_reuse {ccz : Bool} {tof : TofForm} {c : Circ} {T : QParamPPMAST}
    (h : (compileKW ccz tof c).map printed = some T) (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv T env).Nodup := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨T₀, h₀, rfl⟩ := h
  rw [claims_printed]
  exact compileKW_no_reuse h₀ ρ aenv env

/-- ★ **No gadget of a library compiled with the options reuses a resource.** -/
theorem compileGadgetsW_no_reuse {ccz : Bool} {tof : TofForm} {gs : GadgetEnv} {ts : List PPMGadget}
    (h : compileGadgetsW ccz tof gs = some ts) (t : PPMGadget) (ht : t ∈ ts)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup := by
  induction gs generalizing ts with
  | nil =>
    simp only [compileGadgetsW, Option.some.injEq] at h
    subst h
    simp at ht
  | cons g gs ih =>
    simp only [compileGadgetsW] at h
    cases hT : compileKW ccz tof g.body with
    | none => simp [hT] at h
    | some T =>
      cases hts : compileGadgetsW ccz tof gs with
      | none => simp [hT, hts] at h
      | some ts' =>
        simp only [hT, hts, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact printedW_no_reuse (c := g.body) (T := printed T) (by rw [hT]; rfl) ρ aenv env
        · exact ih hts ht'

theorem runSound_mono {gs : GadgetEnv} {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
    {pol : Synthesis.Policy} {eps : Synthesis.Request → ℝ} {ccz : Bool} {tof : TofForm}
    {adm adm' : Circ → VarEnv → Nat → Prop} (h : ∀ c env off, adm c env off → adm' c env off)
    (hr : RunSound gs genv ae dim D Bmax Rmax pol eps ccz tof adm') :
    RunSound gs genv ae dim D Bmax Rmax pol eps ccz tof adm :=
  fun cfg env σ n mn c st bb am hL hst ha ↦ hr cfg env σ n mn c st bb am hL hst (h _ _ _ ha)

/-- The pass chain over every gadget of a source library, unprinted. -/
def compileGadgetsRawW (ccz : Bool) (tof : TofForm) : GadgetEnv → Option PPMGadgetEnv
  | [] => some []
  | g :: gs =>
      match compileKW ccz tof g.body, compileGadgetsRawW ccz tof gs with
      | some T, some ts => some (⟨g.name, g.params, T⟩ :: ts)
      | _, _ => none

theorem compileGadgetsW_raw (ccz : Bool) (tof : TofForm) : ∀ gs : GadgetEnv,
    compileGadgetsW ccz tof gs = (compileGadgetsRawW ccz tof gs).map printedLib
  | [] => rfl
  | g :: gs => by
      simp only [compileGadgetsW, compileGadgetsRawW]
      cases compileKW ccz tof g.body with
      | none => rfl
      | some T =>
        rw [compileGadgetsW_raw ccz tof gs]
        cases compileGadgetsRawW ccz tof gs <;> rfl

theorem libCompiledW_raw (ccz : Bool) (tof : TofForm) : ∀ (gs : GadgetEnv) (genvC : PPMGadgetEnv),
    compileGadgetsRawW ccz tof gs = some genvC → (∀ d ∈ gs, rawShiftFree d.body = true) →
      LibCompiledW ccz tof gs genvC
  | [], genvC, _, _ => by intro n d h; simp [GadgetEnv.find] at h
  | g :: gs, genvC, h, hs => by
      simp only [compileGadgetsRawW] at h
      cases hT : compileKW ccz tof g.body with
      | none => simp [hT] at h
      | some T =>
        cases hts : compileGadgetsRawW ccz tof gs with
        | none => simp [hT, hts] at h
        | some ts =>
          simp only [hT, hts, Option.some.injEq] at h
          subst h
          intro n d hd
          simp only [GadgetEnv.find, List.find?_cons] at hd
          by_cases hn : (g.name == n) = true
          · simp only [hn, Option.some.injEq] at hd
            subst hd
            exact ⟨⟨g.name, g.params, T⟩, by simp [hn], rfl, hT, hs g (by simp)⟩
          · simp only [hn] at hd
            obtain ⟨pg, h1, h2, h3, h4⟩ := libCompiledW_raw ccz tof gs ts hts
              (fun d hd ↦ hs d (by simp [hd])) n d hd
            exact ⟨pg, by simp [hn, h1], h2, h3, h4⟩

/-! ## The endpoint, with calls and synthesis -/

/-- ★★★★★ **The pass chain's endpoint, for programs with calls.**  The source library is closed
and `callOK`; the target library is the source library compiled gadget by gadget; the body is
admitted to call depth `n`, with the synthesised runs `admS` admits sound (`hsynth`).  Then, once
the program's preparations and records fit the layout, the printed body over the printed library
denotes, under any call-free synthesis policy, a channel that lowers the source body's channel up
to junk on fresh resources, within the synthesis budget of the instantiated artifact. -/
theorem ground_endpoint_calls_with (ccz : Bool) (tof : TofForm) (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (admS : Circ → VarEnv → Nat → Prop)
    (hrun : RunSound gs genvC ae dim D Bmax Rmax policy eps ccz tof
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off))
    (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz tof gs genvC)
    (hT : compileKW ccz tof c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R → AdmitL (AdmitCall gs admS D ae n) admS D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  endpoint_of_sound gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T hpol
    (compile_sound_at_with gs genvC ae dim D Bmax Rmax policy eps (AdmitCall gs admS D ae n) ccz tof admS
      (callSound_with gs genvC ae dim D Bmax Rmax policy eps ccz tof admS hrun hgs hlibC n) hrun c T hT
      hshift (rootCfg ab mb ma) env rootCursor 0 [] (rootCursor_closed ae)
      (rootCfg_layout ae hD hA hR hM) (fun R hR ↦ hadm R hR))

/-- ★★★★★★ **The pass chain's endpoint, with synthesis.**  As `ground_endpoint_calls`, with the
synthesised runs admitted by `SynthOK` and the policy certified (`SynthCert`): the artifact's
channel is within `Σ eps` of its synthesis requests — the `Σ synthEps` of the cost model — of the
source's, in the observable (trace-distance) sense, up to junk on fresh resources.
⚠ Not for `S-ACCX` (`tof = .auto`): its leaf rule `rotsSound_accx` is not installed (`runSound_mixed`). -/
theorem ground_endpoint_synth_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hcert : SynthCert genvC ae dim D Bmax Rmax policy eps)
    (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz tof gs genvC)
    (hT : compileKW ccz tof c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_calls_with ccz tof gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T
    (SynthOK D ae) (runSound_mono (fun c env off h ↦ by rcases h with h | h <;> exact h.1)
      (runSound_mixed gs genvC ae dim D Bmax Rmax policy eps ccz tof htof hcert)) hgs hlibC hT hshift hpol hD hA hR hM n hadm

#verify_clean compileGadgetsW_raw
#verify_clean libCompiledW_raw
#verify_clean ground_endpoint_calls_with
#verify_clean ground_endpoint_synth_with

end FormalRV.Descent.Passes
