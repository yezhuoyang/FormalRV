import FormalRV.Descent.Passes.Ground.GroundEndpoint
import FormalRV.Descent.Passes.Ground.GroundCall
import FormalRV.Descent.Passes.Ground.GroundSynth

/-!
# A whole artifact: program body and gadget library

The paper pins establish `compileGadgets gs = some A.gadgets`: the artifact's library is the
source library compiled gadget by gadget, printed.  `compileGadgetsRaw` is the same compilation
unprinted; `compileGadgets_raw` relates the two, and `libCompiled_raw` shows the unprinted library
is `LibCompiled`.

`ground_endpoint_calls` is the endpoint for programs with calls: the printed body, over the
printed library, at the per-parameter semantics, lowers the source body up to junk on fresh
resources within the synthesis budget — for a closed, `callOK` source library and a call depth
the admission allows.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.Junk (ApproxLowersUpToJunkOn)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## The compiled library -/

/-- The pass chain over every gadget of a source library, unprinted. -/
def compileGadgetsRaw : GadgetEnv → Option PPMGadgetEnv
  | [] => some []
  | g :: gs =>
      match compileK g.body, compileGadgetsRaw gs with
      | some T, some ts => some (⟨g.name, g.params, T⟩ :: ts)
      | _, _ => none

theorem compileGadgets_raw : ∀ gs : GadgetEnv,
    compileGadgets gs = (compileGadgetsRaw gs).map printedLib
  | [] => rfl
  | g :: gs => by
      simp only [compileGadgets, compileGadgetsRaw]
      cases compileK g.body with
      | none => rfl
      | some T =>
        rw [compileGadgets_raw gs]
        cases compileGadgetsRaw gs <;> rfl

theorem libCompiled_raw : ∀ (gs : GadgetEnv) (genvC : PPMGadgetEnv),
    compileGadgetsRaw gs = some genvC → (∀ d ∈ gs, rawShiftFree d.body = true) →
      LibCompiled gs genvC
  | [], genvC, _, _ => by intro n d h; simp [GadgetEnv.find] at h
  | g :: gs, genvC, h, hs => by
      simp only [compileGadgetsRaw] at h
      cases hT : compileK g.body with
      | none => simp [hT] at h
      | some T =>
        cases hts : compileGadgetsRaw gs with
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
            obtain ⟨pg, h1, h2, h3, h4⟩ := libCompiled_raw gs ts hts
              (fun d hd ↦ hs d (by simp [hd])) n d hd
            exact ⟨pg, by simp [hn, h1], h2, h3, h4⟩

/-! ## The endpoint, with calls and synthesis -/

/-- ★★★★★ **The pass chain's endpoint, for programs with calls.**  The source library is closed
and `callOK`; the target library is the source library compiled gadget by gadget; the body is
admitted to call depth `n`, with the synthesised runs `admS` admits sound (`hsynth`).  Then, once
the program's preparations and records fit the layout, the printed body over the printed library
denotes, under any call-free synthesis policy, a channel that lowers the source body's channel up
to junk on fresh resources, within the synthesis budget of the instantiated artifact. -/
theorem ground_endpoint_calls (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSound gs genvC ae dim D Bmax Rmax policy eps admS)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R → AdmitL (AdmitCall gs admS D ae n) admS D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  endpoint_of_sound gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T hpol
    (compile_sound gs genvC ae dim D Bmax Rmax policy eps (AdmitCall gs admS D ae n) admS
      (callSound gs genvC ae dim D Bmax Rmax policy eps admS hsynth hgs hlibC n) hsynth c T hT
      hshift (rootCfg ab mb ma) env (rootCfg_layout ae hD hA hR hM) (fun R hR ↦ hadm R hR))

/-- ★★★★★★ **The pass chain's endpoint, with synthesis.**  As `ground_endpoint_calls`, with the
synthesised runs admitted by `SynthOK` and the policy certified (`SynthCert`): the artifact's
channel is within `Σ eps` of its synthesis requests — the `Σ synthEps` of the cost model — of the
source's, in the observable (trace-distance) sense, up to junk on fresh resources. -/
theorem ground_endpoint_synth (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hcert : SynthCert genvC ae dim D Bmax Rmax policy eps)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_calls gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T (SynthOK D ae)
    (synthSound_of_cert hcert) hgs hlibC hT hshift hpol hD hA hR hM n hadm

#verify_clean compileGadgets_raw
#verify_clean libCompiled_raw
#verify_clean ground_endpoint_calls
#verify_clean ground_endpoint_synth

end FormalRV.Descent.Passes
