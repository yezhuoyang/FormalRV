import FormalRV.Descent.Passes.CczLeaf.AndRun
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# The endpoint of the AND form

`ground_endpoint_synth_and`: a whole program compiled under the Toffoli form `.andOpen`, with a
certified synthesis policy, is an `EndpointR` against the AND form's lowering relation `AndL`: at
every fuel where its footprint fits, the printed artifact denotes a channel that is an observable
capsule for `c_eval Ci`, where the source executes to some `Cs` (`GAt`) and `Ci` is `Cs` with the
measured reset of the target in front of each Toffoli that `S-AND` took (`AndRef`).
`CliffordT.ground_endpoint_ct_and` is the same under the Clifford+T policy.  Both are
`compile_sound_at_with` and `callSound_with` at `AndL`, with the run rule `runSound_and`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom

/-- **The pass chain's endpoint under the AND form, with synthesis.**  The source library is
closed and `callOK`; the target library is the source library compiled gadget by gadget under
`.andOpen`; the body is admitted to call depth `n`, its synthesised runs by `SynthOK`, and the
policy is certified.  Then, once the program's preparations and records fit the layout, the printed
body over the printed library denotes a channel that is an observable capsule, within the synthesis
budget of the instantiated artifact, for the channel of an AND refinement of the source body's
execution. -/
theorem ground_endpoint_synth_and (ccz : Bool) (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hcert : SynthCert genvC ae dim D Bmax Rmax policy eps)
    (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz .andOpen gs genvC)
    (hT : compileKW ccz .andOpen c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    EndpointR policy eps genvC ae dim D Bmax Rmax ab mb ma (AndL gs ae dim) env c T := by
  have hrun : RunSoundR genvC ae dim D Bmax Rmax policy eps (AndL gs ae dim) ccz .andOpen
      (fun c env off ↦ RunOK D env ae off c ∨ SynthOK D ae c env off) :=
    fun cfg env σ n mn c st bb am hL hst h ↦
      runSound_and hcert ccz cfg env σ n mn c st bb am hL hst (by rcases h with h | h <;> exact h.1)
  exact endpointR_of_sound policy eps genvC ae dim D Bmax Rmax ab mb ma env c T hpol
    (compile_sound_at_with gs genvC ae dim D Bmax Rmax policy eps
      (AdmitCall gs (SynthOK D ae) D ae n) ccz .andOpen (SynthOK D ae)
      (callSound_with gs genvC ae dim D Bmax Rmax policy eps ccz .andOpen (SynthOK D ae) hrun hgs
        hlibC n)
      hrun c T hT hshift (rootCfg ab mb ma) env rootCursor 0 [] (rootCursor_closed ae)
      (rootCfg_layout ae hD hA hR hM) (fun R hR ↦ hadm R hR))

/-- **The pass chain's endpoint under the AND form and the Clifford+T policy.** -/
theorem CliffordT.ground_endpoint_ct_and (ccz : Bool) (gs : GadgetEnv) (genvC : PPMGadgetEnv)
    (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hgs : GadgetsOK gs) (hlibC : LibCompiledW ccz .andOpen gs genvC)
    (hT : compileKW ccz .andOpen c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    EndpointR (CliffordT.ctPolicy ae) (CliffordT.ctEps ae) genvC ae dim D Bmax Rmax ab mb ma
      (AndL gs ae dim) env c T :=
  ground_endpoint_synth_and ccz gs (CliffordT.ctPolicy ae) (CliffordT.ctEps ae) genvC ae dim D
    Bmax Rmax ab mb ma env c T (CliffordT.ct_cert_checked genvC ae dim D Bmax Rmax) hgs hlibC hT
    hshift (CliffordT.ctPolicy_callFree ae) hD hA hR hM n hadm

#verify_clean ground_endpoint_synth_and
#verify_clean CliffordT.ground_endpoint_ct_and

end FormalRV.Descent.Passes
