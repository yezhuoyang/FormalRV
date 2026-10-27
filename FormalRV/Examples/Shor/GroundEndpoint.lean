import FormalRV.Examples.Shor.ArtifactIsTheCompilation
import FormalRV.Descent.Passes.P2b.P2bEndpoint
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# The endpoint's checkable hypotheses on `Shor.prog` after P2b, at the witness point

`witness m=4, bits=3, N=3, a=2, ainv=2, rec=19`.  27 data wires: the 23 qubits `q[0, rec + m)` and
the 4 records `c[rec + m, rec + 2·m)`.

Proved here by kernel evaluation: the control-eliminated library is closed (`gadgetsOKB`), no body
uses a raw shift, and the control-eliminated program is admitted to call depth 12.  With these,
`endpoint_after_ctrl` gives the `Endpoint` of `Shor.qppm` against the control-eliminated unit at
every layout the footprint fits.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)

namespace FormalRV.Examples.Shor.Compilation

/-- The control-eliminated library — 25 gadgets and their 21 twins — is closed and `callOK`. -/
theorem gadgets_ok : gadgetsOKB elaborated.1 = true := by
  qppm_kernel_rfl

theorem shift_free :
    rawShiftFree elaborated.2 = true ∧ elaborated.1.all (fun d ↦ rawShiftFree d.body) = true := by
  constructor <;> qppm_kernel_rfl

/-- 27 data wires, call depth 12. -/
theorem admitted :
    (dict elaborated.2).map (fun R ↦ admitLB 27 [] (admitCallB elaborated.1 27 [] (synthOKB 27 []) 12)
      (synthOKB 27 []) witness 0 R) = some true := by
  qppm_kernel_rfl

/-- ★★★ **`Shor.qppm` at the witness point is an observable capsule for the control-eliminated
`Shor.prog`**, at every layout its footprint fits: there are a compiled library `L` and body `T`
whose printed forms are the artifact's, and the endpoint holds for them against the unit P2b
produces. -/
theorem shor_artifact_means_elaborated (dim Bmax Rmax ab mb ma : Nat)
    (hD : 27 ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      artifact.gadgets = printedLib L ∧ artifact.prog = printed T ∧
      Endpoint elaborated.1 Synthesis.truncate (truncEps []) L [] dim 27 Bmax Rmax ab mb ma
        witness elaborated.2 T := by
  obtain ⟨u', L, T, hu, hG, hP, hend⟩ := endpoint_after_ctrl artifact_is_the_compilation
  have hu' : u' = elaborated := by
    have h1 := (ctrlElim_iff shSlots shAnc _ _).2 hu
    rw [ctrlElim_accepts] at h1
    exact (Option.some.inj h1).symm
  subst hu'
  refine ⟨L, T, hG, hP, ?_⟩
  refine hend [] dim 27 Bmax Rmax ab mb ma witness 12 (gadgetsOK_of_b gadgets_ok) shift_free.1
    (fun d hd ↦ List.all_eq_true.mp shift_free.2 d hd) hD hA hR hM ?_
  intro R hR'
  have h := admitted
  rw [hR', Option.map_some, Option.some.injEq] at h
  exact admit_of_b elaborated.1 12 witness 0 R h

#verify_clean gadgets_ok
#verify_clean shift_free
#verify_clean admitted
#verify_clean shor_artifact_means_elaborated

end FormalRV.Examples.Shor.Compilation
