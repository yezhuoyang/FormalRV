import FormalRV.Descent.Passes.P2b.P2bEndpoint
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Examples.Shor.GroundEndpoint
import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The endpoint behind control elimination, under the Clifford+T policy

`P2b.endpoint_after_ctrl` states the pass chain's endpoint for an artifact pinned by
`compileWithCtrl`, with rotations truncated (`Synthesis.truncate`).  The row a `.qppm` prints is
about the certified Clifford+T policy (`ctPolicy`, error `ctEps` per request), which is what the
three paper audits use (`CliffordT.ground_endpoint_ct`).  `endpoint_after_ctrl_ct` is the same
statement behind control elimination: one lemma swapped, the hypotheses unchanged.  It is generic
(any slot table, unit, layout and parameter point); it stands here because this program is the
only one compiled through control elimination.

`vanilla_endpoint_ct` instantiates it at `Textbook.qppm`: at every layout and parameter point where
the control-eliminated program is admitted, the artifact's channel is an observable capsule for
the control-eliminated program's, within the Clifford+T budget.  `vanilla_endpoint_ct_at_witness`
shows the hypotheses can be met: at the unit's witness point admission is a kernel evaluation.
Admission at every parameter point of the row's layout is `Admission/Top.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ground_endpoint_ct)
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated witness
  ctrlElim_accepts gadgets_ok shift_free admitted)

/-- ★★★ **The endpoint behind P2b, under the Clifford+T policy.**  If
`(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of a unit is `(G, P)`, then `G` and `P` are the printed forms of a
compiled library and body of the control-eliminated unit `u'`, and at every layout and parameter
point where `u'` is closed, shift-free and admitted, the artifact's channel is an observable
capsule for the channel of `u'`'s program, within the certified Clifford+T budget. -/
theorem endpoint_after_ctrl_ct {slots : SlotTable} {anc : GExpr} {u : SrcUnit}
    {G : List PPMGadget} {P : QParamPPMAST} (h : compileWithCtrl slots anc u = some (G, P)) :
    ∃ (u' : SrcUnit) (L : PPMGadgetEnv) (T : QParamPPMAST),
      CtrlElimUnit slots anc u u' ∧ G = printedLib L ∧ P = printed T ∧
      ∀ (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (n : Nat),
        GadgetsOK u'.1 → rawShiftFree u'.2 = true → (∀ d ∈ u'.1, rawShiftFree d.body = true) →
        D ≤ ab → ab + Bmax ≤ mb → mb + Rmax ≤ ma → ma < dim →
        (∀ R, dict u'.2 = some R →
          AdmitL (AdmitCall u'.1 (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) →
        Endpoint u'.1 (ctPolicy ae) (ctEps ae) L ae dim D Bmax Rmax ab mb ma env u'.2 T := by
  obtain ⟨u', hu, hG, hT⟩ := compileWithCtrl_spec h
  rw [compileGadgets_raw] at hG
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨T, hT', hTp⟩ := Option.map_eq_some_iff.mp hT
  refine ⟨u', L, T, hu, hLp.symm, hTp.symm, ?_⟩
  intro ae dim D Bmax Rmax ab mb ma env n hgs hsh hshl hD hA hR hM hadm
  exact ground_endpoint_ct u'.1 L ae dim D Bmax Rmax ab mb ma env u'.2 T hgs
    (libCompiled_raw u'.1 L hL hshl) hT' hsh hD hA hR hM n hadm

/-- ★★★★ **`Textbook.qppm` under the Clifford+T policy, at every admitted point.**  There are a
compiled library `L` and body `T` whose printed forms are the artifact's, and at every array
environment, layout and parameter point where the control-eliminated program is admitted, the
endpoint holds for them against the unit control elimination produces. -/
theorem vanilla_endpoint_ct :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      vaArtifact.gadgets = printedLib L ∧ vaArtifact.prog = printed T ∧
      ∀ (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (n : Nat),
        D ≤ ab → ab + Bmax ≤ mb → mb + Rmax ≤ ma → ma < dim →
        (∀ R, dict elaborated.2 = some R →
          AdmitL (AdmitCall elaborated.1 (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) →
        Endpoint elaborated.1 (ctPolicy ae) (ctEps ae) L ae dim D Bmax Rmax ab mb ma env
          elaborated.2 T := by
  have hc : compileWithCtrl shSlots shAnc (sourceGadgets, sourceProgram) =
      some (vaArtifact.gadgets, vaArtifact.prog) := by
    have h := artifact_is_the_compilation
    rwa [source_is_shor.1, source_is_shor.2] at h
  obtain ⟨u', L, T, hu, hG, hP, hend⟩ := endpoint_after_ctrl_ct hc
  have hu' : u' = elaborated := by
    have h1 := (ctrlElim_iff shSlots shAnc _ _).2 hu
    rw [ctrlElim_accepts] at h1
    exact (Option.some.inj h1).symm
  subst hu'
  refine ⟨L, T, hG, hP, ?_⟩
  intro ae dim D Bmax Rmax ab mb ma env n hD hA hR hM hadm
  exact hend ae dim D Bmax Rmax ab mb ma env n (gadgetsOK_of_b gadgets_ok) shift_free.1
    (fun d hd ↦ List.all_eq_true.mp shift_free.2 d hd) hD hA hR hM hadm

/-- ★ The hypotheses can be met: at the unit's witness point (`m=4, bits=3, N=3`, 27 data wires)
the control-eliminated program is admitted by kernel evaluation, so the endpoint holds at every
layout the footprint fits. -/
theorem vanilla_endpoint_ct_at_witness (dim Bmax Rmax ab mb ma : Nat)
    (hD : 27 ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      vaArtifact.gadgets = printedLib L ∧ vaArtifact.prog = printed T ∧
      Endpoint elaborated.1 (ctPolicy []) (ctEps []) L [] dim 27 Bmax Rmax ab mb ma witness
        elaborated.2 T := by
  obtain ⟨L, T, hG, hP, hend⟩ := vanilla_endpoint_ct
  refine ⟨L, T, hG, hP, hend [] dim 27 Bmax Rmax ab mb ma witness 12 hD hA hR hM ?_⟩
  intro R hR'
  have h := admitted
  rw [hR', Option.map_some, Option.some.injEq] at h
  exact admit_of_b elaborated.1 12 witness 0 R h

#verify_clean endpoint_after_ctrl_ct
#verify_clean vanilla_endpoint_ct
#verify_clean vanilla_endpoint_ct_at_witness

end FormalRV.Audit.Vanilla.Compilation
