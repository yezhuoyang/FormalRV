import FormalRV.Descent.Passes.CczLeaf.AndSound
import FormalRV.Descent.Passes.CczLeaf.AndRef
import FormalRV.Descent.Passes.CczLeaf.Blocks

/-!
# The run rule of the AND form

Under `.andOpen` a run's block is the S-AND template followed by the `.autoOpen` block of the
rest of the run where `andHead` matches (the merged rotations start with a Toffoli window on
`(a, b, t)` and the run's first gate is `CCX a b t`), and the `.autoOpen` block of the whole run
otherwise (`selectRunSrc`).

`and_acc`: the S-AND template then the rest of the run instantiate, resolve, and are one capsule
for "reset `t`, then the product of the run's merged rotations".  `runSound_and`: every checked run
is sound against the AND form's lowering relation `AndL`.  Where `andHead` matches, the command is
the run's execution with the reset of `t` in front of its first gate (`andRef_first`), whose
channel is the execution's after the reset; elsewhere the block is `.autoOpen`'s and the claim is
`mixed_sound_with`'s for the run's own execution (`SoundR.of_gat`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations idealRotations_append)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire DistinctValid knownDistinct_sound)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem measNorm_and (s m : Nat → GExpr) (a b t : GExpr) :
    (andList s m a b t).map measNorm = andList s m a b t := by
  simp [andList, andMeasList, andXI, andKI, andOn, cnotList, NamedQuarterAllocation.instructions,
    measNorm, QParamPPMAST.seqAll]

variable {gs : GadgetEnv} {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {pol : Synthesis.Policy} {eps : Synthesis.Request → ℝ}

/-- **The S-AND template, then the rest of the run.**  Where a Toffoli window on
declared-distinct wires heads the run's rotations, the AND template followed by the `.autoOpen`
block of what the window match gives back instantiates, resolves, and is one capsule for the
measured reset of `t` followed by the product of the run's rotations, within the sum of `eps` over
its synthesis requests. -/
theorem and_acc (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (d : PauliAlgebra.DistinctWires) (hd : DistinctValid d env ae) {rs rest : List RotSym}
    {a b t : GExpr} (hm : matchCcx d true rs = some ((a, b, t), rest))
    (hax : ∀ r ∈ rs, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) (n mn : Nat) :
    ∃ G, Inst genv ae env
        (QParamPPMAST.seqAll
          (blockList σ n mn (.andTel a b t :: selectRun ccz .autoOpen d rest))) G ∧
      ∃ G', rsv pol (G.map measNorm) = some G' ∧
        RotsSoundI genv ae dim D Bmax Rmax eps cfg G G'
          (fun ρ ↦ idealRotations dim env ae (cfg.dataOff.eval [] ae) rs
            (c_eval (resetAt dim (cfg.dataOff.eval [] ae + t.eval env ae)) ρ)) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, fneg, hid, hrx, -, d1, d2, d3, d4, d5, hab, hac, hbc⟩ :=
    matchCcx_spec hm
  have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
      DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hrx x hx
    exact hxy ▸ hax y hy
  have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
    ⟨a, .z, .q⟩ (by simp)
  have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
    ⟨b, .z, .q⟩ (by simp)
  have hc := (hax' ⟨false, .lit 3, [⟨t, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
    ⟨t, .z, .q⟩ (by simp)
  simp only [wire, PReg.offset] at ha hb hc
  obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_with hcert cfg hL env σ ccz .autoOpen d hd
    rest.length rest (n + 12) (mn + 24) le_rfl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
  simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
  refine ⟨_, Inst.seqAll_cons ⟨_, inst_and genv ae env 0 _ _ a b t⟩ hi2, _,
    by rw [List.map_append, measNorm_and]
       exact rsv_append pol (rsv_free pol _ (free_and _ _ _ _ _)) hv2,
    ((rotsSound_and cfg hL env _ _ a b t ha hb hc (knownDistinct_sound hd a b hab)
      (knownDistinct_sound hd a t hac) (knownDistinct_sound hd b t hbc) e₁ e₂ e₃ e₄ e₅ fneg
      (depthIs_eval d1 env ae) (depthIs_eval d2 env ae) (depthIs_eval d3 env ae)
      (depthIs_eval d4 env ae) (depthIs_eval d5 env ae)).append
        (rotsSoundI_iff.mp h2)).congr (fun ρ ↦ ?_)⟩
  rw [← hid dim env ae _ _, idealRotations_append]
  rfl

/-- **The run rule of the AND form**: with a certified policy every checked run, compiled under
`.andOpen` with or without `S-CCZ`, is sound against `AndL`: where `andHead` matches, against the
run's execution with the measured reset of the Toffoli's target in front of its first gate;
elsewhere against the run's execution. -/
theorem runSound_and (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (ccz : Bool) :
    RunSoundR genv ae dim D Bmax Rmax pol eps (AndL gs ae dim) ccz .andOpen (MixedOK D ae) := by
  intro cfg env σ n mn c st bb am hL hst hcheck
  simp only [selC, selectRunSrc]
  split
  · rename_i a b t rest hm
    obtain ⟨hmc, hfirst⟩ := andHead_spec hm
    have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
    have hax := ScopedCheckedRunIntervals.merged_axes D env ae _ c hcheck
    have hd := CheckedRunCompilation.admitted_distinct
      (RunCertificateProducer.checked D env ae _ c hcheck)
    obtain ⟨G, hi, G', hv, hrun⟩ := and_acc hcert cfg hL env σ ccz _ hd hmc
      (fun r hr ↦ hax r hr) n mn
    obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
    refine ⟨G, hi, G', hv, outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
    obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
    have hDd : D ≤ dim := by
      have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
    have hdim := CheckedRunFreshness.check_mono hDd hcheck
    have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
    obtain ⟨Cs, hCs⟩ := hadmit.produce_named
    obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae _ c hdim
    have hgat : GAt gs ae dim env (cfg.dataOff.eval env ae) c Cs :=
      run_gat gs ae dim env _ c Cs hdim
        (hadmit.execution gs (FormalRV.QParam.depth c) le_rfl Cs hCs.source_denote)
    obtain ⟨Ci, hCi, hev⟩ := andRef_first c hfirst hgat
    refine ⟨Cp, Ci, ε, hε, ⟨⟨Cs, hgat, hCi⟩, ha, hcap.ideal_congr (fun ρ ↦ ?_)⟩⟩
    rw [hev, ← hCs.ideal_eq, ← FlushCertificate.ideal_merge dim env ae _ _ _ _ hgood hcomm, hoff]
    rfl
  · exact SoundR.of_gat gs genv ae dim D Bmax Rmax pol eps
      (mixed_sound_with hcert cfg hL env σ ccz .autoOpen n mn c st bb am hst hcheck)

#verify_clean and_acc
#verify_clean runSound_and

end FormalRV.Descent.Passes
