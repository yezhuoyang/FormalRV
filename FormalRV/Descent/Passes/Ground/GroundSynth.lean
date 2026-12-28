import FormalRV.Descent.Passes.Ground.GroundSound

/-!
# Synthesised rotations

P5 turns a rotation whose depth is not an exact template (depth at least 4, or not closed)
into an opaque request `ppmRotSynth r`.  At a parameter point the request is ground
(`groundReq`): its depth and bands are numbers.  The synthesis policy resolves it to a PPM
realisation.

The policy is a hypothesis, `SynthCert`: the realisation of every ground request on a valid
data axis, scoped from any state and allocated from any cursor, is an observable capsule for
the requested rotation, within `eps` of the request.  Nothing here says how the realisation is
built; a concrete synthesiser is proved against `SynthCert` separately.

`synth_acc` threads the requests of a run, adding their errors; `synth_sound` is the leaf rule
for a run all of whose merged rotations are synthesised.  Its ideal side is the product of the
rotations, which the merge and the gate dictionary identify with the source run's channel — so
the leaf is sound against the source within `Σ eps` of its requests.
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
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## Ground requests -/

/-- The rotation a synthesis request asks for. -/
def reqRot (q : Synthesis.Request) : RotSym := ⟨q.neg, q.exp, q.axis⟩

/-- The request P5 emits for a rotation, at a parameter point. -/
def groundReq (env : VarEnv) (ae : ArrEnv) (r : RotSym) : Synthesis.Request :=
  ⟨r.neg, r.axis.map (litF env ae), litE env ae r.exp, litE env ae (.idx "tSynth" r.exp),
    litE env ae (.lit 0), litE env ae (.idx "synthAnc" r.exp), litE env ae (.lit 0),
    litE env ae (.idx "synthBits" r.exp)⟩

theorem inst_synth (genv : PPMGadgetEnv) (ae : ArrEnv) (f : Nat) (env : VarEnv) (r : RotSym) :
    inst genv ae (f + 1) env (ppmRotSynth r) = some [(groundReq env ae r).ast] := rfl

theorem reqRot_eval (env : VarEnv) (ae : ArrEnv) (off : Nat) (r : RotSym) :
    (reqRot (groundReq env ae r)).eval [] ae off = r.eval env ae off := by
  simp [reqRot, groundReq, RotSym.eval, litE, litF, List.map_map, Function.comp_def, nexpr_eval]

theorem ideal_groundReq (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (r : RotSym)
    (ρ : DensityMat dim) :
    idealRotations dim [] ae off [reqRot (groundReq env ae r)] ρ =
      idealRotations dim env ae off [r] ρ := by
  simp only [idealRotations, List.map_cons, List.map_nil, reqRot_eval]

theorem reqBudget_ast (eps : Synthesis.Request → ℝ) (q : Synthesis.Request) :
    reqBudget eps q.ast = eps q := by
  cases q; rfl

/-- The block of a synthesised run is its requests. -/
theorem blockList_synth (σ : Cursor) : ∀ (rs : List RotSym) (n mn : Nat),
    (∀ r ∈ rs, select r = .synth r) → blockList σ n mn (rs.map select) = rs.map ppmRotSynth
  | [], _, _, _ => rfl
  | r :: rs, n, mn, h => by
      simp only [List.map_cons, blockList, h r (by simp), Tmpl.inst, Tmpl.anc, Tmpl.recs,
        Nat.add_zero]
      rw [blockList_synth σ rs n mn (fun x hx ↦ h x (by simp [hx]))]

theorem inst_synthList (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) :
    ∀ rs : List RotSym, Inst genv ae env (QParamPPMAST.seqAll (rs.map ppmRotSynth))
      (rs.map (fun r ↦ (groundReq env ae r).ast))
  | [] => ⟨1, rfl⟩
  | r :: rs => by
      simpa using Inst.seqAll_cons (L := rs.map ppmRotSynth) ⟨1, inst_synth genv ae 0 env r⟩
        (inst_synthList genv ae env rs)

theorem measNorm_reqs (env : VarEnv) (ae : ArrEnv) (rs : List RotSym) :
    (rs.map (fun r ↦ (groundReq env ae r).ast)).map measNorm =
      rs.map (fun r ↦ (groundReq env ae r).ast) := by
  simp [List.map_map, Function.comp_def, measNorm, Synthesis.Request.ast]

theorem budget_reqs (eps : Synthesis.Request → ℝ) (env : VarEnv) (ae : ArrEnv) (rs : List RotSym) :
    budget eps (rs.map (fun r ↦ (groundReq env ae r).ast)) =
      (rs.map (fun r ↦ eps (groundReq env ae r))).sum := by
  simp [budget, List.map_map, Function.comp_def, reqBudget_ast]

/-! ## The certified policy -/

/-- A request for a ground rotation on a valid data axis below `D`, at data offset `off`. -/
structure ReqOK (D : Nat) (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) : Prop where
  ground : ∃ k, q.exp = .lit k
  axis : DataAxis D [] ae off q.axis

theorem reqOK_groundReq {D : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {r : RotSym}
    (h : DataAxis D env ae off r.axis) : ReqOK D ae off (groundReq env ae r) := by
  have hw : ∀ f : PFactorS, wire [] ae off (litF env ae f) = wire env ae off f := fun f ↦ by
    simp [wire, litF, litE, nexpr_eval]
  refine ⟨⟨_, rfl⟩, ⟨fun f hf ↦ ?_, ?_, fun f hf ↦ ?_⟩⟩
  · simp only [groundReq, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact h.quantum g hg
  · simp only [groundReq, List.map_map, Function.comp_def, hw]
    exact h.distinct
  · simp only [groundReq, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [hw]; exact h.bounded g hg

variable (gs : GadgetEnv) (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)

/-- **A certified synthesis policy.**  For every ground request on a valid data axis, the
policy returns a realisation which, scoped from any state and allocated from any cursor, is an
observable capsule for the requested rotation within `eps` of the request. -/
def SynthCert : Prop :=
  ∀ (q : Synthesis.Request) (cfg : Placement), GLayout cfg ae dim D Bmax Rmax →
    ReqOK D ae (cfg.dataOff.eval [] ae) q →
    ∃ body, pol q = some body ∧
    ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
        (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am [body] = some (outs, .lit bb', am')) ∧
        ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
        (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
        (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
          ∃ (Cp : BaseCom dim) (ε : ℝ), ε ≤ eps q ∧
            AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
            OCapsule dim D (cfg.measAnc.eval [] ae) (cfg.mBase.eval [] ae + st.base.eval [] ae)
              (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp
              (idealRotations dim [] ae (cfg.dataOff.eval [] ae) [reqRot q]) ε)

variable {gs genv ae dim D Bmax Rmax pol eps}

/-- **The requests of a run, threaded**: each realisation from the state the previous one
left; the run is one capsule for the product of its rotations, within the sum of their `eps`. -/
theorem synth_acc (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) :
    ∀ rs : List RotSym, (∀ r ∈ rs, ReqOK D ae (cfg.dataOff.eval [] ae) (groundReq env ae r)) →
      ∃ bodies : List QParamPPMAST,
        rsv pol (rs.map (fun r ↦ (groundReq env ae r).ast)) = some bodies ∧
        ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
          ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
            (∃ F0, ∀ F, F0 ≤ F →
              scopeL genv F (.lit bb) am bodies = some (outs, .lit bb', am')) ∧
            ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
            (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
            (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
              ∃ (Cp : BaseCom dim) (ε : ℝ),
                ε ≤ (rs.map (fun r ↦ eps (groundReq env ae r))).sum ∧
                AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
                OCapsule dim D (cfg.measAnc.eval [] ae)
                  (cfg.mBase.eval [] ae + st.base.eval [] ae)
                  (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp
                  (idealRotations dim env ae (cfg.dataOff.eval [] ae) rs) ε)
  | [], _ => ⟨[], rfl, fun st bb am hst ↦ ⟨[], bb, am, st, ⟨0, fun _ _ ↦ rfl⟩, hst, le_rfl,
      le_rfl, ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦
      ⟨Com.cskip, 0, by simp, AllocatedAs.nop cfg st ae dim [],
        (OCapsule.skip _ (by have := hL.data; have := hL.anc; omega)
          (by have := hL.recs; omega) hL.meas).ideal_congr (fun ρ ↦ by simp [c_eval])⟩⟩⟩
  | r :: rs, hok => by
      obtain ⟨body, hbody, hrun⟩ := hcert (groundReq env ae r) cfg hL (hok r (by simp))
      obtain ⟨bodies, hv, hrest⟩ := synth_acc hcert cfg hL env rs
        (fun x hx ↦ hok x (by simp [hx]))
      refine ⟨body :: bodies, ?_, fun st bb am hst ↦ ?_⟩
      · simp only [List.map_cons]
        exact (rsv_cons pol _ _ _).mpr ⟨body, bodies, by simpa using hbody, hv, rfl⟩
      · obtain ⟨o1, b1, a1, s1, ⟨F1, hs1⟩, hc1, hb1, hr1, ⟨Q1, hq1⟩, hg1⟩ := hrun st bb am hst
        obtain ⟨o2, b2, a2, s2, ⟨F2, hs2⟩, hc2, hb2, hr2, ⟨Q2, hq2⟩, hg2⟩ := hrest s1 b1 a1 hc1
        refine ⟨o1 ++ o2, b2, a2, s2, ⟨max F1 F2, fun F hF ↦ ?_⟩, hc2, by omega, by omega,
          ⟨_, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hq1 hq2⟩,
          fun hB hR ↦ ?_⟩
        · simpa using scopeL_append genv F [body] bodies _ _ _ _ _ _ _ _
            (hs1 F (le_of_max_le_left hF)) (hs2 F (le_of_max_le_right hF))
        · obtain ⟨P1, e1, he1, ha1, hcap1⟩ := hg1 (by omega) (by omega)
          obtain ⟨P2, e2, he2, ha2, hcap2⟩ := hg2 hB hR
          have hε : e1 + e2 ≤ ((r :: rs).map (fun r ↦ eps (groundReq env ae r))).sum := by
            simp only [List.map_cons, List.sum_cons]; linarith
          refine ⟨Com.useq P1 P2, e1 + e2, hε,
            QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ ha1 ha2,
            (hcap1.seq hcap2).ideal_congr (fun ρ ↦ ?_)⟩
          rw [show r :: rs = [r] ++ rs from rfl, idealRotations_append]
          simp only [Function.comp_apply, ideal_groundReq]

/-- **A synthesised run at a parameter point.**  A checked source run all of whose merged
rotations P5 turns into synthesis requests, compiled and resolved by a certified policy, is sound
against the source run within the sum of its requests' `eps`. -/
theorem synth_sound (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hsyn : ∀ r ∈ merged c, select r = .synth r) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn ((merged c).map select))) := by
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hax := ScopedCheckedRunIntervals.merged_axes D env ae _ c hcheck
  obtain ⟨bodies, hv, hrun⟩ := synth_acc hcert cfg hL env (merged c)
    (fun r hr ↦ reqOK_groundReq (hoff ▸ hax r hr))
  obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
  rw [blockList_synth σ _ n mn hsyn]
  refine ⟨_, inst_synthList genv ae env (merged c), bodies, by rwa [measNorm_reqs], outs, bb',
    am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
  have hDd : D ≤ dim := by
    have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
  have hdim := CheckedRunFreshness.check_mono hDd hcheck
  have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
  obtain ⟨Cs, hCs⟩ := hadmit.produce_named
  obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae _ c hdim
  refine ⟨Cp, Cs, ε, by rwa [budget_reqs],
    ⟨run_gat gs ae dim env _ c Cs hdim
      (hadmit.execution gs (FormalRV.QParam.depth c) le_rfl Cs hCs.source_denote), ha,
      hcap.ideal_congr (fun ρ ↦ ?_)⟩⟩
  rw [← hCs.ideal_eq ρ, ← FlushCertificate.ideal_merge dim env ae _ _ _ _ hgood hcomm ρ, hoff]
  rfl

/-- **The admission of a synthesised run**: the run check, and every merged rotation is a
synthesis request. -/
def SynthOK (D : Nat) (ae : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : Prop :=
  check D env ae off c = true ∧ ∀ r ∈ merged c, select r = .synth r

/-- **The synthesised-run rule, discharged** from a certified policy. -/
theorem synthSound_of_cert (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) :
    SynthSound gs genv ae dim D Bmax Rmax pol eps (SynthOK D ae) :=
  fun cfg env σ n mn c st bb am hL hst h ↦
    synth_sound hcert cfg hL env σ n mn c st bb am hst h.1 h.2

#verify_clean synth_acc
#verify_clean synth_sound
#verify_clean synthSound_of_cert

end FormalRV.Descent.Passes
