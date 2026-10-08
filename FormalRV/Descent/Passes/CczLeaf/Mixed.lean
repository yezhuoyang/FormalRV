import FormalRV.Descent.Passes.CczLeaf.CcxSound
import FormalRV.Descent.Passes.CczLeaf.AccxSound

/-!
# A run with the window rules `S-CCX` and `S-CCZ`

`selectRun ccz tof d rs` lays the Toffoli window rule's template (`tof.tmpl`) where the head of
the run is a Toffoli window `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` (S-CCX when `tof = .plain`,
S-ACCX when `tof = .auto`), a `|CCZ>` template where it is the seven rotations
of a Toffoli, both on declared-distinct wires, and the per-rotation template elsewhere.  Each choice is a
capsule for its rotations, so the block is one for the run (`mixed_acc_with`, `mixed_sound_with`).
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

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- ★ What a `S-CCZ` match is: the run starts with the seven rotations of `ccz(a, b, c)`, on
wires the run declares pairwise distinct. -/
theorem matchCcz_spec {d : PauliAlgebra.DistinctWires} {rs rest : List RotSym} {a b c : GExpr}
    (h : matchCcz d rs = some ((a, b, c), rest)) :
    rs = cczRotsSym a b c ++ rest ∧ PauliAlgebra.knownDistinct d a b = true ∧
      PauliAlgebra.knownDistinct d a c = true ∧ PauliAlgebra.knownDistinct d b c = true := by
  unfold matchCcz at h
  split at h
  · split at h
    · split at h
      · split_ifs at h with hc
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
          obtain ⟨he, h1, h2, h3⟩ := hc
          refine ⟨?_, h1, h2, h3⟩
          rw [← he]; rfl
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A closed depth evaluates to its value everywhere. -/
theorem depthIs_eval {k : Nat} {e : GExpr} (h : depthIs k e = true) (env : VarEnv)
    (ae : ArrEnv) : e.eval env ae = k := by
  simp only [depthIs, Bool.and_eq_true, beq_iff_eq] at h
  rw [closedE_eval e h.1 env ae, h.2]

/-- What `oneOn` accepts: a positive rotation on the single factor. -/
theorem oneOn_eq {k : Nat} {kind : FormalRV.PPM.Prog.PKind} {t : GExpr} {r : RotSym}
    (h : oneOn k kind t r = true) :
    r = ⟨false, r.exp, [⟨t, kind, .q⟩]⟩ ∧ depthIs k r.exp = true := by
  obtain ⟨neg, exp, axis⟩ := r
  simp only [oneOn, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
  obtain ⟨⟨hn, hd⟩, hx⟩ := h
  subst hn hx
  exact ⟨rfl, hd⟩

/-- ★ What a `S-CCX` match is: the run starts with the Toffoli window on `t`, quarters of
depth 2 and the middle `Z_t` of depth 1, on wires the run declares pairwise distinct. -/
theorem matchCcx_spec {d : PauliAlgebra.DistinctWires} {rs rest : List RotSym} {a b t : GExpr}
    (h : matchCcx d rs = some ((a, b, t), rest)) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : GExpr) (fneg : Bool),
      rs = ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest ∧
      depthIs 2 e₁ = true ∧ depthIs 2 e₂ = true ∧ depthIs 1 e₃ = true ∧
      depthIs 2 e₄ = true ∧ depthIs 2 e₅ = true ∧
      PauliAlgebra.knownDistinct d a b = true ∧ PauliAlgebra.knownDistinct d a t = true ∧
      PauliAlgebra.knownDistinct d b t = true := by
  unfold matchCcx at h
  split at h
  · rename_i qz1 qx1 fz rest0
    split at h
    · rename_i ft _
      split at h
      · rename_i t' _
        split_ifs at h with hc
        · split at h
          · rename_i a' b' c' qx2 qz2 rest' hm
            split_ifs at h with hc2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc hc2
              obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
              obtain ⟨⟨rfl, h5⟩, h6⟩ := hc2
              obtain ⟨hrs, hab, hac, hbc⟩ := matchCcz_spec hm
              obtain ⟨e1, d1⟩ := oneOn_eq h1
              obtain ⟨e2, d2⟩ := oneOn_eq h2
              obtain ⟨e5, d5⟩ := oneOn_eq h5
              obtain ⟨e6, d6⟩ := oneOn_eq h6
              refine ⟨qz1.exp, qx1.exp, fz.exp, qx2.exp, qz2.exp, fz.neg, ?_, d1, d2, h3, d5, d6,
                hab, hac, hbc⟩
              obtain ⟨fn, fe, fa⟩ := fz
              simp only at h4
              subst h4
              rw [e1, e2, hrs, e5, e6]
              simp [ccxWindow]
          · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

variable {gs : GadgetEnv} {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {pol : Synthesis.Policy} {eps : Synthesis.Request → ℝ}

/-- ★★★ **The rotations of a run under the window rules, threaded.**  Where the head of the run
is a Toffoli window and `S-CCX` is on, one S-CCX template; else, where it is a Toffoli on
declared-distinct wires and `S-CCZ` is on, one `|CCZ>` template; elsewhere the rotation's own
template.  The block instantiates, resolves, and is one capsule for the product of the run's
rotations within the sum of `eps` over its synthesis requests. -/
theorem mixed_acc_with (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm)
    (d : PauliAlgebra.DistinctWires) (hd : DistinctValid d env ae) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), rs.length ≤ fuel →
      (∀ r ∈ rs, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) →
      ∃ G, Inst genv ae env
          (QParamPPMAST.seqAll (blockList σ n mn (selectRunF ccz tof d fuel rs))) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs
  | fuel, [], _, _, _, _ =>
      ⟨[], ⟨1, by cases fuel <;> rfl⟩, [], rfl, RotsSound.nil cfg hL env⟩
  | 0, _ :: _, _, _, h, _ => by simp at h
  | fuel + 1, r :: rs, n, mn, hlen, hax => by
      cases hmx : (if tof.window then matchCcx d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, t⟩, rest⟩ := v
        have hmx' : matchCcx d (r :: rs) = some ((a, b, t), rest) := by
          cases hw : tof.window
          · simp [hw] at hmx
          · simpa [hw] using hmx
        obtain ⟨e₁, e₂, e₃, e₄, e₅, fneg, hrs, d1, d2, d3, d4, d5, hab, hac, hbc⟩ :=
          matchCcx_spec hmx'
        cases tof with
        | off => simp [TofForm.window] at hmx
        | plain =>
          have hrl : rest.length ≤ fuel := by
            have := congrArg List.length hrs
            simp [ccxWindow, cczRotsSym] at this hlen
            omega
          have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
              DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ hax x (hrs ▸ hx)
          obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_with hcert cfg hL env σ ccz .plain d hd fuel rest
            (n + 12) (mn + 24) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
          have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨a, .z, .q⟩ (by simp)
          have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨b, .z, .q⟩ (by simp)
          have hc := (hax' ⟨false, .lit 3, [⟨t, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨t, .z, .q⟩ (by simp)
          simp only [wire, PReg.offset] at ha hb hc
          have e : selectRunF ccz .plain d (fuel + 1) (r :: rs) =
              .ccxTel a b t :: selectRunF ccz .plain d fuel rest := by
            simp only [selectRunF, hmx, TofForm.tmpl]
          rw [e, hrs]
          simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
          exact ⟨_, Inst.seqAll_cons ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩ hi2, _,
            by rw [List.map_append, measNorm_ccx]
               exact rsv_append pol (rsv_free pol _ (free_ccx _ _ _ _ _)) hv2,
            (rotsSound_ccx cfg hL env _ _ a b t ha hb hc (knownDistinct_sound hd a b hab)
              (knownDistinct_sound hd a t hac) (knownDistinct_sound hd b t hbc) e₁ e₂ e₃ e₄ e₅ fneg
              (depthIs_eval d1 env ae) (depthIs_eval d2 env ae) (depthIs_eval d3 env ae)
              (depthIs_eval d4 env ae) (depthIs_eval d5 env ae)).append h2⟩
        | auto =>
          have hrl : rest.length ≤ fuel := by
            have := congrArg List.length hrs
            simp [ccxWindow, cczRotsSym] at this hlen
            omega
          have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
              DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ hax x (hrs ▸ hx)
          obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_with hcert cfg hL env σ ccz .auto d hd fuel rest
            (n + 9) (mn + 18) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
          have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨a, .z, .q⟩ (by simp)
          have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨b, .z, .q⟩ (by simp)
          have hc := (hax' ⟨false, .lit 3, [⟨t, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
            ⟨t, .z, .q⟩ (by simp)
          simp only [wire, PReg.offset] at ha hb hc
          have e : selectRunF ccz .auto d (fuel + 1) (r :: rs) =
              .accxTel a b t :: selectRunF ccz .auto d fuel rest := by
            simp only [selectRunF, hmx, TofForm.tmpl]
          rw [e, hrs]
          simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
          exact ⟨_, Inst.seqAll_cons ⟨_, inst_accx genv ae env 0 _ _ a b t⟩ hi2, _,
            by rw [List.map_append, measNorm_accx]
               exact rsv_append pol (rsv_free pol _ (free_accx _ _ _ _ _)) hv2,
            (rotsSound_accx cfg hL env _ _ a b t ha hb hc (knownDistinct_sound hd a b hab)
              (knownDistinct_sound hd a t hac) (knownDistinct_sound hd b t hbc) e₁ e₂ e₃ e₄ e₅ fneg
              (depthIs_eval d1 env ae) (depthIs_eval d2 env ae) (depthIs_eval d3 env ae)
              (depthIs_eval d4 env ae) (depthIs_eval d5 env ae)).append h2⟩
      | none =>
      cases hmc : (if ccz then matchCcz d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, c⟩, rest⟩ := v
        have hccz : ccz = true := by
          cases ccz
          · simp at hmc
          · rfl
        subst hccz
        simp only [if_true] at hmc
        obtain ⟨hrs, hab, hac, hbc⟩ := matchCcz_spec hmc
        have hrl : rest.length ≤ fuel := by
          have := congrArg List.length hrs
          simp [cczRotsSym] at this hlen
          omega
        have hax' : ∀ x ∈ cczRotsSym a b c ++ rest,
            DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ hax x (hrs ▸ hx)
        obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_with hcert cfg hL env σ true tof d hd fuel rest
          (n + 12) (mn + 24) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
        have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨a, .z, .q⟩ (by simp)
        have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨b, .z, .q⟩ (by simp)
        have hc := (hax' ⟨false, .lit 3, [⟨c, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨c, .z, .q⟩ (by simp)
        simp only [wire, PReg.offset] at ha hb hc
        have e : selectRunF true tof d (fuel + 1) (r :: rs) =
            .cczTel a b c :: selectRunF true tof d fuel rest := by
          simp only [selectRunF, hmx, if_true, hmc]
        rw [e, hrs]
        simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
        exact ⟨_, Inst.seqAll_cons ⟨_, inst_ccz genv ae env 0 _ _ a b c⟩ hi2, _,
          by rw [List.map_append, measNorm_ccz]
             exact rsv_append pol (rsv_free pol _ (free_ccz _ _ _ _ _)) hv2,
          (rotsSound_ccz cfg hL env _ _ a b c ha hb hc (knownDistinct_sound hd a b hab)
            (knownDistinct_sound hd a c hac) (knownDistinct_sound hd b c hbc)).append h2⟩
      | none =>
        obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_with hcert cfg hL env σ ccz tof d hd fuel rs
          (n + (select r).anc) (mn + (select r).recs) (by simp at hlen; omega)
          (fun x hx ↦ hax x (by simp [hx]))
        have hr := hax r (by simp)
        have e : selectRunF ccz tof d (fuel + 1) (r :: rs) =
            select r :: selectRunF ccz tof d fuel rs := by
          simp only [selectRunF, hmx, hmc]
        rw [e]
        simp only [blockList]
        rcases select_cases r with hp | hs
        · have hi1 := inst_block env ae genv σ [r] n mn (fun x hx ↦ by
            rw [List.mem_singleton] at hx; subst hx; exact hp)
          simp only [List.map_cons, List.map_nil, blockList, QParamPPMAST.seqAll] at hi1
          exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
            by rw [List.map_append, measNorm_groundBlock]
               exact rsv_append pol (rsv_free pol _ (free_groundBlock env ae σ n mn [r])) hv2,
            (rotsSound_exact cfg hL env σ n mn r hp hr).append h2⟩
        · obtain ⟨body, hv1, h1⟩ := rotsSound_synth hcert cfg hL env r hr
          have hi1 : Inst genv ae env
              ((select r).inst (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)))
              [(groundReq env ae r).ast] := by
            rw [hs]; exact ⟨1, inst_synth genv ae 0 env r⟩
          exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
            by rw [List.map_append]; exact rsv_append pol hv1 hv2, h1.append h2⟩

/-- ★★★ **A run at a parameter point, under the window rule.**  A checked source run, compiled
with or without `S-CCZ` and `S-CCX` and resolved by a certified policy, is sound against the source run
within the sum of `eps` over its synthesis requests. -/
theorem mixed_sound_with (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm)
    (n mn : Nat)
    (c : Circ) (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn
        (selectRun ccz tof (RunCertificateProducer.distinct c) (merged c)))) := by
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hax := ScopedCheckedRunIntervals.merged_axes D env ae _ c hcheck
  have hd := CheckedRunCompilation.admitted_distinct
    (RunCertificateProducer.checked D env ae _ c hcheck)
  obtain ⟨G, hi, G', hv, hrun⟩ := mixed_acc_with hcert cfg hL env σ ccz tof _ hd _ (merged c) n mn
    le_rfl (fun r hr ↦ hax r hr)
  obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
  refine ⟨G, hi, G', hv, outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
  have hDd : D ≤ dim := by
    have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
  have hdim := CheckedRunFreshness.check_mono hDd hcheck
  have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
  obtain ⟨Cs, hCs⟩ := hadmit.produce_named
  obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae _ c hdim
  refine ⟨Cp, Cs, ε, hε,
    ⟨run_gat gs ae dim env _ c Cs hdim
      (hadmit.execution gs (FormalRV.QParam.depth c) le_rfl Cs hCs.source_denote), ha,
      hcap.ideal_congr (fun ρ ↦ ?_)⟩⟩
  rw [← hCs.ideal_eq ρ, ← FlushCertificate.ideal_merge dim env ae _ _ _ _ hgood hcomm ρ, hoff]
  rfl

#verify_clean mixed_acc_with
#verify_clean mixed_sound_with

end FormalRV.Descent.Passes
