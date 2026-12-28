import FormalRV.Descent.Passes.CczLeaf.Blocks

/-!
# The pass chain under the window rule

`level_sound_with`, `item_sound_with`: the structural induction of `GroundSound`, over the blocks
of `tirW ccz tof` and a run rule `RunSound ccz tof`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

open FormalRV.Framework FormalRV.Framework.BaseCom

variable (gs : GadgetEnv) (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
variable {L : VarEnv → Nat → Circ → FormalRV.Framework.BaseCom dim → Prop} [Lowers gs ae dim L]
include gs

/-- One barrier item after pending runs, then the rest of the body. -/
theorem barrier_step_with (ccz : Bool) (tof : TofForm) (admS : Circ → VarEnv → Nat → Prop)
    (hrun : RunSoundR genv ae dim D Bmax Rmax pol eps L ccz tof
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off))
    (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (σ : Cursor) (ps : List Run) (it : Item Run) (rest : List (Item Run)) (out : QParamPPMAST)
    (σ' : Cursor) (hnl : ∀ ts, it.mapLeaves (tirW ccz tof) ≠ .leaf ts)
    (halloc : allocL σ (blocksOf ccz tof ps)
      (it.mapLeaves (tirW ccz tof) :: Item.mapLeavesList (tirW ccz tof) rest) = some (out, σ'))
    (hps : ∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨
      admS r.src env (cfg.dataOff.eval env ae))
    (hit : ∀ out₁ σ₁, allocI (blockAt σ (blocksOf ccz tof ps)).2 (it.mapLeaves (tirW ccz tof)) =
        some (out₁, σ₁) → ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcI it) out₁)
    (hrest : ∀ σ₁ out₂ σ₂, allocL σ₁ [] (Item.mapLeavesList (tirW ccz tof) rest) = some (out₂, σ₂) →
        ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL rest) out₂)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf ++ it :: rest))
    out := by
  rw [allocL_barrier _ _ _ _ hnl] at halloc
  split at halloc
  · simp at halloc
  · rename_i r₁ h₁
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp halloc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h := Sound.seq gs genv ae dim D Bmax Rmax pol eps
      (pendL_sound_with gs genv ae dim D Bmax Rmax pol eps ccz tof _ hrun cfg hL env σ ps 0 0
      st bb am hst hps)
      (fun st bb am hst ↦ Sound.seq gs genv ae dim D Bmax Rmax pol eps
        (hit r₁.1 r₁.2 h₁ st bb am hst)
        (fun st bb am hst ↦ hrest r₁.2 r.1 r.2 hr st bb am hst))
    refine Sound.source_congr gs genv ae dim D Bmax Rmax pol eps (equiv_of_flat ?_) h
    simp [flat, flat_srcL, List.flatMap_append]

variable (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
variable (hcall : CallSoundR genv ae dim D Bmax Rmax pol eps L admC)
variable (ccz : Bool) (tof : TofForm) (admS : Circ → VarEnv → Nat → Prop)
variable (hrun : RunSoundR genv ae dim D Bmax Rmax pol eps L ccz tof
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off))
include hcall hrun

set_option linter.unusedSectionVars false in -- the other half of the pair uses it
mutual
/-- **The pass chain is sound at every parameter point** (list form, with pending runs). -/
theorem level_sound_with :
    ∀ (is : List (Item Run)) (σ : Cursor) (ps : List Run) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ ps, r.Faithful) → (∀ r ∈ leavesL is, r.Faithful) →
      allocL σ (blocksOf ccz tof ps) (Item.mapLeavesList (tirW ccz tof) is) = some (out, σ') →
      ∀ (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap),
        GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
        (∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨
          admS r.src env (cfg.dataOff.eval env ae)) →
        AdmitL admC admS D ae env (cfg.dataOff.eval env ae) is →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf ++ is)) out
  | [], σ, ps, out, σ', _, _, halloc, cfg, env, st, bb, am, hL, hst, hps, _ => by
      simp only [Item.mapLeavesList_nil, allocL, Option.some.injEq] at halloc
      have hout : out = (blockAt σ (blocksOf ccz tof ps)).1 := by rw [halloc]
      subst hout
      simpa [blockAt] using pendL_sound_with gs genv ae dim D Bmax Rmax pol eps ccz tof _ hrun
        cfg hL env σ ps 0 0 st bb am hst hps
  | .leaf r :: rest, σ, ps, out, σ', hfp, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm => by
      have hr : r.Faithful := hfi r (by simp [leavesL, leavesI])
      have h' : allocL σ (blocksOf ccz tof (ps ++ [r])) (Item.mapLeavesList (tirW ccz tof) rest) =
          some (out, σ') := by
        simpa [allocL, Item.mapLeaves, tirW_faithful ccz tof hr, blocksOf] using halloc
      have := level_sound_with rest σ (ps ++ [r]) out σ'
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfp x hx
          · simp at hx; subst hx; exact hr)
        (fun x hx ↦ hfi x (by simp [leavesL, hx]))
        h' cfg env st bb am hL hst
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hps x hx
          · simp at hx; subst hx; exact hadm.1)
        hadm.2
      simpa [List.map_append, List.append_assoc] using this
  | .meas q k :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.meas q k) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.meas q k) _ out₁ σ₁ (by simp [leavesI])
          h cfg env st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .embed o b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.embed o b) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.embed o b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .loop κ v lo hi b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst,
      hps, hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.loop κ v lo hi b) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.loop κ v lo hi b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .ite p x y :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.ite p x y) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.ite p x y) _ out₁ σ₁
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI] at hz ⊢; tauto)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun z hz ↦ hfi z (by simp [leavesL, leavesI, hz])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .cond s b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.cond s b) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.cond s b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .condPar v n s q b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst,
      hps, hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.condPar v n s q b) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.condPar v n s q b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .call g as m :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step_with gs genv ae dim D Bmax Rmax pol eps ccz tof admS hrun cfg hL env σ ps
        (.call g as m) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound_with (.call g as m) _ out₁ σ₁ (by simp [leavesI]) h
          cfg env st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using level_sound_with rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst

/-- **The pass chain is sound at every parameter point** (item form). -/
theorem item_sound_with :
    ∀ (it : Item Run) (σ : Cursor) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ leavesI it, r.Faithful) →
      allocI σ (it.mapLeaves (tirW ccz tof)) = some (out, σ') →
      ∀ (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap),
        GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
        AdmitI admC admS D ae env (cfg.dataOff.eval env ae) it →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcI it) out
  | .leaf _, _, _, _, _, halloc, _, _, _, _, _, _, _, _ => by
      simp [Item.mapLeaves, allocI] at halloc
  | .meas q k, σ, out, σ', _, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact meas_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst q k hadm.1
        hadm.2.1 hadm.2.2
  | .cond s b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_sound_with b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx))
        (by simpa [blocksOf] using hrb) cfg env st bb am hL hst (by simp) hadm.2.2
      exact cond_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am s hadm.1 hadm.2.1
        (srcL b) rb.1 (by simpa using hb)
  | .call g as m, σ, out, σ', _, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact hcall g as m cfg env st bb am hL hst hadm
  | .condPar v n s q b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hsc, hrs, hpb, hbadm⟩ := hadm
      obtain ⟨k, reg⟩ := s
      simp only at hsc
      subst hsc
      exact condPar_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst v n k q
        (mAt σ.recd 0) rfl (srcL b) rb.1 hrs hpb (fun st bb am hst ↦ by
          simpa using level_sound_with b ⟨σ.anc, .add σ.recd (.lit 1)⟩ [] rb.1 rb.2 (by simp)
            (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb)
            cfg env st bb am hL hst (by simp) hbadm)
  | .embed o b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_sound_with b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx))
        (by simpa [blocksOf] using hrb)
        { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) }
        env st bb am (hL.embed _) hst (by simp)
        (by simpa [nexpr_eval, AdmitI] using hadm)
      exact embed_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am o (srcL b) rb.1
        (by simpa using hb)
  | .ite p x y, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · rename_i rx ry hx hy
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        obtain ⟨rfl, rfl⟩ := halloc
        apply ite_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am p
        cases hp : p.eval env ae
        · simpa [hp] using level_sound_with y σ [] ry.1 ry.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [blocksOf] using hy)
            cfg env st bb am hL hst (by simp) (hadm.2 hp)
        · simpa [hp] using level_sound_with x σ [] rx.1 rx.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [blocksOf] using hx)
            cfg env st bb am hL hst (by simp) (hadm.1 hp)
      · simp at halloc
  | .loop κ v lo hi b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · simp at halloc
      · rename_i rf _
        split at halloc
        · rename_i Wa Wm _ _
          split at halloc
          · obtain ⟨rb, hrb, he⟩ := Option.map_eq_some_iff.mp halloc
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have hdata : ∀ e : VarEnv, cfg.dataOff.eval e ae = cfg.dataOff.eval env ae :=
              fun e ↦ by rw [hL.closed.data e, hL.closed.data env]
            have trip := fun (e : VarEnv)
              (hadm' : AdmitL admC admS D ae e (cfg.dataOff.eval env ae) b)
                (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) ↦ by
              have := level_sound_with b (σ.trip v lo Wa Wm) [] rb.1 rb.2 (by simp)
                (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb)
                cfg e st bb am hL hst (by simp) (by rwa [hdata e])
              simpa using this
            cases κ with
            | asc =>
                exact forRange_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am
                  hst v lo hi
                  (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
            | head =>
                exact forRangeH_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am
                  hst v lo hi
                  (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
            | desc =>
                exact forRangeDown_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am
                  hst v hi (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
          · simp at halloc
        · simp at halloc
end

#verify_clean level_sound_with
#verify_clean item_sound_with

omit hcall hrun

/-- **The pass chain with the optional window rule**, kernel-evaluable: P4 by Toffoli form
(`mergeW`), P5 with the window rules and each run's read (`selectIRWith`). -/
def compileKW (ccz : Bool) (tof : TofForm) (c : Circ) : Option QParamPPMAST :=
  (dict c).bind fun R => (allocL origin [] (selectIRWith ccz tof (mergeW tof R))).map Prod.fst

omit gs in
theorem compileKW_false (c : Circ) : compileKW false .off c = compileK c := by
  simp only [compileKW, compileK, selectIRWith_false]
  rfl

omit gs in
theorem compileKW_false_eq : compileKW false .off = compileK := funext compileKW_false

/-- **The pass chain is sound, with or without `S-CCZ` and `S-CCX`**, from any scoper base and
allocator state. -/
theorem compile_sound_at_with (hcall : CallSoundR genv ae dim D Bmax Rmax pol eps L admC)
    (hrun : RunSoundR genv ae dim D Bmax Rmax pol eps L ccz tof
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off))
    (c : Circ) (T : QParamPPMAST) (hT : compileKW ccz tof c = some T)
    (hshift : rawShiftFree c = true) (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat)
    (am : AMap) (hst : ClosedE ae st.base) (hL : GLayout cfg ae dim D Bmax Rmax)
    (hadm : ∀ R, dict c = some R → AdmitL admC admS D ae env (cfg.dataOff.eval env ae) R) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am c T := by
  simp only [compileKW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨R, hR, ⟨T', σ'⟩, ha, rfl⟩ := hT
  have hD := Dict_of_dict hR
  rw [selectIRWith_merge] at ha
  have h := level_sound_with gs genv ae dim D Bmax Rmax pol eps admC hcall ccz tof admS hrun
    (markReadsL R) origin [] T' σ' (by simp)
    (leavesL_markReadsL _ (fun _ _ h ↦ h) R (dict_faithful hD)) (by simpa [blocksOf] using ha)
    cfg env st bb am hL hst (by simp) (admitL_markReadsL admC admS D ae R env _ (hadm R hR))
  exact Sound.source_congr gs genv ae dim D Bmax Rmax pol eps (dict_regroup hD hshift)
    (by simpa [srcL_markReadsL] using h)

#verify_clean compile_sound_at_with

end FormalRV.Descent.Passes
