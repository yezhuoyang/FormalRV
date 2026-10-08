import FormalRV.Descent.Passes.CczLeaf.LocW

/-!
# The located-noise chain under the window rule

`level_W_with`, `item_W_with`, `compile_W_at_with`: the structural induction of `LocatedAdmit`,
over the blocks of `tirW ccz tof`.  ⚠ Not for `S-ACCX` (`tof = .auto`): the data condition of its
template is not proved (`W_selectRun`), so every theorem here takes `tof ≠ .auto`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {D : Nat}

/-- ★ **Pending runs, each exact or synthesised, with or without `S-CCZ` and `S-CCX`.** -/
theorem pendL_W_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) (env : VarEnv) (off : Nat) (σ : Cursor) :
    ∀ (ps : List Run) (n mn : Nat),
      (∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off) →
      W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (blocksOf ccz tof ps)))
  | [], _, _, _ => by
      simpa [blocksOf, blockList, QParamPPMAST.seqAll] using W.skip (genv := genv) (ae := ae)
        (D := D) env off
  | r :: ps, n, mn, hok => by
      have hc : check D env ae off r.src = true := by
        rcases hok r (by simp) with h | h
        · exact h.1
        · exact h.1
      have h := W.seqAll (W_selC (genv := genv) env off σ ccz tof htof r.src n mn hc)
        (pendL_W_with ccz tof htof env off σ ps (n + Block.anc (selC ccz tof r.src))
          (mn + Block.recs (selC ccz tof r.src)) (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_appendB] at h
      simpa [blocksOf] using h

/-- One barrier item after pending runs, then the rest of the body. -/
theorem barrier_W_with (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto) (σ : Cursor) (ps : List Run) (it : Item Run) (rest : List (Item Run))
    (out : QParamPPMAST) (σ' : Cursor) (hnl : ∀ ts, it.mapLeaves (tirW ccz tof) ≠ .leaf ts)
    (halloc : allocL σ (blocksOf ccz tof ps)
      (it.mapLeaves (tirW ccz tof) :: Item.mapLeavesList (tirW ccz tof) rest) = some (out, σ'))
    (env : VarEnv) (off : Nat)
    (hps : ∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off)
    (hit : ∀ out₁ σ₁, allocI (blockAt σ (blocksOf ccz tof ps)).2 (it.mapLeaves (tirW ccz tof)) =
        some (out₁, σ₁) → W genv ae D env off out₁)
    (hrest : ∀ σ₁ out₂ σ₂, allocL σ₁ [] (Item.mapLeavesList (tirW ccz tof) rest) = some (out₂, σ₂) →
        W genv ae D env off out₂) :
    W genv ae D env off out := by
  rw [allocL_barrier _ _ _ _ hnl] at halloc
  split at halloc
  · simp at halloc
  · rename_i r₁ h₁
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp halloc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact W.seq (pendL_W_with ccz tof htof env off σ ps 0 0 hps)
      (W.seq (hit r₁.1 r₁.2 h₁) (hrest r₁.2 r.1 r.2 hr))

variable {admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
variable (hcall : CallW genv ae D admC)
variable (ccz : Bool) (tof : TofForm) (htof : tof ≠ .auto)
include hcall htof

mutual
/-- ★★★ **The compiled body has the data condition at every admitted parameter point** (list
form, with pending runs). -/
theorem level_W_with :
    ∀ (is : List (Item Run)) (σ : Cursor) (ps : List Run) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ ps, r.Faithful) → (∀ r ∈ leavesL is, r.Faithful) →
      allocL σ (blocksOf ccz tof ps) (Item.mapLeavesList (tirW ccz tof) is) = some (out, σ') →
      ∀ (env : VarEnv) (off : Nat),
        (∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off) →
        AdmitL admC (SynthOK D ae) D ae env off is → W genv ae D env off out
  | [], σ, ps, out, σ', _, _, halloc, env, off, hps, _ => by
      simp only [Item.mapLeavesList_nil, allocL, Option.some.injEq] at halloc
      have hout : out = (blockAt σ (blocksOf ccz tof ps)).1 := by rw [halloc]
      subst hout
      exact pendL_W_with ccz tof htof env off σ ps 0 0 hps
  | .leaf r :: rest, σ, ps, out, σ', hfp, hfi, halloc, env, off, hps, hadm => by
      have hr : r.Faithful := hfi r (by simp [leavesL, leavesI])
      have h' : allocL σ (blocksOf ccz tof (ps ++ [r])) (Item.mapLeavesList (tirW ccz tof) rest) =
          some (out, σ') := by
        simpa [allocL, Item.mapLeaves, tirW_faithful ccz tof hr, blocksOf] using halloc
      exact level_W_with rest σ (ps ++ [r]) out σ'
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfp x hx
          · simp at hx; subst hx; exact hr)
        (fun x hx ↦ hfi x (by simp [leavesL, hx]))
        h' env off
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hps x hx
          · simp at hx; subst hx; exact hadm.1)
        hadm.2
  | .meas q k :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.meas q k) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.meas q k) _ out₁ σ₁ (by simp [leavesI]) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .embed o b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.embed o b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.embed o b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .loop κ v lo hi b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.loop κ v lo hi b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.loop κ v lo hi b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .ite p x y :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.ite p x y) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.ite p x y) _ out₁ σ₁
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI] at hz ⊢; tauto)) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI, hz])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .cond s b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.cond s b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.cond s b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .condPar v n s q b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.condPar v n s q b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.condPar v n s q b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)
  | .call g as m :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W_with ccz tof htof σ ps (.call g as m) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W_with (.call g as m) _ out₁ σ₁ (by simp [leavesI]) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W_with rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [blocksOf] using h)
          env off (by simp) hadm.2)

/-- ★★★ **The compiled item has the data condition at every admitted parameter point.** -/
theorem item_W_with :
    ∀ (it : Item Run) (σ : Cursor) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ leavesI it, r.Faithful) →
      allocI σ (it.mapLeaves (tirW ccz tof)) = some (out, σ') →
      ∀ (env : VarEnv) (off : Nat),
        AdmitI admC (SynthOK D ae) D ae env off it → W genv ae D env off out
  | .leaf _, _, _, _, _, halloc, _, _, _ => by
      simp [Item.mapLeaves, allocI] at halloc
  | .meas q k, σ, out, σ', _, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact W.meas hadm.1 hadm.2.1
  | .cond s b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_W_with b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb) env off
        (by simp) hadm.2.2
      exact W.cond hadm.2.1 hb
  | .call g as m, σ, out, σ', _, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact hcall g as m env off hadm
  | .condPar v n s q b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hsc, hrs, hpb, hbadm⟩ := hadm
      obtain ⟨k, reg⟩ := s
      simp only at hsc
      subst hsc
      exact W.condPar v n k q (mAt σ.recd 0) rfl rb.1 hrs
        (level_W_with b ⟨σ.anc, .add σ.recd (.lit 1)⟩ [] rb.1 rb.2 (by simp)
          (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb) env off
          (by simp) hbadm)
  | .embed o b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_W_with b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb) env
        (off + o.eval env ae) (by simp) (by simpa [AdmitI] using hadm)
      exact W.embed hb
  | .ite p x y, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · rename_i rx ry hx hy
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        obtain ⟨rfl, rfl⟩ := halloc
        apply W.ite
        cases hp : p.eval env ae
        · simpa [hp] using level_W_with y σ [] ry.1 ry.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [blocksOf] using hy)
            env off (by simp) (hadm.2 hp)
        · simpa [hp] using level_W_with x σ [] rx.1 rx.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [blocksOf] using hx)
            env off (by simp) (hadm.1 hp)
      · simp at halloc
  | .loop κ v lo hi b, σ, out, σ', hf, halloc, env, off, hadm => by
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
            have trip := fun (e : VarEnv)
                (hadm' : AdmitL admC (SynthOK D ae) D ae e off b) ↦
              level_W_with b (σ.trip v lo Wa Wm) [] rb.1 rb.2 (by simp)
                (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [blocksOf] using hrb)
                e off (by simp) hadm'
            cases κ with
            | asc => exact W.forRange (fun k hk ↦ trip _ (hadm k hk))
            | head => exact W.forRangeH (fun k hk ↦ trip _ (hadm k hk))
            | desc => exact W.forRangeDown (fun k hk ↦ trip _ (hadm k hk))
          · simp at halloc
        · simp at halloc
end

/-- ★★★★ **A compiled body has the data condition** at every parameter point where its IR is
admitted. -/
theorem compile_W_at_with (c : Circ) (T : QParamPPMAST) (hT : compileKW ccz tof c = some T) (env : VarEnv)
    (off : Nat) (hadm : ∀ R, dict c = some R → AdmitL admC (SynthOK D ae) D ae env off R) :
    W genv ae D env off T := by
  simp only [compileKW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨R, hR, ⟨T', σ'⟩, ha, rfl⟩ := hT
  have hD' := Dict_of_dict hR
  rw [selectIRWith_merge] at ha
  exact level_W_with hcall ccz tof htof R origin [] T' σ' (by simp) (dict_faithful hD')
    (by simpa [blocksOf] using ha) env off (by simp) (hadm R hR)

omit hcall htof

#verify_clean level_W_with
#verify_clean compile_W_at_with

end FormalRV.Descent.Passes
