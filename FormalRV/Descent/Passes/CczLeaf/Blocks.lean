import FormalRV.Descent.Passes.CczLeaf.Mixed

/-!
# Blocks of runs under the window rule

`tirW ccz tof` is P5 ∘ P4 on one run with the optional rules `S-CCZ` and the Toffoli window rule
`tof` (`S-CCX`, `S-ACCX`, or `S-AND` at the head of the run); without the options it is `tir`.
Pending runs flush as the concatenation of their blocks (`pendL_sound_with`).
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

/-- P5 ∘ P4 on one run, with the optional window rule. -/
def tirW (ccz : Bool) (tof : TofForm) (r : Run) : Block :=
  selectRunSrc ccz tof (mergeRun r).dist (mergeRun r).rots (mergeRun r).src

theorem tirW_false (r : Run) : tirW false .off r = tir r := selectRun_false _ _

/-- The block of a run's source. -/
def selC (ccz : Bool) (tof : TofForm) (c : Circ) : Block :=
  selectRunSrc ccz tof (RunCertificateProducer.distinct c) (merged c) c

theorem selC_false (c : Circ) : selC false .off c = (merged c).map select := selectRun_false _ _

/-- Away from `.andOpen`, the block of a run's source is `selectRun`'s. -/
theorem selC_of_ne {ccz : Bool} {tof : TofForm} (h : tof ≠ .andOpen) (c : Circ) :
    selC ccz tof c = selectRun ccz tof (RunCertificateProducer.distinct c) (merged c) :=
  selectRunSrc_of_ne h _ _ _

theorem tirW_faithful (ccz : Bool) (tof : TofForm) {r : Run} (h : r.Faithful) : tirW ccz tof r = selC ccz tof r.src := by
  simp only [tirW, selC, mergeRun, merged, h.1, h.2]

/-- The pending block of a list of runs. -/
def blocksOf (ccz : Bool) (tof : TofForm) (ps : List Run) : Block := ps.flatMap fun r ↦ selC ccz tof r.src

theorem blocksOf_false (ps : List Run) : blocksOf false .off ps = (rotsOf ps).map select := by
  simp only [blocksOf, selC_false, rotsOf, List.map_flatMap]

theorem selectIRWith_merge (ccz : Bool) (tof : TofForm) (R : RotIR) :
    selectIRWith ccz tof (merge R) = Item.mapLeavesList (tirW ccz tof) R :=
  (mapLeaves_comp mergeRun (fun r ↦ selectRunSrc ccz tof r.dist r.rots r.src)).2 R

/-- Sites and records a block consumes. -/
def Block.anc (ts : Block) : Nat := (ts.map Tmpl.anc).sum
def Block.recs (ts : Block) : Nat := (ts.map Tmpl.recs).sum

theorem blockList_appendB (σ : Cursor) :
    ∀ (A B : Block) (n mn : Nat),
      blockList σ n mn (A ++ B) =
        blockList σ n mn A ++ blockList σ (n + Block.anc A) (mn + Block.recs A) B
  | [], B, n, mn => by simp [blockList, Block.anc, Block.recs]
  | t :: A, B, n, mn => by
      simp only [List.cons_append, blockList, blockList_appendB σ A B, Block.anc, Block.recs,
        List.map_cons, List.sum_cons, Nat.add_assoc]

section Pending

variable (gs : GadgetEnv) (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)

/-- **The run rule, as a hypothesis**: every admitted run, at any block offsets and from any
state, is sound against its block. -/
def RunSoundR (L : VarEnv → Nat → Circ → FormalRV.Framework.BaseCom dim → Prop) (ccz : Bool) (tof : TofForm) (adm : Circ → VarEnv → Nat → Prop) : Prop :=
  ∀ (cfg : Placement) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ) (st : ACursor)
    (bb : Nat) (am : AMap), GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
    adm c env (cfg.dataOff.eval env ae) →
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn (selC ccz tof c)))

/-- The run rule for the source's own execution. -/
abbrev RunSound (ccz : Bool) (tof : TofForm) (adm : Circ → VarEnv → Nat → Prop) : Prop :=
  RunSoundR genv ae dim D Bmax Rmax pol eps (GAt gs ae dim) ccz tof adm

variable {L : VarEnv → Nat → Circ → FormalRV.Framework.BaseCom dim → Prop} [Lowers gs ae dim L]
include gs

/-- Without the window rules: exact runs and admitted synthesised runs. -/
theorem runSound_false (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS) :
    RunSoundR genv ae dim D Bmax Rmax pol eps L false .off
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off) := by
  intro cfg env σ n mn c st bb am hL hst h
  rw [selC_false]
  exact pend1_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ⟨[], [], c⟩ n mn
    st bb am hst h

/-- With a certified policy: every checked run, with or without the window rules `S-CCZ`,
`S-CCX` and `S-ACCX`.  (Under `.andOpen` a run's block can be the AND template, a capsule for
"reset the target, then the Toffoli": `runSound_and`.) -/
theorem runSound_mixed (ccz : Bool) (tof : TofForm)
    (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (hand : tof ≠ .andOpen := by decide) :
    RunSound gs genv ae dim D Bmax Rmax pol eps ccz tof (MixedOK D ae) :=
  fun cfg env σ n mn c st bb am hL hst h ↦ by
    rw [selC_of_ne hand]
    exact mixed_sound_with hcert cfg hL env σ ccz tof n mn c st bb am hst h

/-- **Pending runs**, flushed at block offsets `n mn`. -/
theorem pendL_sound_with (ccz : Bool) (tof : TofForm) (adm : Circ → VarEnv → Nat → Prop)
    (hrun : RunSoundR genv ae dim D Bmax Rmax pol eps L ccz tof adm) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) :
    ∀ (ps : List Run) (n mn : Nat) (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base → (∀ r ∈ ps, adm r.src env (cfg.dataOff.eval env ae)) →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf))
        (QParamPPMAST.seqAll (blockList σ n mn (blocksOf ccz tof ps)))
  | [], _, _, st, bb, am, hst, _ => by
      simpa [blocksOf, blockList, srcL, QParamPPMAST.seqAll] using
        skip_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst
  | [r], n, mn, st, bb, am, hst, hok => by
      simpa [blocksOf, srcL] using hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp))
  | r :: r' :: ps, n, mn, st, bb, am, hst, hok => by
      have h := Sound.seqAll gs genv ae dim D Bmax Rmax pol eps
        (hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp)))
        (fun st bb am hst ↦ pendL_sound_with ccz tof adm hrun cfg hL env σ (r' :: ps)
          (n + Block.anc (selC ccz tof r.src)) (mn + Block.recs (selC ccz tof r.src)) st bb am hst
          (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_appendB] at h
      simpa [blocksOf, srcL] using h

end Pending

#verify_clean pendL_sound_with
#verify_clean runSound_mixed

end FormalRV.Descent.Passes
