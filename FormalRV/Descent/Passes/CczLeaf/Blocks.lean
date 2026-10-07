import FormalRV.Descent.Passes.CczLeaf.Mixed

/-!
# Blocks of runs under the window rule

`tirW ccz ccx` is P5 ∘ P4 on one run with the optional rules `S-CCZ` and `S-CCX`; without the options it is `tir`.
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
def tirW (ccz ccx : Bool) (r : Run) : Block := selectRun ccz ccx (mergeRun r).dist (mergeRun r).rots

theorem tirW_false (r : Run) : tirW false false r = tir r := selectRun_false _ _

/-- The block of a run's source. -/
def selC (ccz ccx : Bool) (c : Circ) : Block :=
  selectRun ccz ccx (RunCertificateProducer.distinct c) (merged c)

theorem selC_false (c : Circ) : selC false false c = (merged c).map select := selectRun_false _ _

theorem tirW_faithful (ccz ccx : Bool) {r : Run} (h : r.Faithful) : tirW ccz ccx r = selC ccz ccx r.src := by
  simp only [tirW, selC, mergeRun, merged, h.1, h.2]

/-- The pending block of a list of runs. -/
def blocksOf (ccz ccx : Bool) (ps : List Run) : Block := ps.flatMap fun r ↦ selC ccz ccx r.src

theorem blocksOf_false (ps : List Run) : blocksOf false false ps = (rotsOf ps).map select := by
  simp only [blocksOf, selC_false, rotsOf, List.map_flatMap]

theorem selectIRWith_merge (ccz ccx : Bool) (R : RotIR) :
    selectIRWith ccz ccx (merge R) = Item.mapLeavesList (tirW ccz ccx) R :=
  (mapLeaves_comp mergeRun (fun r ↦ selectRun ccz ccx r.dist r.rots)).2 R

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

/-- ★ **The run rule, as a hypothesis**: every admitted run, at any block offsets and from any
state, is sound against its block. -/
def RunSound (ccz ccx : Bool) (adm : Circ → VarEnv → Nat → Prop) : Prop :=
  ∀ (cfg : Placement) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ) (st : ACursor)
    (bb : Nat) (am : AMap), GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
    adm c env (cfg.dataOff.eval env ae) →
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn (selC ccz ccx c)))

/-- Without the window rules: exact runs and admitted synthesised runs. -/
theorem runSound_false (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSound gs genv ae dim D Bmax Rmax pol eps admS) :
    RunSound gs genv ae dim D Bmax Rmax pol eps false false
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off) := by
  intro cfg env σ n mn c st bb am hL hst h
  rw [selC_false]
  exact pend1_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ⟨[], [], c⟩ n mn
    st bb am hst h

/-- With a certified policy: every checked run, with or without the window rule. -/
theorem runSound_mixed (ccz ccx : Bool) (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) :
    RunSound gs genv ae dim D Bmax Rmax pol eps ccz ccx (MixedOK D ae) :=
  fun cfg env σ n mn c st bb am hL hst h ↦
    mixed_sound_with hcert cfg hL env σ ccz ccx n mn c st bb am hst h

/-- ★ **Pending runs**, flushed at block offsets `n mn`. -/
theorem pendL_sound_with (ccz ccx : Bool) (adm : Circ → VarEnv → Nat → Prop)
    (hrun : RunSound gs genv ae dim D Bmax Rmax pol eps ccz ccx adm) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) :
    ∀ (ps : List Run) (n mn : Nat) (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base → (∀ r ∈ ps, adm r.src env (cfg.dataOff.eval env ae)) →
      Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am (srcL (ps.map .leaf))
        (QParamPPMAST.seqAll (blockList σ n mn (blocksOf ccz ccx ps)))
  | [], _, _, st, bb, am, hst, _ => by
      simpa [blocksOf, blockList, srcL, QParamPPMAST.seqAll] using
        skip_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst
  | [r], n, mn, st, bb, am, hst, hok => by
      simpa [blocksOf, srcL] using hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp))
  | r :: r' :: ps, n, mn, st, bb, am, hst, hok => by
      have h := Sound.seqAll gs genv ae dim D Bmax Rmax pol eps
        (hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp)))
        (fun st bb am hst ↦ pendL_sound_with ccz ccx adm hrun cfg hL env σ (r' :: ps)
          (n + Block.anc (selC ccz ccx r.src)) (mn + Block.recs (selC ccz ccx r.src)) st bb am hst
          (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_appendB] at h
      simpa [blocksOf, srcL] using h

end Pending

#verify_clean pendL_sound_with
#verify_clean runSound_mixed

end FormalRV.Descent.Passes
