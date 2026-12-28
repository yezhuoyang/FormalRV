import FormalRV.Descent.Passes.CczLeaf.Mixed

/-!
# Blocks of runs under the window rule

`tirW ccz tof` is P5 ∘ P4 on one run, P4 by Toffoli form (`mergeRunW`), with the optional rules
`S-CCZ` and the Toffoli window rule `tof` (`S-CCX`, `S-ACCX`, or `S-AND` at the head of the run, and
the cat form's rules under `.andOpen`) and the run's read; without the options it is `tir`.  Its
block is `selC` of the run's read and source (`tirW_faithful`).
`selectIRWith ccz tof (mergeW tof R)` is `tirW` over `markReadsL R` (`selectIRWith_merge`), whose
sources, leaves and admission are `R`'s (`srcL_markReadsL`, `leavesL_markReadsL`,
`admitL_markReadsL`).  Pending runs flush as the concatenation of their blocks (`pendL_sound_with`).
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

/-- P5 ∘ P4 on one run, with the optional window rule, P4 by Toffoli form, and the run's read. -/
def tirW (ccz : Bool) (tof : TofForm) (r : Run) : Block :=
  selectRunSrc ccz tof r.read (mergeRunW tof r).dist (mergeRunW tof r).rots (mergeRunW tof r).src

theorem tirW_false (r : Run) : tirW false .off r = tir r := selectRun_false _ _

/-- The block of a run with read `read` and source `c`. -/
def selC (ccz : Bool) (tof : TofForm) (read : Option GExpr) (c : Circ) : Block :=
  selectRunSrc ccz tof read (RunCertificateProducer.distinct c) (mergedW tof c) c

theorem selC_false (read : Option GExpr) (c : Circ) :
    selC false .off read c = (merged c).map select := selectRun_false _ _

/-- Away from `.andOpen`, the block of a run's source is `selectRun`'s. -/
theorem selC_of_ne {ccz : Bool} {tof : TofForm} (h : tof ≠ .andOpen) (read : Option GExpr)
    (c : Circ) :
    selC ccz tof read c = selectRun ccz tof (RunCertificateProducer.distinct c) (merged c) := by
  rw [selC, selectRunSrc_of_ne h, mergedW_of_ne h]

theorem tirW_faithful (ccz : Bool) (tof : TofForm) {r : Run} (h : r.Faithful) :
    tirW ccz tof r = selC ccz tof r.read r.src := by
  obtain ⟨h1, h2, h3⟩ := mergeRunW_faithful tof h
  simp only [tirW, selC, h1, h2, h3]

/-- The pending block of a list of runs. -/
def blocksOf (ccz : Bool) (tof : TofForm) (ps : List Run) : Block :=
  ps.flatMap fun r ↦ selC ccz tof r.read r.src

theorem blocksOf_false (ps : List Run) : blocksOf false .off ps = (rotsOf ps).map select := by
  simp only [blocksOf, selC_false, rotsOf, List.map_flatMap]

theorem selectIRWith_merge (ccz : Bool) (tof : TofForm) (R : RotIR) :
    selectIRWith ccz tof (mergeW tof R) = Item.mapLeavesList (tirW ccz tof) (markReadsL R) := by
  have hf : (fun r : Run ↦ selectRunSrc ccz tof r.read r.dist r.rots r.src) ∘ mergeRunW tof =
      tirW ccz tof := funext fun r ↦ by cases tof <;> rfl
  rw [selectIRWith, mergeW, markReadsL_mapLeaves _ (mergeRunW_setRead tof), ← hf]
  exact (mapLeaves_comp (mergeRunW tof)
    (fun r ↦ selectRunSrc ccz tof r.read r.dist r.rots r.src)).2 _

theorem blockList_appendB (σ : Cursor) :
    ∀ (A B : Block) (n mn : Nat),
      blockList σ n mn (A ++ B) =
        blockList σ n mn A ++ blockList σ (n + Block.anc A) (mn + Block.recs A) B
  | [], B, n, mn => by simp [blockList, Block.anc, Block.recs]
  | t :: A, B, n, mn => by
      simp only [List.cons_append, blockList, blockList_appendB σ A B, Block.anc, Block.recs,
        List.map_cons, List.sum_cons, Nat.add_assoc]

/-! ## Reads: `markReadsL` keeps sources, leaves and admission -/

theorem srcI_setRead (o : Option GExpr) (i : Item Run) : srcI (setRead o i) = srcI i := by
  cases o <;> cases i <;> rfl

theorem leavesI_setRead (o : Option GExpr) (i : Item Run) (P : Run → Prop)
    (hP : ∀ (r : Run) (q : GExpr), P r → P ⟨r.rots, r.dist, r.src, some q⟩)
    (h : ∀ r ∈ leavesI i, P r) : ∀ r ∈ leavesI (setRead o i), P r := by
  cases o with
  | none => exact h
  | some q =>
    cases i with
    | leaf r =>
      intro x hx
      simp only [setRead, leavesI, List.mem_singleton] at hx
      subst hx
      exact hP r q (h r (by simp [leavesI]))
    | _ => exact h

mutual
theorem srcI_markReadsI : ∀ i : Item Run, srcI (markReadsI i) = srcI i
  | .leaf _ => rfl
  | .meas _ _ => rfl
  | .cond s b => by simp only [markReadsI, srcI, srcL_markReadsL b]
  | .embed o b => by simp only [markReadsI, srcI, srcL_markReadsL b]
  | .loop .asc v lo hi b => by simp only [markReadsI, srcI, srcL_markReadsL b]
  | .loop .head v lo hi b => by simp only [markReadsI, srcI, srcL_markReadsL b]
  | .loop .desc v lo hi b => by simp only [markReadsI, srcI, srcL_markReadsL b]
  | .ite p x y => by simp only [markReadsI, srcI, srcL_markReadsL x, srcL_markReadsL y]
  | .call _ _ _ => rfl
  | .condPar v n s q b => by simp only [markReadsI, srcI, srcL_markReadsL b]

/-- **The reads do not change the source a program groups.** -/
theorem srcL_markReadsL : ∀ is : List (Item Run), srcL (markReadsL is) = srcL is
  | [] => rfl
  | [i] => by simp only [markReadsL, readOf, setRead, srcL, srcI_markReadsI i]
  | i :: j :: is => by
      have h := srcL_markReadsL (j :: is)
      simp only [markReadsL] at h ⊢
      simp only [srcL, srcI_setRead, srcI_markReadsI i, h]
end

mutual
theorem leavesI_markReadsI (P : Run → Prop)
    (hP : ∀ (r : Run) (q : GExpr), P r → P ⟨r.rots, r.dist, r.src, some q⟩) :
    ∀ i : Item Run, (∀ r ∈ leavesI i, P r) → ∀ r ∈ leavesI (markReadsI i), P r
  | .leaf _, h => h
  | .meas _ _, h => h
  | .cond _ b, h => leavesL_markReadsL P hP b h
  | .embed _ b, h => leavesL_markReadsL P hP b h
  | .loop _ _ _ _ b, h => leavesL_markReadsL P hP b h
  | .ite _ x y, h => by
      simp only [markReadsI, leavesI, List.mem_append] at h ⊢
      rintro r (hr | hr)
      · exact leavesL_markReadsL P hP x (fun z hz ↦ h z (Or.inl hz)) r hr
      · exact leavesL_markReadsL P hP y (fun z hz ↦ h z (Or.inr hz)) r hr
  | .call _ _ _, h => h
  | .condPar _ _ _ _ b, h => leavesL_markReadsL P hP b h

/-- **The reads keep every property of the leaves that does not look at the read** (faithfulness
is one). -/
theorem leavesL_markReadsL (P : Run → Prop)
    (hP : ∀ (r : Run) (q : GExpr), P r → P ⟨r.rots, r.dist, r.src, some q⟩) :
    ∀ is : List (Item Run), (∀ r ∈ leavesL is, P r) → ∀ r ∈ leavesL (markReadsL is), P r
  | [], h => h
  | i :: rest, h => by
      simp only [markReadsL, leavesL, List.mem_append] at h ⊢
      rintro r (hr | hr)
      · exact leavesI_setRead _ _ P hP (leavesI_markReadsI P hP i (fun z hz ↦ h z (Or.inl hz)))
          r hr
      · exact leavesL_markReadsL P hP rest (fun z hz ↦ h z (Or.inr hz)) r hr
end

section Admit

variable (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
variable (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv)

theorem admitI_setRead (o : Option GExpr) (i : Item Run) (env : VarEnv) (off : Nat)
    (h : AdmitI admC admS D ae env off i) : AdmitI admC admS D ae env off (setRead o i) := by
  cases o with
  | none => exact h
  | some q => cases i <;> exact h

mutual
theorem admitI_markReadsI : ∀ (i : Item Run) (env : VarEnv) (off : Nat),
    AdmitI admC admS D ae env off i → AdmitI admC admS D ae env off (markReadsI i)
  | .leaf _, _, _, h => h
  | .meas _ _, _, _, h => h
  | .cond _ b, env, off, h => ⟨h.1, h.2.1, admitL_markReadsL b env off h.2.2⟩
  | .embed o b, env, off, h => admitL_markReadsL b env _ h
  | .loop .asc v lo hi b, env, off, h => fun k hk ↦ admitL_markReadsL b _ off (h k hk)
  | .loop .head v lo hi b, env, off, h => fun k hk ↦ admitL_markReadsL b _ off (h k hk)
  | .loop .desc v lo hi b, env, off, h => fun k hk ↦ admitL_markReadsL b _ off (h k hk)
  | .ite p x y, env, off, h =>
      ⟨fun hp ↦ admitL_markReadsL x env off (h.1 hp), fun hp ↦ admitL_markReadsL y env off (h.2 hp)⟩
  | .call _ _ _, _, _, h => h
  | .condPar v n s q b, env, off, h => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, h2, ?_, admitL_markReadsL b env off h4⟩
      simpa only [srcL_markReadsL] using h3

/-- **The reads keep a program's admission.** -/
theorem admitL_markReadsL : ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat),
    AdmitL admC admS D ae env off is → AdmitL admC admS D ae env off (markReadsL is)
  | [], _, _, h => h
  | i :: rest, env, off, h =>
      ⟨admitI_setRead admC admS D ae _ _ env off (admitI_markReadsI i env off h.1),
        admitL_markReadsL rest env off h.2⟩
end

end Admit

section Pending

variable (gs : GadgetEnv) (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)

/-- **The run rule, as a hypothesis**: every admitted run, at any block offsets, from any state
and with any read, is sound against its block. -/
def RunSoundR (L : VarEnv → Nat → Circ → FormalRV.Framework.BaseCom dim → Prop) (ccz : Bool)
    (tof : TofForm) (adm : Circ → VarEnv → Nat → Prop) : Prop :=
  ∀ (cfg : Placement) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ) (st : ACursor)
    (bb : Nat) (am : AMap), GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
    adm c env (cfg.dataOff.eval env ae) → ∀ read : Option GExpr,
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn (selC ccz tof read c)))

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
  intro cfg env σ n mn c st bb am hL hst h read
  rw [selC_false]
  exact pend1_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ⟨[], [], c, none⟩
    n mn st bb am hst h

/-- With a certified policy: every checked run, with or without the window rules `S-CCZ`,
`S-CCX` and `S-ACCX`.  (Under `.andOpen` a run's block can be the AND template, a capsule for
"reset the target, then the Toffoli": `runSound_and`.) -/
theorem runSound_mixed (ccz : Bool) (tof : TofForm)
    (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (hand : tof ≠ .andOpen := by decide) :
    RunSound gs genv ae dim D Bmax Rmax pol eps ccz tof (MixedOK D ae) :=
  fun cfg env σ n mn c st bb am hL hst h read ↦ by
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
      simpa [blocksOf, blockList, srcL, QParamPPMAST.seqAll] using!
        skip_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst
  | [r], n, mn, st, bb, am, hst, hok => by
      simpa [blocksOf, srcL] using! hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp))
        r.read
  | r :: r' :: ps, n, mn, st, bb, am, hst, hok => by
      have h := Sound.seqAll gs genv ae dim D Bmax Rmax pol eps
        (hrun cfg env σ n mn r.src st bb am hL hst (hok r (by simp)) r.read)
        (fun st bb am hst ↦ pendL_sound_with ccz tof adm hrun cfg hL env σ (r' :: ps)
          (n + Block.anc (selC ccz tof r.read r.src)) (mn + Block.recs (selC ccz tof r.read r.src))
          st bb am hst
          (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_appendB] at h
      simpa [blocksOf, srcL] using! h

end Pending

#verify_clean pendL_sound_with
#verify_clean runSound_mixed

end FormalRV.Descent.Passes
