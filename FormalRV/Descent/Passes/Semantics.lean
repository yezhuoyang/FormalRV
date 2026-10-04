import FormalRV.Descent.Passes.Allocation
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedTAllocation
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunCertificate

/-!
# Channel semantics of the pass chain — the template leaves

P5 emits five templates; P6 places them.  The two that do quantum work, the `|Y+⟩` π/4 gadget and
the `|T⟩` π/8 injection, are — as terms — the named-key instruction lists whose allocation and
channel laws the library already proves for ARBITRARY distinct record keys
(`NamedQuarterAllocation.allocated`, `NamedTAllocation.allocated`).  P6 threads its record keys
`mb+0, mb+1, …` where the older compiler wrote literal `0, 1, …`; the `.qppm` semantics
(`allocCircAt`) gives every write a fresh wire and resolves a read by its key, so only the
keys' distinctness inside one template matters.  This module states the identities and the
resulting leaf allocation facts.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM

/-- The π/4 template IS the named quarter gadget, with keys `mb+0`, `mb+1`. -/
theorem quarterAt_eq (a mb : GExpr) (r : RotSym) :
    quarterAt a mb r = QParamPPMAST.seqAll
      (NamedQuarterAllocation.instructions a (.add mb (.lit 0)) (.add mb (.lit 1)) r) := rfl

/-- The π/8 template IS the named injection, with sites `a, a+1, a+2` and keys `mb+0 … mb+4+1`. -/
theorem injectAt_eq (a mb : GExpr) (r : RotSym) :
    injectAt a mb r = QParamPPMAST.seqAll
      (NamedTAllocation.instructions a (.add a (.lit 1)) (.add a (.lit 2))
        (.add mb (.lit 0)) (.add mb (.lit 1))
        (.add (.add mb (.lit 2)) (.lit 0)) (.add (.add mb (.lit 2)) (.lit 1))
        (.add (.add mb (.lit 4)) (.lit 0)) (.add (.add mb (.lit 4)) (.lit 1)) r) := by
  cases h : r.neg <;>
    simp [injectAt, NamedTAllocation.instructions, h, quarterAt_eq, mAt,
      QParamPPMAST.seqAll, NamedQuarterAllocation.instructions]

/-- The named keys a template writes are pairwise distinct as syntax — the only property of keys
the `.qppm` semantics consults. -/
theorem keys_distinct (mb : GExpr) :
    (GExpr.add mb (.lit 0)) ≠ (GExpr.add mb (.lit 1)) ∧
    (GExpr.add (.add mb (.lit 2)) (.lit 0)) ≠ (GExpr.add (.add mb (.lit 2)) (.lit 1)) ∧
    (GExpr.add (.add mb (.lit 4)) (.lit 0)) ≠ (GExpr.add (.add mb (.lit 4)) (.lit 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! ## One template instance, through the `.qppm` semantics -/

section Leaf

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- The `.qppm` allocator's state after one P6 template instance with record base `mb`. -/
def namedAfter (cfg : Placement) (st : ACursor) (mb : GExpr) (r : RotSym) : ACursor :=
  match PrimitiveRotation.depth r with
  | 2 => NamedQuarterAllocation.after cfg st (.add mb (.lit 0)) (.add mb (.lit 1))
  | 3 => NamedTAllocation.after cfg st (.add mb (.lit 0)) (.add mb (.lit 1))
      (.add (.add mb (.lit 2)) (.lit 0)) (.add (.add mb (.lit 2)) (.lit 1))
      (.add (.add mb (.lit 4)) (.lit 0)) (.add (.add mb (.lit 4)) (.lit 1)) r.neg
  | _ => st

/-- ★ **A P6 template instance means the existing primitive rotation command.**  The record keys
P6 threads are irrelevant beyond their distinctness. -/
theorem inst_allocated (cfg : Placement) (st : ACursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site mb : GExpr) (r : RotSym) (hc : closedE r.exp = true)
    (hd : PrimitiveRotation.depth r ≤ 3) :
    AllocatedAs cfg st (namedAfter cfg st mb r) aenv dim env ((select r).inst site mb)
      (PrimitiveRotation.command cfg st env aenv site dim r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  obtain ⟨h01, h23, h45⟩ := keys_distinct mb
  rcases hz with hz | hz | hz | hz
  · have hs : select r = .phase := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simp only [hz, Tmpl.inst, namedAfter, PrimitiveRotation.command]
    exact AllocatedAs.nop cfg st aenv dim env
  · have hs : select r = .frame r.axis := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simp only [hz, Tmpl.inst, namedAfter, PrimitiveRotation.command]
    exact GenericRotationAllocation.frame_allocated cfg st aenv dim env r.axis
  · have hs : select r = .quarter r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simp only [hz, Tmpl.inst, namedAfter, PrimitiveRotation.command, quarterAt_eq]
    exact NamedQuarterAllocation.allocated cfg st aenv dim env site _ _ h01 r
  · have hs : select r = .inject r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simp only [hz, Tmpl.inst, namedAfter, PrimitiveRotation.command, injectAt_eq]
    exact NamedTAllocation.allocated cfg st aenv dim env _ _ _ _ _ _ _ _ _ h01 h23 h45 r

/-- The primitive command reads the allocator state only through its evaluated base. -/
theorem command_congr (cfg : Placement) (st st' : ACursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (r : RotSym)
    (hb : st.base.eval env aenv = st'.base.eval env aenv) (ρ : DensityMat dim) :
    c_eval (PrimitiveRotation.command cfg st env aenv site dim r) ρ =
      c_eval (PrimitiveRotation.command cfg st' env aenv site dim r) ρ := by
  unfold PrimitiveRotation.command
  split
  · rfl
  · simp only [GenericQuarterCapsule.signedQuarter, GenericRotationAllocation.quarterCom, hb]
  · exact NamedTAllocation.model cfg st st' aenv dim env _ _ _ _ _ _ r hb rfl rfl (fun _ => rfl) ρ
  · rfl

/-- …and P6's allocator state advances exactly as the existing compiler's does. -/
theorem namedAfter_base (cfg : Placement) (st st' : ACursor) (aenv : ArrEnv) (env : VarEnv)
    (mb : GExpr) (r : RotSym) (hb : st.base.eval env aenv = st'.base.eval env aenv) :
    (namedAfter cfg st mb r).base.eval env aenv =
      (PrimitiveRotation.after cfg st' r).base.eval env aenv := by
  unfold namedAfter PrimitiveRotation.after
  split
  · rename_i hz
    simp [hz, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
      GenericRotationAllocation.afterPrep, TInjectionPin.quarterCursor, TInjectionPin.advance,
      nexpr_eval, hb]
  · rename_i hz
    rw [NamedTAllocation.after_base]
    cases r.neg <;> simp [hz, TInjectionPin.injectionCursor, TInjectionPin.prefixCursor,
      TInjectionPin.quarterCursor, TInjectionPin.advance, nexpr_eval, hb]
  · split <;> simp_all

/-! ## A whole P6 block -/

open FormalRV.QParamSpecPPM.ExactRunComposition (Step commandFrom cleanPool junkFrom)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (items stages rightCommand)

/-- Right-associated: the templates of a block, instance by instance, denote the SAME command the
existing proof of the run uses — from the existing compiler's cursor chain `stL`, which differs
from the `.qppm` allocator's actual chain `stN` only in record keys. -/
theorem blockList_allocated (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (σ : Cursor) :
    ∀ (rs : List RotSym) (used mn : Nat) (stN stL : ACursor),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      stN.base.eval env aenv = stL.base.eval env aenv →
      ∃ stN', AllocatedAs cfg stN stN' aenv dim env
        (QParamPPMAST.seqAll (blockList σ used mn (rs.map select)))
        (rightCommand (stages cfg env aenv dim (items cfg σ.anc used stL rs)))
  | [], used, mn, stN, stL, _, _ => ⟨stN, by
      simpa [blockList, items, stages, rightCommand, QParamPPMAST.seqAll] using
        AllocatedAs.nop cfg stN aenv dim env⟩
  | r :: rs, used, mn, stN, stL, hprim, hb => by
      have hr := hprim r (by simp)
      have hleaf := inst_allocated cfg stN aenv dim env (.add σ.anc (.lit used))
        (.add σ.recd (.lit mn)) r hr.1 hr.2
      have hleaf' := hleaf.congr (fun ρ => (command_congr cfg stN stL aenv dim env _ r hb ρ).symm)
      have hanc : (select r).anc = rotAncSlots r := select_anc r
      obtain ⟨st₂, hrest⟩ := blockList_allocated cfg env aenv dim σ rs (used + rotAncSlots r)
        (mn + (select r).recs) (namedAfter cfg stN (.add σ.recd (.lit mn)) r)
        (PrimitiveRotation.after cfg stL r) (fun x hx => hprim x (by simp [hx]))
        (namedAfter_base cfg stN stL aenv env _ r hb)
      cases rs with
      | nil =>
          refine ⟨namedAfter cfg stN (.add σ.recd (.lit mn)) r, ?_⟩
          simpa [blockList, items, stages, rightCommand, QParamPPMAST.seqAll,
            PrimitiveRotation.step] using hleaf'
      | cons s ss =>
          refine ⟨st₂, ?_⟩
          have happ := hleaf'.app hrest
          simp only [List.map_cons, blockList, hanc] at happ ⊢
          simpa [items, stages, rightCommand, QParamPPMAST.seqAll, PrimitiveRotation.step]
            using happ

/-- ★ **A P6 block denotes the existing run command.** -/
theorem block_allocated (cfg : Placement) (st : ACursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (σ : Cursor) (rs : List RotSym)
    (hprim : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    ∃ st', AllocatedAs cfg st st' aenv dim env (blockAt σ (rs.map select)).1
      (commandFrom (stages cfg env aenv dim (items cfg σ.anc 0 st rs)) Com.cskip) := by
  obtain ⟨st', h⟩ := blockList_allocated cfg env aenv dim σ rs 0 0 st st hprim rfl
  exact ⟨st', h.congr fun ρ =>
    PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ⟩

/-- ★★ **A P6 block realises its rotation list, exactly, up to junk on its resources** — under
the existing compiler's finite admission `Ready` (bounds, data validity, resource separation). -/
theorem block_certificate (cfg : Placement) (st : ACursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (σ : Cursor) (rs : List RotSym) (data : List Nat)
    (h : PrimitiveRunCertificate.Ready cfg st env aenv dim σ.anc rs data) :
    ∃ st', AllocatedAs cfg st st' aenv dim env (blockAt σ (rs.map select)).1
        (commandFrom (stages cfg env aenv dim (items cfg σ.anc 0 st rs)) Com.cskip) ∧
      FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) rs
        (cleanPool (stages cfg env aenv dim (items cfg σ.anc 0 st rs)))
        (commandFrom (stages cfg env aenv dim (items cfg σ.anc 0 st rs)) Com.cskip)
        (junkFrom (stages cfg env aenv dim (items cfg σ.anc 0 st rs)) id) 0 := by
  obtain ⟨st', ha⟩ := block_allocated cfg st env aenv dim σ rs h.primitive
  exact ⟨st', ha, PrimitiveRunCertificate.certificate cfg st env aenv dim σ.anc rs data h⟩

open FormalRV.QParamSpecPPM.Junk (ApproxLowersUpToJunkOn) in
/-- ★★★ **P3–P6 on a straight-line source run.**  The block the pass chain emits for a run — its
gates' rotations, Clifford-merged, selected and allocated — exactly realises the source run on
clean resources, up to junk on those resources.  Inputs: the source gates' dictionary laws
(`RunDictionary.Certificate`, supplied by `GateDictionary.local_rule` under address validity),
the merge's commutation facts, and the existing finite admission `Ready` of the merged run. -/
theorem compiled_run_lowers {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {c : Circ}
    {rs : List RotSym} {ds : PauliAlgebra.DistinctWires} {Cs : BaseCom dim}
    (cfg : Placement) (st : ACursor) (σ : Cursor) (data : List Nat)
    (hd : RunDictionary.Certificate dim env aenv (cfg.dataOff.eval env aenv) c rs ds Cs)
    (Good : List PFactorS → Prop) (hg : RotMergeSoundness.GoodRun Good rs)
    (hc : RotMergeSoundness.AxesCommute ds Good dim env aenv (cfg.dataOff.eval env aenv))
    (hready : PrimitiveRunCertificate.Ready cfg st env aenv dim σ.anc
      (RotMerge.mergeCliffords ds rs) data) :
    ∃ st' Cp, AllocatedAs cfg st st' aenv dim env
        (blockAt σ ((RotMerge.mergeCliffords ds rs).map select)).1 Cp ∧
      ApproxLowersUpToJunkOn
        (cleanPool (stages cfg env aenv dim
          (items cfg σ.anc 0 st (RotMerge.mergeCliffords ds rs))))
        Cp Cs
        (junkFrom (stages cfg env aenv dim
          (items cfg σ.anc 0 st (RotMerge.mergeCliffords ds rs))) id) 0 := by
  obtain ⟨st', ha, hf⟩ := block_certificate cfg st env aenv dim σ _ data hready
  refine ⟨st', _, ha, fun ρ hρ => ?_⟩
  have h := hf.sound ρ hρ
  rw [FlushCertificate.ideal_merge dim env aenv _ rs ds Good hg hc, hd.ideal_eq] at h
  exact h

end Leaf

end FormalRV.Descent.Passes
