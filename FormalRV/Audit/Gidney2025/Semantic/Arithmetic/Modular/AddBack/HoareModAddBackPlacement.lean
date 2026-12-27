import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareConditionalAddSourcePlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackSourceData

/-!
# Add-back at a caller offset

This module places the add-back at a caller offset: it copies the wrap bit, consumes the placed conditional
source contract, and releases into the original absolute persistent record. It states the `Layout`, data,
input and output, the composite `command` with `sequence`, the `placement` with its data, input and output
facts, `requires_of_layout`, the lowering (`lower`, `call_lower`) and the `frame`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackPlacement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoareAddNoCarry
open ModAddBackRow (flagW releaseCell)
open HoareModAddBackChain (wrap result records copy_cells release_cells)
open ResourceProof (gDefs gGadgets)

structure Layout (dim off bits cb rOff : Nat) : Prop where
  width : 1 ≤ bits
  records_after : off+3*(bits+2) ≤ cb
  persistent_after : bits ≤ rOff
  records_fit : cb+rOff+1 ≤ dim

theorem Layout.child {dim off bits cb rOff : Nat} (h : Layout dim off bits cb rOff) :
    HoareConditionalAddPlacement.Layout dim off (bits+1) cb (flagW bits) := by
  obtain ⟨hw,ha,hp,hf⟩ := h
  refine ⟨by omega,by omega,?_,?_,by omega⟩ <;> unfold flagW <;> omega

def data (off bits b : Nat) := dataCellsAt off (bits+1) 0 b
def input (off bits cb rOff b : Nat) :=
  (off+flagW bits,false)::(data off bits b ++ records bits cb rOff)
def output (off bits b : Nat) := (off+flagW bits,false)::data off bits b

theorem data_fit (dim off bits cb rOff b : Nat) (h : Layout dim off bits cb rOff) :
    ∀ p ∈ data off bits b, p.1 < dim := by
  intro p hp
  have := dataCellsAt_bound off (bits+1) 0 b p hp
  have := h.records_after; have := h.records_fit; omega

theorem input_fit (dim off bits cb rOff b : Nat) (h : Layout dim off bits cb rOff) :
    ∀ p ∈ input off bits cb rOff b, p.1 < dim := by
  have hd := h.records_after; have hp := h.persistent_after; have hf := h.records_fit
  intro p hp'
  rcases List.mem_cons.mp hp' with rfl | hp'
  · unfold flagW; dsimp; omega
  rcases List.mem_append.mp hp' with hp' | hp'
  · exact data_fit _ _ _ _ _ _ h p hp'
  rcases List.mem_append.mp hp' with hp' | hp'
  · obtain ⟨i,hi,rfl⟩ := (mem_zeroBandCells _ _ _).mp hp'; dsimp; omega
  · have he : p = (cb+rOff,false) := by simpa using! hp'
    subst p; dsimp; omega

noncomputable def command (dim off bits p cb rOff : Nat) : BaseCom dim :=
  .useq (.embedU (BaseUCom.CNOT (off+(3*bits+1)) (off+flagW bits)))
    (.useq (HoareConditionalAddPlacement.command dim off (bits+1) cb p (flagW bits))
      (releaseCell dim (off+flagW bits) (cb+rOff)))

/-- Every internal postcondition supplies the next precondition, including the
fresh persistent record retained through the conditional-adder implementation. -/
theorem sequence (dim off bits p cb rOff b : Nat) (c : Ctx)
    (h : Layout dim off bits cb rOff) (hb : b < 2^(bits+1)) :
    CellStep dim (command dim off bits p cb rOff)
      (input off bits cb rOff b) (output off bits (result bits p b)) := by
  have hd := h.records_after; have hp := h.persistent_after; have hr := h.records_fit
  have hf : off+flagW bits < cb := by unfold flagW; omega
  have hfit := input_fit dim off bits cb rOff b h
  have hcopy := copy_cells dim (off+(3*bits+1)) (off+flagW bits) (b.testBit bits)
    (data off bits b ++ records bits cb rOff) (by omega) (by omega)
    (by unfold flagW; omega)
    (by intro q hq; exact hfit q (List.mem_cons_of_mem _ hq)) (by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have := dataCellsAt_bound _ _ _ _ q hq; unfold flagW; omega
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨i,hi,rfl⟩ := (mem_zeroBandCells _ _ _).mp hq; dsimp; omega
        · have he : q = (cb+rOff,false) := by simpa using! hq
          subst q; dsimp; omega) (by
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨(3*bits+1,b.testBit bits),?_,rfl⟩
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨bits,List.mem_range.mpr (by omega),rfl⟩)
  have hw : (wrap bits b).testBit 0 = b.testBit bits := by
    unfold wrap; cases b.testBit bits <;> decide
  have hcall := HoareConditionalAddPlacement.sequence dim off (bits+1) cb p
    (flagW bits) (wrap bits b) b c h.child (by unfold wrap; split <;> omega) hb
  rw [HoareConditionalAddPlacement.state_data,HoareConditionalAddPlacement.state_data] at hcall
  simp only [HoareConditionalAddPlacement.records,ite_true,Bool.false_eq_true,ite_false,
    List.append_nil,hw,Nat.add_sub_cancel] at hcall
  have hcall' : CellStep dim (HoareConditionalAddPlacement.command dim off (bits+1) cb p (flagW bits))
      (((off+flagW bits,b.testBit bits)::data off bits b) ++ zeroBandCells cb bits)
      ((off+flagW bits,b.testBit bits)::data off bits (result bits p b)) := hcall
  have hframe := HoareConditionalAddSourcePlacement.frame dim off (bits+1) cb p (flagW bits)
    [(cb+rOff,false)] h.child (by simpa using! (show cb+rOff < dim by omega))
    (by intro q hq; have he : q = (cb+rOff,false) := by simpa using! hq
        subst q; dsimp; omega)
    (by intro q hq i hi; have he : q = (cb+rOff,false) := by simpa using! hq
        subst q; dsimp; omega)
  simp only [Nat.add_sub_cancel] at hframe
  have hmid : CellStep dim (HoareConditionalAddPlacement.command dim off (bits+1) cb p (flagW bits))
      ((off+flagW bits,b.testBit bits)::(data off bits b ++ records bits cb rOff))
      (((off+flagW bits,b.testBit bits)::data off bits (result bits p b)) ++ [(cb+rOff,false)]) := by
    intro ρ hρ
    have hfit' : ∀ q ∈ (off+flagW bits,b.testBit bits)::(data off bits b ++ records bits cb rOff),
        q.1 < dim := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · dsimp; omega
      · exact hfit q (List.mem_cons_of_mem _ hq)
    apply satCells_append
    · apply hcall' ρ
      apply satCells_of_sub dim
        ((off+flagW bits,b.testBit bits)::(data off bits b ++ records bits cb rOff)) _ hfit' _ ρ hρ
      intro q hq
      simpa only [records,List.mem_append,List.mem_cons,or_assoc] using!
        (Or.inl hq : q ∈ ((off+flagW bits,b.testBit bits)::data off bits b) ++ zeroBandCells cb bits ∨
          q ∈ [(cb+rOff,false)])
    · apply hframe ρ
      apply satCells_of_sub dim
        ((off+flagW bits,b.testBit bits)::(data off bits b ++ records bits cb rOff)) _ hfit' _ ρ hρ
      intro q hq
      simp only [List.mem_append] at hq
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append.mpr hq.symm))
  have hrelease := release_cells dim (off+flagW bits) (cb+rOff) (b.testBit bits)
    (data off bits (result bits p b)) (by omega) (by omega) (by omega)
    (data_fit _ _ _ _ _ _ h)
    (by intro q hq; have := dataCellsAt_bound _ _ _ _ q hq; unfold flagW; omega)
    (by intro q hq; have := dataCellsAt_bound _ _ _ _ q hq; omega)
  exact Triple.seq hcopy (Triple.seq hmid hrelease)

def placement (off bits : Nat) := HoareAddNoCarryPlacement.placeCell off (bits+2)

theorem data_placement (off bits b : Nat) :
    (HoareModAddBackChain.data bits b).map (placement off bits) = data off bits b := by
  apply List.map_congr_left
  intro p hp
  have := dataCells_bound (bits+1) 0 b p hp
  simp [placement,HoareAddNoCarryPlacement.placeCell,show p.1 < 3*(bits+2) by omega]

theorem input_placement (dim off bits cb rOff b : Nat) (h : Layout dim off bits cb rOff) :
    (HoareModAddBackChain.input bits cb rOff b).map (placement off bits) =
      input off bits cb rOff b := by
  have hd := h.records_after; have hp := h.persistent_after
  have hr : (zeroBandCells cb bits).map (placement off bits) = zeroBandCells cb bits := by
    conv_rhs => rw [← List.map_id (zeroBandCells cb bits)]
    apply List.map_congr_left
    intro q hq
    obtain ⟨i,hi,rfl⟩ := (mem_zeroBandCells _ _ _).mp hq
    simp [placement,HoareAddNoCarryPlacement.placeCell,show ¬ cb+i < 3*(bits+2) by omega]
  simp only [HoareModAddBackChain.input,records,List.map_cons,List.map_append,List.map_nil,
    data_placement,hr,input]
  have hflag : flagW bits < 3*(bits+2) := by unfold flagW; omega
  simp only [placement,HoareAddNoCarryPlacement.placeCell,hflag,ite_true,
    show ¬ cb+rOff < 3*(bits+2) by omega,ite_false]

theorem output_placement (off bits b : Nat) :
    (HoareModAddBackChain.output bits b).map (placement off bits) = output off bits b := by
  simp only [HoareModAddBackChain.output,List.map_cons,data_placement,output]
  have hflag : flagW bits < 3*(bits+2) := by unfold flagW; omega
  simp only [placement,HoareAddNoCarryPlacement.placeCell,hflag,ite_true]

theorem requires_of_layout (F dim off bits cb rOff : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hc : c.lookupVar "cb" = (cb : ℂ))
    (hr : c.lookupVar "rOff" = (rOff : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ))
    (ho : c.lookupVar "base" = (off : ℂ)) (h : Layout dim off bits cb rOff) :
    SProp'.holds gDefs F c HoareModAddBackSource.row.requires := by
  exact ⟨holds_le _ _ _ _ _ 1 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw) h.width,
    holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ off (3*(bits+2)) (valN_var _ _ _ _ _ ho)
        (evalF_mul_nat _ _ _ _ _ 3 (bits+2) (evalF_lit_any _ _ _ _)
          (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hw) (evalF_lit_any _ _ _ _))))
      (valN_var _ _ _ _ _ hc) h.records_after,
    holds_le _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hr) h.persistent_after,
    holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ 1
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc) (valN_var _ _ _ _ _ hr))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) h.records_fit⟩

/-- The actual source gadget lowers with shifted quantum wires and absolute records,
for every array environment used by the surrounding lookup program. -/
theorem lower (G dim off bits p cb rOff : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G+26) env (HoareModAddBackSource.call bits p cb rOff)).toBaseCom
      aenv dim env off = some (command dim off bits p cb rOff) := by
  change (Circ.seq (.CX (.lit (3*bits+1)) (.lit (flagW bits)))
    (.seq (elabAt gGadgets aenv (G+23) env
      (.call "conditionalAddPNC" [.lit (bits+1),.lit (flagW bits),.lit p,.lit cb] .idM))
      (.seq (.H (.lit (flagW bits)))
        (.seq (.measure (.lit (flagW bits)) (.lit (cb+rOff)))
          (.cif (.lit (cb+rOff)) (.X (.lit (flagW bits)))))))).toBaseCom aenv dim env off = _
  exact toBaseCom_seq aenv env off _ _ _ _ (by simp only [Circ.toBaseCom,nexpr_eval])
    (toBaseCom_seq aenv env off _ _ _ _
      (ConstAdders.g_conditionalAddPNC_lowerAt dim off (bits+1) (flagW bits) p cb G env env aenv)
      (by simp only [Circ.toBaseCom,nexpr_eval,releaseCell]))

theorem call_lower (G dim off bits p cb rOff : Nat) (env : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [bits,p,rOff,cb]) :
    (elabAt gGadgets aenv (G+26) env (.call HoareModAddBackSource.row.unit args .idM)).toBaseCom
      aenv dim env off = some (command dim off bits p cb rOff) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit bits,.lit p,.lit rOff,.lit cb] := by
    simpa only [List.map_map,List.map_cons,List.map_nil] using! congrArg (List.map GExpr.lit) he
  obtain ⟨d,hd⟩ : ∃ d, GadgetEnv.find gGadgets HoareModAddBackSource.row.unit = some d := ⟨_,rfl⟩
  change GadgetEnv.find gGadgets "gidneyModAddBackRec" = some d at hd
  have ha : elabAt gGadgets aenv (G+26) env (.call HoareModAddBackSource.row.unit args .idM) =
      elabAt gGadgets aenv (G+26) env (HoareModAddBackSource.call bits p cb rOff) := by
    change elabAt _ _ _ _ (.call "gidneyModAddBackRec" args .idM) = _
    rw [elab_call_idM gGadgets aenv (G+25) env hd args rfl]
    change _ = elabAt _ _ _ _ (.call "gidneyModAddBackRec" [.lit bits,.lit p,.lit rOff,.lit cb] .idM)
    rw [elab_call_idM gGadgets aenv (G+25) env hd [.lit bits,.lit p,.lit rOff,.lit cb] rfl,hlit]
    rfl
  rw [ha]
  exact lower G dim off bits p cb rOff env aenv

/-- The copy, conditional addition and release preserve the caller's outside registers.
Only the adder scratch is needed fresh for this frame consequence. -/
theorem frame (dim off bits p cb rOff : Nat) (L : List (Nat × Bool))
    (h : Layout dim off bits cb rOff) (hL : ∀ q ∈ L, q.1 < dim)
    (hdata : ∀ q ∈ L, q.1 < off ∨ off + 3 * (bits + 2) ≤ q.1)
    (hrec : ∀ q ∈ L, ∀ i < bits, q.1 ≠ cb + i)
    (hslot : ∀ q ∈ L, q.1 ≠ cb + rOff) :
    CellStep dim (command dim off bits p cb rOff) (L ++ zeroBandCells cb bits) L := by
  have hs := h.records_after
  have hcopy : CellStep dim
      (.embedU (BaseUCom.CNOT (off + (3 * bits + 1)) (off + flagW bits)))
      (L ++ zeroBandCells cb bits) (L ++ zeroBandCells cb bits) := by
    apply satCells_frame_of_avoids
    intro q hq
    apply ComAvoids.embedU
    rcases List.mem_append.mp hq with hq | hq
    · rcases hdata q hq with hlo | hhi <;> unfold flagW <;> constructor <;> omega
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hq
      unfold flagW; dsimp; constructor <;> omega
  have hcond := HoareConditionalAddSourcePlacement.frame_outside dim off (bits + 1)
    cb p (flagW bits) L h.child hL (by
      intro q hq; rcases hdata q hq with hlo | hhi
      · exact Or.inl hlo
      · exact Or.inr (by omega)) (by simpa only [Nat.add_sub_cancel] using! hrec)
  have hrelease : CellStep dim (releaseCell dim (off + flagW bits) (cb + rOff)) L L := by
    apply satCells_frame_of_avoids
    intro q hq
    have hf : q.1 ≠ off + flagW bits := by
      rcases hdata q hq with hlo | hhi <;> unfold flagW <;> omega
    exact .useq (.embedU _ hf) (.useq (ComAvoids.writeCell _ _ _ hf (hslot q hq))
      (ComAvoids.writeCell _ _ _ (hslot q hq) hf))
  exact Triple.seq hcopy (Triple.seq hcond hrelease)

#verify_clean frame
#verify_clean call_lower
#verify_clean sequence

end FormalRV.Audit.Gidney2025.HoareModAddBackPlacement
