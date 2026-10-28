import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4Admission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract

/-!
# Fourth-step copy calls and the residue window

The actual fourth-step copy calls consume the maintained cascade contract. The parsed residue writer owns
every full-width window, including zero padding. This module proves the copy handoffs, not the intervening
arithmetic or its phases. `copy_rows` and `register_handoffs` give the copies, `writer_handoffs` the writer
handoffs and `padding_zero` the zero padding; `former_padding_regression` and `former_geometry_regression`
exhibit the layouts that a bound on the logical residue alone admitted, and `template_input_has_witness`,
`template_input_rejects_padding` and `template_input_rejects_workspace` check the basis template.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4Window

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard step_guard_iff step_arith_iff stepParameters)
open HoareCascadeContract (Geometry context command)
open HoareLoop1CopyCells (wordCells extend_cells)

def body : Circ := match GadgetEnv.find gGadgets "gLoop4Step" with
  | some d => d.body
  | none => .skip

def copyStatement : Circ := match body with
  | .seq s _ => s
  | _ => .skip

private def lastStatement : Circ → Circ
  | .seq _ rest => lastStatement rest
  | s => s

def uncopyStatement : Circ := lastStatement body

def args : List GExpr := [.var "w4", .lit 3,
  .add (.add (.var "resBase") (.mul (.lit 3) (.mul (.var "j") (.var "w4")))) (.lit 1),
  .lit 1, .var "addrBase"]

theorem source_calls : copyStatement = .call "cxCascade" args .idM ∧
    uncopyStatement = copyStatement := ⟨rfl, rfl⟩

def callEnv (v : String → Nat) : VarEnv := stepParameters.map (fun s ↦ (s, v s))

def values (v : String → Nat) : String → Nat
  | "n" => v "w4"
  | "cBase" => v "resBase" + 3 * (v "j" * v "w4") + 1
  | "cStride" => 3
  | "tBase" => v "addrBase"
  | "tStride" => 1
  | s => v s

theorem argument_values (v : String → Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (callEnv v) aenv) =
      [values v "n", values v "cStride", values v "cBase",
        values v "tStride", values v "tBase"] := rfl

theorem geometry (v : String → Nat) (h : StepGuard v) : Geometry (values v) := by
  rcases h with ⟨_, _, _, _, _, hj, _, _, _, _, hap, hpd, _, _, _, _, _, hpad⟩
  have hpp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans hpd
  have hjw := Nat.mul_le_mul_right (v "w4") hj
  simp only [Nat.succ_mul] at hjw
  refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  · intro k hk
    change v "resBase" + 3 * (v "j" * v "w4") + 1 + 3 * k < v "dim"
    change k < v "w4" at hk
    omega
  · intro k hk
    change v "addrBase" + 1 * k < v "dim"
    change k < v "w4" at hk
    omega
  · intro k l hk hl
    change v "resBase" + 3 * (v "j" * v "w4") + 1 + 3 * k ≠ v "addrBase" + 1 * l
    change k < v "w4" at hk
    omega

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 3) (callEnv v) copyStatement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (command (values v)) ∧
    (elabAt gGadgets aenv (G + 3) (callEnv v) uncopyStatement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (command (values v)) := by
  rw [source_calls.2, source_calls.1]
  exact ⟨HoareCascadeContract.call_lower G (values v) aenv (callEnv v) args
    (argument_values v aenv), HoareCascadeContract.call_lower G (values v) aenv
      (callEnv v) args (argument_values v aenv)⟩

/-- Both call sites reuse the coherent source row with every guard discharged. -/
theorem copy_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : StepGuard v) :
    ∀ α : Nat → ℂ, BlockAt SemanticProof.gCxCascReq gDefs (F + (v "w4" + 1))
      { context c (values v) with amps := ("α", α) :: c.amps }
      (v "dim") (command (values v)) := by
  have hb := HoareCascadeContract.block F c (values v)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  intro α
  exact hb α ((HoareCascadeContract.geometry_iff _
    { c with amps := ("α", α) :: c.amps } (values v)).mpr (geometry v h))

def window (v : String → Nat) (r : Nat) := r / 2 ^ (v "j" * v "w4") % 2 ^ v "w4"

def registers (v : String → Nat) (r a : Nat) : List (Nat × Bool) :=
  wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r ++
    wordCells (v "addrBase") 1 (v "w4") a

theorem window_bit (v : String → Nat) (r k : Nat) (hk : k < v "w4") :
    (window v r).testBit k = r.testBit (v "j" * v "w4" + k) := by
  simp [window, Nat.testBit_mod_two_pow, hk, Nat.testBit_div_two_pow, Nat.add_comm]

theorem registers_fit (v : String → Nat) (h : StepGuard v) (r a : Nat) :
    ∀ p ∈ registers v r a, p.1 < v "dim" := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hap, hpd, _, _, _, _, _, hpad⟩
  have hpp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans hpd
  intro p hp
  simp only [registers, wordCells, List.mem_append, List.mem_map, List.mem_range,
    Nat.one_mul] at hp
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega

/-- The source row supplies the active window; the frame rule retains the rest of the residue. -/
theorem toggle_registers (F : Nat) (c : Ctx) (v : String → Nat) (h : StepGuard v)
    (r a : Nat) (ha : a < 2 ^ v "w4") :
    CellStep (v "dim") (command (values v)) (registers v r a)
      (registers v r (xorNN (v "w4") a (window v r))) := by
  have hg := geometry v h
  have hw : window v r < 2 ^ v "w4" := Nat.mod_lt _ (Nat.two_pow_pos _)
  have row := HoareCascadeCells.source_cells F c (values v) hg (window v r) a hw ha
    (command (values v)) (copy_rows F c v h)
  have hfit := registers_fit v h r a
  rcases h with ⟨_, _, _, _, _, hj, _, _, _, _, hap, _, _, _, _, _, _, hpad⟩
  have hjw := Nat.mul_le_mul_right (v "w4") hj
  simp only [Nat.succ_mul] at hjw
  apply extend_cells row hfit
    (HoareCascadeCells.cells_fit _ hg _ _)
  · intro p hp
    simp only [HoareCascadeCells.cells, values, List.mem_append, List.mem_map,
      List.mem_range, Nat.one_mul] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨v "j" * v "w4" + k, List.mem_range.mpr (by omega), ?_⟩
      simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, window_bit v r k hk]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)
  · intro p hp
    simp only [registers, wordCells, List.mem_append, List.mem_map, List.mem_range,
      Nat.one_mul] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases hc : v "j" * v "w4" ≤ k ∧ k < v "j" * v "w4" + v "w4"
      · left
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨k - v "j" * v "w4", List.mem_range.mpr (by change _ < v "w4"; omega), ?_⟩
        have he : v "j" * v "w4" + (k - v "j" * v "w4") = k := by omega
        simp only [values]
        rw [window_bit v r _ (by omega), he]
        congr 1
        omega
      · right
        refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_⟩
        apply HoareCascadeContract.command_avoids <;> intro i hi <;>
          simp only [values, Nat.one_mul] at hi ⊢ <;> omega
    · left
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp [values]⟩)

/-- Copy prepares the exact lookup window; uncopy clears it and retains all padded residue bits. -/
theorem register_handoffs (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (callEnv v) copyStatement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (callEnv v) uncopyStatement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      ∀ r, CellStep (v "dim") C (registers v r 0) (registers v r (window v r)) ∧
        CellStep (v "dim") C (registers v r (window v r)) (registers v r 0) := by
  have h := ((step_guard_iff F c v hv).mp hr).2
  refine ⟨command (values v), (lower G v aenv).1, (lower G v aenv).2, ?_⟩
  intro r
  have hw : window v r < 2 ^ v "w4" := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hc := toggle_registers F c v h r 0 (Nat.two_pow_pos _)
  have hu := toggle_registers F c v h r (window v r) hw
  rw [HoareLoop1LookupAgreement.xor_zero_bounded _ _ hw] at hc
  rw [HoareLoop1CopyCells.xor_self] at hu
  exact ⟨hc, hu⟩

def dataBand (base : String) (len : SExpr) : Band := .strided .q
  (.add (.var base) (.lit 1))
  (.add (.add (.var base) (.mul (.lit 3) len)) (.lit 1)) (.lit 3)

def addressBand : Band := .range .q (.var "addrBase") (.add (.var "addrBase") (.var "w4"))
def productBand : Band := .range .q (.var "ppBase")
  (.add (.var "ppBase") (.pow (.lit 2) (.var "w4")))

def workBand (carry : Bool) : Band := if carry then .strided .q
  (.add (.var "accBase") (.lit 2))
  (.add (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 2)))) (.lit 2))
  (.lit 3) else .strided .q (.var "accBase")
    (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 1)))) (.lit 3)

def recordBand : Band := .range .q (.var "cb")
  (.add (.var "cb") HoareLoop4Admission.sizeExpr)

def inputWith (address : Writer) : Writer := (((((address.tensor
  (.ketConst false productBand)).tensor
  (.ketE (.var "acc") (dataBand "accBase" (.add (.var "f") (.lit 1))))).tensor
  (.ketE (.var "res") (dataBand "resBase" (.mul (.var "W4") (.var "w4"))))).tensor
  (.ketConst false (workBand false))).tensor (.ketConst false (workBand true))).tensor
  (.ketConst false recordBand)

def input : Writer := inputWith (.ketConst false addressBand)

def windowExpr : SExpr := .mod (.shr (.var "res") (.mul (.var "j") (.var "w4")))
  (.pow (.lit 2) (.var "w4"))

def addressed : Writer := inputWith (.ketE windowExpr addressBand)

/-- Prefix the parsed flat writer with its spectator word. This is syntax only. -/
def withSpectator : Writer → Writer
  | .tensor l r => (withSpectator l).tensor r
  | w => (Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor w

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "cb"))
  (.add (.var "res") (.mul (.pow (.lit 2) (.add (.var "ell") (.lit 1))) (.var "acc"))))

def family (w : Writer) : Ket := .sum "z" (.pow (.lit 2) (.var "cb"))
  (.sum "res" (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
    (.sum "acc" (.var "trunc") (.smul (.amp "α" ampIdx) (.w w))))

theorem source_binders : gL4StepReq.binders = [("i", some (.var "P")), ("α", none)] := rfl

def state (v : String → Nat) (r acc a : Nat) : List (Nat × Bool) :=
  (((((wordCells (v "addrBase") 1 (v "w4") a ++
    wordCells (v "ppBase") 1 (2 ^ v "w4") 0) ++
    wordCells (v "accBase" + 1) 3 (v "f" + 1) acc) ++
    wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r) ++
    wordCells (v "accBase") 3 (v "f" + 1) 0) ++
    wordCells (v "accBase" + 2) 3 (v "f" + 2) 0) ++
    zeroBandCells (v "cb") (HoareLoop4Admission.stepSize v)

theorem work_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (carry : Bool) :
    writerCells gDefs F c (.ketConst false (workBand carry)) =
      wordCells (v "accBase" + if carry then 2 else 0) 3
        (v "f" + if carry then 2 else 1) 0 := by
  have hlo : SExpr.evalF gDefs F c
      (if carry then .add (.var "accBase") (.lit 2) else .var "accBase") =
        ((v "accBase" + if carry then 2 else 0 : Nat) : ℂ) := by
    cases carry <;> simp [evalF_add_any, evalF_var_any, evalF_lit_any, hv, Nat.cast_add]
  have hhi : SExpr.evalF gDefs F c
      (if carry then
        .add (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 2)))) (.lit 2)
      else .add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 1)))) =
        ((v "accBase" + (if carry then 2 else 0) +
          3 * (v "f" + if carry then 2 else 1) : Nat) : ℂ) := by
    cases carry <;> simp [evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any,
      hv, Nat.cast_add, Nat.cast_mul]
    ring
  have hw : Band.wires gDefs F c (workBand carry) =
      strideWires (v "accBase" + if carry then 2 else 0) 3
        (v "f" + if carry then 2 else 1) := by
    cases carry <;>
      simp only [workBand, Bool.false_eq_true, if_false, if_true] at hlo hhi ⊢
    all_goals
      rw [wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi (evalF_lit_any _ _ _ _) (by decide),
        Nat.add_sub_cancel_left,
        stride_cells _ _ (by decide)]
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hw]
  simp only [wordCells, Nat.zero_testBit]

theorem data_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (base : String) (len E : SExpr) (n x : Nat)
    (hn : SExpr.evalF gDefs F c len = (n : ℂ))
    (hx : SExpr.evalF gDefs F c E = (x : ℂ)) :
    writerCells gDefs F c (.ketE E (dataBand base len)) = wordCells (v base + 1) 3 n x := by
  apply cellsEq_ketE_stride
  · rw [dataBand, wires_strided_q _ _ _ _ _ _ (v base + 1) (v base + 1 + 3 * n) 3
      (by simp [evalF_add_any, evalF_var_any, evalF_lit_any, hv, Nat.cast_add])
      (by simp [evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any, hv, hn,
        Nat.cast_add, Nat.cast_mul]; ring)
      (evalF_lit_any _ _ _ _) (by decide), Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]
  · exact valN_toN hx

theorem window_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs F c windowExpr = (window v (v "res") : ℂ) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  exact valN_mod _ _ _ _ _ _ _
    (valN_shr _ _ _ _ _ _ _ (vv "res")
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "j") (vv "w4")))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w4")) (Nat.two_pow_pos _)

theorem source_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs F c input = state v (v "res") (v "acc") 0 ∧
    writerCells gDefs F c addressed =
      state v (v "res") (v "acc") (window v (v "res")) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have va := evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w4")
  have vp := evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w4"))
  have vz := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "addrBase") va
  have vw := HoareLoop1Contract.range_word F c _ _ _ _ _ _
    (window_value F c v hv) (vv "addrBase") va
  have pp := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "ppBase") vp
  have ac := data_cells F c v hv "accBase" _ _ (v "f" + 1) (v "acc")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "f") (evalF_lit_any _ _ _ _)) (vv "acc")
  have re := data_cells F c v hv "resBase" _ _ (v "W4" * v "w4") (v "res")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (vv "w4")) (vv "res")
  have rr := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "cb")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (HoareLoop4Admission.size_value F c v hv))
  constructor <;>
    simp only [input, addressed, inputWith, writerCells_tensor, work_cells F c v hv,
      addressBand, productBand, recordBand, vz, vw, pp, ac, re, rr,
      Nat.add_sub_cancel_left, state, wordCells, zeroBandCells,
      Bool.false_eq_true, if_false, if_true, Nat.add_zero, Nat.one_mul, Nat.zero_testBit]

theorem state_fit (v : String → Nat) (h : StepGuard v) (r acc a : Nat) :
    ∀ p ∈ state v r acc a, p.1 < v "dim" := by
  rcases h with ⟨_, _, _, _, _, _, _, _, har, _, hap, hpd, hr, _, _, _, hd, hpad⟩
  have hpp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans hpd
  intro p hp
  simp only [state, wordCells, zeroBandCells, List.mem_append, List.mem_map, List.mem_range,
    Nat.one_mul] at hp
  rcases hp with (((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;> omega

/-- Keep the product workspace and accumulator by the existing frame rule. -/
theorem frame_state (v : String → Nat) (h : StepGuard v) (r acc a b : Nat)
    (ht : CellStep (v "dim") (command (values v)) (registers v r a) (registers v r b)) :
    CellStep (v "dim") (command (values v)) (state v r acc a) (state v r acc b) := by
  apply extend_cells ht (state_fit v h r acc a) (registers_fit v h r b)
  · intro p hp
    simp only [state, registers, List.mem_append] at hp ⊢
    tauto
  · rcases h with ⟨_, _, _, _, _, hj, _, _, har, _, hap, _, _, _, hpt, htc, _, hpad⟩
    have hpp : v "ppBase" ≤ v "top" := (Nat.le_add_right _ _).trans hpt
    have hjw := Nat.mul_le_mul_right (v "w4") hj
    simp only [Nat.succ_mul] at hjw
    intro p hp
    simp only [state, List.mem_append] at hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · exact Or.inl (List.mem_append_right _ hp)
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [state, List.mem_append]; tauto
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hk := List.mem_range.mp hk
        apply HoareCascadeContract.command_avoids <;> intro i hi <;>
          simp only [values, Nat.one_mul] at hi ⊢ <;> omega
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [state, List.mem_append]; tauto
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hk := List.mem_range.mp hk
        apply HoareCascadeContract.command_avoids <;> intro i hi <;>
          simp only [values, Nat.one_mul] at hi ⊢ <;> omega
    · exact Or.inl (List.mem_append_left _ hp)
    all_goals
      refine Or.inr ⟨?_, ?_⟩
      · simp only [state, List.mem_append]; tauto
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hk := List.mem_range.mp hk
        apply HoareCascadeContract.command_avoids <;> intro i hi <;>
          simp only [values, Nat.one_mul] at hi ⊢ <;> omega

/-- The basis writer template supplies the prefix input, with the accumulator and
product workspace retained. The coherent source row is proved separately. -/
theorem writer_handoffs (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (callEnv v) copyStatement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (callEnv v) uncopyStatement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      Triple (satisfiesWriter gDefs (F + 1) c (v "dim") input) C
        (satisfiesWriter gDefs (F + 1) c (v "dim") addressed) ∧
      Triple (satisfiesWriter gDefs (F + 1) c (v "dim") addressed) C
        (satisfiesWriter gDefs (F + 1) c (v "dim") input) := by
  obtain ⟨C, hc, hu, rows⟩ := register_handoffs F G c v hv hr aenv
  have he := Option.some.inj (hc.symm.trans (lower G v aenv).1)
  subst C
  have h := ((step_guard_iff F c v hv).mp hr).2
  have hcopy := frame_state v h (v "res") (v "acc") _ _ (rows (v "res")).1
  have huncopy := frame_state v h (v "res") (v "acc") _ _ (rows (v "res")).2
  have hin (ρ : DensityMat (v "dim")) :
      satisfiesWriter gDefs (F + 1) c (v "dim") input ρ ↔
        satCells (v "dim") (state v (v "res") (v "acc") 0) ρ := by
    rw [satisfiesWriter_iff_satCells _ _ _ _ input rfl, (source_cells (F + 1) c v hv).1]
  have hout (ρ : DensityMat (v "dim")) :
      satisfiesWriter gDefs (F + 1) c (v "dim") addressed ρ ↔
        satCells (v "dim") (state v (v "res") (v "acc") (window v (v "res"))) ρ := by
    rw [satisfiesWriter_iff_satCells _ _ _ _ addressed rfl, (source_cells (F + 1) c v hv).2]
  exact ⟨_, hc, hu, fun ρ hρ ↦ (hout _).mpr (hcopy ρ ((hin ρ).mp hρ)),
    fun ρ hρ ↦ (hin _).mpr (huncopy ρ ((hout ρ).mp hρ))⟩

/-- The source residue binder forces every owned high-padding cell to zero. -/
theorem padding_zero (v : String → Nat) (r k : Nat)
    (hr : r < 2 ^ (v "ell" + 1)) (hk : v "ell" + 1 ≤ k) : r.testBit k = false :=
  Nat.testBit_eq_false_of_lt (hr.trans_le (Nat.pow_le_pow_right (by decide) hk))

/-- At the existing nine-window layout, the last copy reads physical padding
wire 215. A set bit there changes the address despite a zero logical residue. -/
theorem former_padding_regression :
    (∀ k < 17, (fun q : Nat ↦ q == 215) (164 + 3 * k) = false) ∧
    FormalRV.QParamSpec.BasisCascade.cascActS 212 3 271 1 2
      (fun q ↦ q == 215) 272 = true ∧
    (215, false) ∈ state HoareLoop4Admission.witnessValues 0 0 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro k hk
  simp [show 164 + 3 * k ≠ 215 by omega]

/-- Bounding only the logical residue allowed a later copy control to alias
another copy's address target. The new full-window bound excludes this layout. -/
theorem former_geometry_regression :
    163 + 3 * (16 + 2) ≤ (271 : Nat) ∧ 271 + 2 ≤ (279 : Nat) ∧
    18 < (20 : Nat) ∧ 163 + 3 * (18 * 2) + 1 = (271 : Nat) + 1 ∧
    ¬163 + 3 * (20 * 2) ≤ (271 : Nat) := by decide

/-- The arithmetic guard and the basis writer template have a nonzero witness.
The coherent family needs an amplitude instantiation in its separate row proof. -/
theorem template_input_has_witness :
    SProp'.holds gDefs 1 HoareLoop4Admission.witnessCtx HoareLoop4Admission.stepArith ∧
      ∃ ρ : DensityMat 4096, ρ ≠ 0 ∧
        satisfiesWriter gDefs 1 HoareLoop4Admission.witnessCtx 4096 input ρ := by
  let v := HoareLoop4Admission.witnessValues
  let c := HoareLoop4Admission.witnessCtx
  have hv := HoareLoop4Admission.witness_values
  have h : StepGuard v := by unfold StepGuard; decide
  refine ⟨(step_arith_iff 0 c v hv).mpr h, pureOf 4096 (fun _ ↦ false), ?_, ?_⟩
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf_self_ne_zero _ _
  · rw [satisfiesWriter_iff_satCells _ _ _ _ input rfl, (source_cells 1 c v hv).1]
    apply satCells_pure_of_meets _ _ (state_fit v h _ _ _) (fun _ ↦ false)
    intro p hp
    change p ∈ state v 0 0 0 at hp
    simp only [state, wordCells, zeroBandCells, Nat.zero_testBit, List.mem_append,
      List.mem_map, List.mem_range] at hp
    rcases hp with (((((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) |
      ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩ <;> rfl

/-- The basis template rejects the padding corruption that changed the lookup address. -/
theorem template_input_rejects_padding :
    ¬satisfiesWriter gDefs 1 HoareLoop4Admission.witnessCtx 4096 input
      (pureOf 4096 (fun q ↦ q == 215)) := by
  let v := HoareLoop4Admission.witnessValues
  let c := HoareLoop4Admission.witnessCtx
  have hv := HoareLoop4Admission.witness_values
  have hg := (step_arith_iff 0 c v hv).mp template_input_has_witness.1
  intro h
  rw [satisfiesWriter_iff_satCells _ _ _ _ input rfl, (source_cells 1 c v hv).1] at h
  have hh := meets_of_satCells_pure _ _ (state_fit v hg _ _ _) _ h
    (215, false) former_padding_regression.2.2
  exact Bool.noConfusion hh

/-- The basis template rejects representative workspace corruptions. -/
theorem template_input_rejects_workspace (q : Nat)
    (hq : q = 85 ∨ q = 87 ∨ q = 162 ∨ q = 1000) :
    ¬satisfiesWriter gDefs 1 HoareLoop4Admission.witnessCtx 4096 input
      (pureOf 4096 (fun k ↦ k == q)) := by
  let v := HoareLoop4Admission.witnessValues
  let c := HoareLoop4Admission.witnessCtx
  have hv := HoareLoop4Admission.witness_values
  have hg := (step_arith_iff 0 c v hv).mp template_input_has_witness.1
  have hm : (q, false) ∈ state v 0 0 0 := by
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  intro h
  rw [satisfiesWriter_iff_satCells _ _ _ _ input rfl, (source_cells 1 c v hv).1] at h
  have hh := meets_of_satCells_pure _ _ (state_fit v hg _ _ _) _ h (q, false) hm
  simp at hh

#verify_clean source_calls
#verify_clean argument_values
#verify_clean geometry
#verify_clean lower
#verify_clean copy_rows
#verify_clean toggle_registers
#verify_clean register_handoffs
#verify_clean work_cells
#verify_clean source_cells
#verify_clean frame_state
#verify_clean writer_handoffs
#verify_clean padding_zero
#verify_clean former_padding_regression
#verify_clean former_geometry_regression
#verify_clean template_input_has_witness
#verify_clean template_input_rejects_padding
#verify_clean template_input_rejects_workspace

end FormalRV.Audit.Gidney2025.HoareLoop4Window
