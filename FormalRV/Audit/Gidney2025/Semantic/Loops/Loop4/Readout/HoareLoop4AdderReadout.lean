import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4Window
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPlacement

/-!
# Arithmetic and readout lowering, contexts and geometry of the fourth step

This module gives the fourth step's actual arithmetic/readout lowering, source contexts and input geometry.
`statement`, `subArgs` and `readArgs` are the parsed calls, `Layout` and `layout` their geometry and `lower`
the lowering; `addback_layout`, `addback_input` and `fixup_lower` place and lower the inlined add-back, and
`source_lookup_bounds` shows that a member of the bounded family and the source lookup both fit the
accumulator. It contains no proof that uses callee-body locality, and none of the claims that depended on such
proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4AdderReadout

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize step_size_subtraction)
open HoareLoop4Window (body callEnv)

def statement : Circ := match body with
  | .seq _ (.seq _ (.seq sub (.seq read _))) => .seq sub read
  | _ => .skip

def subArgs : List GExpr := [.var "f",
  .sub (.sub (.add (.var "cb") (.pow (.lit 2) (.var "w4"))) (.var "w4")) (.lit 1)]

def readArgs : List GExpr := [.add (.var "f") (.lit 1), .var "accBase", .lit 3,
  .add (subArgs[1]'(by decide)) (.var "f")]

theorem source_shape : statement =
    .seq (.embed (.var "accBase") (.call "gidneyModAddSub" subArgs .idM))
      (.call "mxDescending" readArgs .idM) := rfl

def recordBase (v : String → Nat) : Nat := v "cb" + 2 ^ v "w4" - v "w4" - 1

theorem argument_values (v : String → Nat) (aenv : ArrEnv) :
    subArgs.map (fun e ↦ e.eval (callEnv v) aenv) = [v "f", recordBase v] ∧
    readArgs.map (fun e ↦ e.eval (callEnv v) aenv) =
      [v "f" + 1, v "accBase", 3, recordBase v + v "f"] := ⟨rfl, rfl⟩

structure Layout (v : String → Nat) : Prop where
  width : 1 ≤ v "f"
  separation : v "accBase" + 3 * (v "f" + 2) ≤ recordBase v
  records_fit : recordBase v + v "f" + (v "f" + 1) ≤ v "dim"

theorem records_within_step (v : String → Nat) :
    recordBase v + v "f" + (v "f" + 1) ≤ v "cb" + stepSize v := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hh := Nat.lt_two_pow_self (n := v "w4" / 2)
  have hl := Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2)
  have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
  have ht := step_size_subtraction v
  unfold recordBase stepSize
  omega

theorem layout (v : String → Nat) (h : StepGuard v) : Layout v := by
  rcases h with ⟨_, hf, _, _, _, _, _, _, har, hra, hap, _, hr, _, hpt, htc, hd, _⟩
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hh := records_within_step v
  refine ⟨hf, ?_, by omega⟩
  unfold recordBase
  omega

def context (c : Ctx) (v : String → Nat) (a b : Nat) : Ctx :=
  { c with vars := [("bits", (v "f" : ℂ)), ("cb", (recordBase v : ℂ)),
    ("dim", (v "dim" : ℂ)), ("a", (a : ℂ)), ("b", (b : ℂ))] ++ c.vars }

def inputCells (v : String → Nat) (a b : Nat) : List (Nat × Bool) :=
  HoareAddNoCarry.inputCellsAt (v "accBase") (v "f" + 1) (recordBase v) a b ++
    zeroBandCells (recordBase v + v "f") (v "f" + 1)

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  .useq (ConstAdders.addNoCarryComAt (v "dim") (v "accBase") (v "f" + 1) (recordBase v))
    (HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3
      (recordBase v + v "f") (v "f" + 1))

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 23) (callEnv v) statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (command v) := by
  rw [source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · rw [elab_embed]
    have hoff : (GExpr.var "accBase").eval (callEnv v) aenv = v "accBase" := rfl
    rw [hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    exact HoareModAddSubPlacement.call_lower _ _ _ _ G _ _ _ (argument_values v aenv).1
  · exact HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (G + 16) _ _ _
      (argument_values v aenv).2


def nextBase (v : String → Nat) : Nat := recordBase v + v "f" + (v "f" + 1)

def flag (v : String → Nat) : Nat := v "accBase" + 3 * (v "f" + 1) + 2

def future (v : String → Nat) : List (Nat × Bool) :=
  (flag v, false) :: zeroBandCells (nextBase v)
    (v "cb" + stepSize v - nextBase v)

/-- The preserved record suffix starts at the actual inlined add-back's base. -/
theorem next_base_value (v : String → Nat) :
    nextBase v = v "cb" + 2 ^ v "w4" - v "w4" + 2 * v "f" := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  unfold nextBase recordBase
  omega

theorem addback_records_within_step (v : String → Nat) :
    nextBase v + v "f" + 1 ≤ v "cb" + stepSize v := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hh := Nat.lt_two_pow_self (n := v "w4" / 2)
  have hl := Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2)
  have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
  have ht := step_size_subtraction v
  unfold nextBase recordBase stepSize
  omega

theorem addback_layout (v : String → Nat) (h : StepGuard v) :
    HoareModAddBackPlacement.Layout (v "dim") (v "accBase") (v "f")
      (nextBase v) (v "f") := by
  have hl := layout v h
  have hs := hl.separation
  have hb := addback_records_within_step v
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, hd, _⟩
  exact ⟨hl.width, by unfold nextBase; omega, Nat.le_refl _, by omega⟩

theorem future_fit (v : String → Nat) (h : StepGuard v) :
    ∀ p ∈ future v, p.1 < v "dim" := by
  have hl := layout v h
  have hs := hl.separation
  have hf := hl.records_fit
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, hd, _⟩
  have hend := hr.trans hd
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold flag; dsimp; omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    dsimp; omega

theorem future_position (v : String → Nat) (h : StepGuard v)
    (p : Nat × Bool) (hp : p ∈ future v) :
    v "accBase" + 3 * (v "f" + 1) ≤ p.1 ∧
      (p.1 < recordBase v ∨ nextBase v ≤ p.1) := by
  have hs := (layout v h).separation
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold flag; dsimp; omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    dsimp; unfold nextBase; omega


theorem input_fit (v : String → Nat) (h : StepGuard v) (a b : Nat) :
    ∀ p ∈ inputCells v a b, p.1 < v "dim" := by
  have hl := layout v h
  have hs := hl.separation
  have hf := hl.records_fit
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · have := HoareAddNoCarry.dataCellsAt_bound _ _ _ _ p hp; omega
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; omega


/-- The preserved flag and fresh suffix establish the add-back contract's full input. -/
theorem addback_input (v : String → Nat) (h : StepGuard v) (b : Nat) :
    ∀ ρ, satCells (v "dim")
      (HoareAddNoCarry.dataCellsAt (v "accBase") (v "f" + 1) 0 b ++ future v) ρ →
      satCells (v "dim")
        (HoareModAddBackPlacement.input (v "accBase") (v "f") (nextBase v) (v "f") b) ρ := by
  have hb := addback_records_within_step v
  have hf := future_fit v h
  have hl := addback_layout v h
  apply satCells_of_sub
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact HoareModAddBackPlacement.data_fit _ _ _ _ _ _ hl p hp
    · exact hf p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · apply List.mem_append_right
      simp [future, flag, ModAddBackRow.flagW, Nat.add_assoc]
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right
      apply List.mem_cons_of_mem
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
      · have he : p = (nextBase v + v "f", false) := by simpa using! hp
        subst p
        exact List.mem_map.mpr ⟨v "f", List.mem_range.mpr (by omega), rfl⟩


#verify_clean source_shape
#verify_clean argument_values
#verify_clean records_within_step
#verify_clean layout
#verify_clean lower
#verify_clean next_base_value
#verify_clean addback_layout
#verify_clean addback_input

def addbackBaseExpr : GExpr :=
  .add (.sub (.add (.var "cb") (.pow (.lit 2) (.var "w4"))) (.var "w4"))
    (.mul (.lit 2) (.var "f"))

def addbackFlagExpr : GExpr :=
  .add (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 1)))) (.lit 2)

def addbackArgs : List GExpr := [.add (.var "f") (.lit 1),
  .add (.mul (.lit 3) (.add (.var "f") (.lit 1))) (.lit 2), .var "trunc", addbackBaseExpr]

def fixupStatement : Circ := match body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq copy
      (.seq add (.seq h (.seq measStmt (.seq reset _)))))))) =>
      .seq copy (.seq add (.seq h (.seq measStmt reset)))
  | _ => .skip

theorem fixup_source_shape : fixupStatement =
    .seq (.CX (.add (.add (.var "accBase") (.mul (.lit 3) (.var "f"))) (.lit 1))
      addbackFlagExpr)
    (.seq (.embed (.var "accBase") (.call "conditionalAddPNC" addbackArgs .idM))
      (.seq (.H addbackFlagExpr)
        (.seq (.measure addbackFlagExpr (.add addbackBaseExpr (.var "f")))
          (.cif (.add addbackBaseExpr (.var "f")) (.X addbackFlagExpr))))) := rfl

theorem addback_argument_values (v : String → Nat) (aenv : ArrEnv) :
    addbackArgs.map (fun e ↦ e.eval (callEnv v) aenv) =
      [v "f" + 1, ModAddBackRow.flagW (v "f"), v "trunc", nextBase v] := by
  rw [next_base_value]
  rfl

theorem conditional_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 23) (callEnv v)
      (.call "conditionalAddPNC" addbackArgs .idM)).toBaseCom
        aenv (v "dim") (callEnv v) (v "accBase") =
      some (HoareConditionalAddPlacement.command (v "dim") (v "accBase") (v "f" + 1)
        (nextBase v) (v "trunc") (ModAddBackRow.flagW (v "f"))) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "conditionalAddPNC" = some d := ⟨_, rfl⟩
  rw [ResourceProof.elab_call_lit_args hd addbackArgs rfl]
  have hlit := congrArg (List.map GExpr.lit) (addback_argument_values v aenv)
  simp only [List.map_map, Function.comp_def, List.map_cons, List.map_nil] at hlit
  rw [hlit]
  exact ConstAdders.g_conditionalAddPNC_lowerAt _ _ _ _ _ _ G _ _ _

theorem fixup_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 27) (callEnv v) fixupStatement).toBaseCom
      aenv (v "dim") (callEnv v) 0 =
      some (HoareModAddBackPlacement.command (v "dim") (v "accBase") (v "f")
        (v "trunc") (nextBase v) (v "f")) := by
  rw [fixup_source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · rw [elab_CX]
    change some (Com.embedU (BaseUCom.CNOT
      (0 + (v "accBase" + 3 * v "f" + 1)) (0 + flag v))) = _
    simp only [Nat.zero_add, flag, ModAddBackRow.flagW, Nat.add_assoc]
  · rw [elab_seq]
    apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
    · rw [elab_embed]
      have hoff : (GExpr.var "accBase").eval (callEnv v) aenv = v "accBase" := rfl
      rw [hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
      exact conditional_lower (G + 1) v aenv
    · simp only [elab_seq, elab_H, elab_measure, elab_cif, elab_X]
      change (Circ.seq (.H (.lit (flag v)))
        (.seq (.measure (.lit (flag v))
          (.lit (v "cb" + 2 ^ v "w4" - v "w4" + 2 * v "f" + v "f")))
        (.cif (.lit (v "cb" + 2 ^ v "w4" - v "w4" + 2 * v "f" + v "f"))
          (.X (.lit (flag v)))))).toBaseCom aenv (v "dim") (callEnv v) 0 = _
      rw [← next_base_value]
      simp only [Circ.toBaseCom, nexpr_eval, Nat.zero_add,
        ModAddBackRow.releaseCell, flag, ModAddBackRow.flagW, Nat.add_assoc]


#verify_clean fixup_source_shape
#verify_clean addback_argument_values
#verify_clean conditional_lower
#verify_clean fixup_lower


/-- A member of the bounded family and the source lookup both fit the accumulator. -/
theorem source_lookup_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires) (hacc : v "acc" < v "trunc") :
    v "acc" < v "trunc" ∧
      toN (SExpr.evalF gDefs (F + 1) c HoareLoop4Admission.lookupBody) < v "trunc" ∧
      v "trunc" ≤ 2 ^ v "f" := by
  have h := ((step_guard_iff F c v hv).mp hr).2
  obtain ⟨n, hn, he⟩ := HoareLoop4Admission.lookup_body_bounded (F + 1) c (v "modN") (v "shT")
    (hv "modN") (hv "shT")
  rw [he, toN_natCast]
  rcases h with ⟨_, _, hpos, hp, _, _, _, ha, _⟩
  generalize v "modN" / 2 ^ v "shT" = M at hn ha
  exact ⟨hacc, by omega, hp⟩


#verify_clean source_lookup_bounds

end FormalRV.Audit.Gidney2025.HoareLoop4AdderReadout
