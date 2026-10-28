import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepContract

/-! # The fourth-loop step's command split and parsed cells

This module splits the lowered fourth-loop step `command` into the prefix the fourth-loop modules
speak about (`prefixCmd`: the copy, the first lookup and the arithmetic frame) and the eight
statements after it (`suffix`); `regroup` shows the two readings have the same channel. It states
the parsed `ensures` writer `output` and the cells of the parsed `assumes` and `ensures`
(`input_cells`, `output_cells`, `state_mem`, `addr_zero_mem`), and the context at the three
binders' values (`withIAR`, `iar_values`, `fuel_iar`). -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard stepSize stepArith stepLaw step_requires_split step_law_shape
  step_guard_iff step_arith_iff lookupBody source_lookup_body stepAccumulatorExpr
  step_accumulator_value)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase next_base_value)
open HoareLoop4LookupPrefix (tailBase tail_base_value kept extra)
open HoareUnloop3StepCells (cellStep_of_coherent_blockAt_phase xorNN_cancel triple_conj
  exists_word mem_zeroBand_add fit_of_zeroBand zeroBand_one fit_of_word)
open HoareUnloop3TopCells (pow3 xorNN_zero_left)
open HoareTailRow (triple_lists fit_app satCells_append_iff mem_map_range)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder

/-! ## §8 THE ROW -/

/-- the eight statements after the prefix -/
noncomputable def suffix (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (condCmd v aenv) (.useq (ppLCmd v) (.useq (ppHCmd v) (.useq (phaseACmd v tb)
    (.useq (phaseBCmd v tb) (.useq (relLCmd v) (.useq (relHCmd v) (copyCmd v)))))))

/-- the prefix the fourth-loop modules speak about -/
noncomputable def prefixCmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (copyCmd v) (.useq (lookup1Cmd v aenv) (HoareLoop4ArithmeticFrame.command v))

theorem regroup (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (ρ : DensityMat (v "dim")) :
    c_eval (command v aenv tb) ρ = c_eval (.useq (prefixCmd v aenv) (suffix v aenv tb)) ρ := by
  simp only [command, prefixCmd, suffix, HoareLoop4ArithmeticFrame.command,
    HoareLoop4AdderReadout.command, ← addback_eq, subCmd, mx1Cmd, c_eval_useq]


/-! the parsed writers -/

/-- the parsed `ensures` -/
def output : Writer :=
  (((((Writer.ketE (.mod (.add (.var "acc") lookupBody) (.var "trunc"))
    (HoareLoop4Window.dataBand "accBase" (.add (.var "f") (.lit 1)))).tensor
    (.ketE (.var "res")
      (HoareLoop4Window.dataBand "resBase" (.mul (.var "W4") (.var "w4"))))).tensor
    (.ketConst false (HoareLoop4Window.workBand false))).tensor
    (.ketConst false HoareLoop4Window.addressBand)).tensor
    (.ketConst false HoareLoop4Window.productBand)).tensor
    (.ketConst false (HoareLoop4Window.workBand true))

theorem binders_shape : gL4StepReq.binders = [("i", some (.var "P")), ("α", none)] := rfl

theorem output_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hp : 0 < v "trunc") :
    writerCells gDefs F c output =
      rail1 v (toN (SExpr.evalF gDefs F c stepAccumulatorExpr)) ++ resW v (v "res") ++
        rail0 v 0 ++ zeroBandCells (v "addrBase") (v "w4") ++ ppZ v ++
        wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have hacc : SExpr.evalF gDefs F c (.mod (.add (.var "acc") lookupBody) (.var "trunc")) =
      ((toN (SExpr.evalF gDefs F c stepAccumulatorExpr) : Nat) : ℂ) := by
    rw [step_accumulator_value F c v hv hp, toN_natCast]
    exact step_accumulator_value F c v hv hp
  have ac := HoareLoop4Window.data_cells F c v hv "accBase" _ _ (v "f" + 1) _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "f") (lit 1)) hacc
  have re := HoareLoop4Window.data_cells F c v hv "resBase" _ _ (v "W4" * v "w4") (v "res")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (vv "w4")) (vv "res")
  have va := evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w4")
  have vp := evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w4"))
  have vz := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "addrBase") va
  have pp := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "ppBase") vp
  simp only [output, writerCells_tensor, HoareLoop4Window.work_cells F c v hv,
    HoareLoop4Window.addressBand, HoareLoop4Window.productBand, vz, pp, ac, re,
    Nat.add_sub_cancel_left, rail1, resW, rail0, ppZ, Bool.false_eq_true, if_false, if_true,
    Nat.add_zero]

theorem input_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs F c HoareLoop4Window.input =
      HoareLoop4Window.state v (v "res") (v "acc") 0 :=
  (HoareLoop4Window.source_cells F c v hv).1

theorem state_mem (v : String → Nat) (r acc a : Nat) (p : Nat × Bool) :
    p ∈ HoareLoop4Window.state v r acc a ↔ p ∈ addrC v a ∨ p ∈ ppZ v ∨ p ∈ rail1 v acc ∨
      p ∈ resW v r ∨ p ∈ rail0 v 0 ∨ p ∈ carryZ v ∨ p ∈ flagC v ∨ p ∈ band v := by
  simp only [HoareLoop4Window.state, List.mem_append, carry_split, pp_word_mem]
  change (((((p ∈ addrC v a ∨ p ∈ ppZ v) ∨ p ∈ rail1 v acc) ∨ p ∈ resW v r) ∨ p ∈ rail0 v 0) ∨
    p ∈ carryZ v ∨ p ∈ flagC v) ∨ p ∈ band v ↔ _
  tauto

theorem addr_zero_mem (v : String → Nat) (p : Nat × Bool) :
    p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (v "w4") := by
  simp only [addrC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]


/-- the three binders' values -/
def withIAR (v : String → Nat) (i a r : Nat) : String → Nat
  | "i" => i
  | "acc" => a
  | "res" => r
  | s => v s

theorem iar_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (i a r : Nat) :
    ∀ s, (((c.withVar "i" (i : ℂ)).withVar "acc" (a : ℂ)).withVar "res" (r : ℂ)).lookupVar s =
      (withIAR v i a r s : ℂ) := by
  intro s
  by_cases hr : s = "res"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withIAR]
  by_cases ha : s = "acc"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withIAR]
  by_cases hi : s = "i"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withIAR]
  · simpa [Ctx.withVar, Ctx.lookupVar, withIAR, hr, ha, hi, Ne.symm hr, Ne.symm ha,
      Ne.symm hi] using hv s

theorem fuel_iar (F : Nat) (v : String → Nat) (i a r : Nat) : fuel F (withIAR v i a r) = fuel F v :=
  rfl


#verify_clean geo
#verify_clean band_split
#verify_clean law_numeric
#verify_clean prefix_value

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
