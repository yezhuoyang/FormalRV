import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopStep

/-!
# Fourth-loop assertion shapes, state labels and record geometry

This module gives the fourth loop's assertion shapes, state labels and record geometry. `core` is the loop's
cells other than its record band, `laterBands` the record bands of the trips not yet run, and `state` the loop
invariant after `j` trips; `input`, `output` and `family` are the parsed `assumes` and `ensures`, with
`input_cells` and `output_cells`. It contains no proof that uses callee-body locality, and none of the claims
that depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets gL4Req gL4StepReq)
open HoareLoop4Admission (LoopGuard StepGuard stepSize stepValues stepCtx step_values loopLaw
  loop_requires_split loop_law_shape loop_guard_iff stepLaw step_law_shape step_requires_of_loop
  step_guard_of_loop prefixAccumulator prefix_accumulator_zero prefix_accumulator_lt
  step_accumulator_at_prefix loopAccumulatorExpr loop_accumulator_value stepAccumulatorExpr)
open HoareLoop4StepLowering (half rest fixSlot flag cmpBase mx2Base relBase copyCmd lookup1Cmd
  lookup2Cmd subCmd mx1Cmd cxFCmd condAddCmd hCmd measCmd fixCmd cmpCmd mx2Cmd condCmd ppLCmd
  ppHCmd phaseCom phaseACmd phaseBCmd relLCmd relHCmd)
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4StepCells (Layout layout geo lk relW relWH addrC ppZ rail0 rail1 carryZ flagC resW
  band pos_record pos_next pos_fix pos_tail pos_cmp pos_mx2 pos_rel pos_relH encoded state_mem
  carry_split addr_zero_mem fuel)
open HoareLoop4LoopLowering
open HoareUnloop3StepCells (mem_zeroBand_add)

open HoareTailRow (triple_lists fit_app triple_of_blockAt)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)


theorem guard_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires) : LoopGuard v :=
  HoareLoop4LoopAdmission.guard_of_requires F c v hv hr

/-! ## §3 One trip: the step's parsed row, consumed -/

/-- the loop's cells other than its record band, at accumulator `x` -/
def core (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  addrC v 0 ++ ppZ v ++ rail1 v x ++ resW v (v "res") ++ rail0 v 0 ++ carryZ v ++ flagC v

theorem core_fit (v : String → Nat) (hl : LoopGuard v) (x : Nat) :
    ∀ p ∈ core v x, p.1 < v "dim" := by
  obtain ⟨hw, hf, he, htl, -, h730, har, hra, hap, hpd, hrec, hpt, htc, hrd, hpad⟩ :=
    id hl
  have hpw : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  intro p hp
  simp only [core, addrC, ppZ, rail1, resW, rail0, carryZ, flagC, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
    mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with (((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl <;> dsimp only <;>
    (try unfold flag ModAddBackRow.flagW) <;> omega

/-- the record bands of the trips not yet run -/
def laterBands (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (v "cb" + j * stepSize v) ((v "W4" - j) * stepSize v)

/-- the loop invariant after `j` trips -/
noncomputable def state (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat) :
    List (Nat × Bool) :=
  core v (prefixAccumulator (fuel F v) c v j) ++ laterBands v j

theorem later_split (v : String → Nat) (j : Nat) (hj : j < v "W4") (p : Nat × Bool) :
    p ∈ laterBands v j ↔ p ∈ zeroBandCells (v "cb" + j * stepSize v) (stepSize v) ∨
      p ∈ laterBands v (j + 1) := by
  unfold laterBands
  have h1 : (v "W4" - j) * stepSize v = stepSize v + (v "W4" - (j + 1)) * stepSize v := by
    rw [show v "W4" - j = (v "W4" - (j + 1)) + 1 by omega, Nat.succ_mul]; omega
  have h2 : v "cb" + j * stepSize v + stepSize v = v "cb" + (j + 1) * stepSize v := by
    rw [Nat.succ_mul]; omega
  rw [h1, mem_zeroBand_add, h2]

theorem later_lt (v : String → Nat) (j : Nat) (hj : j ≤ v "W4") (p : Nat × Bool)
    (hp : p ∈ laterBands v j) :
    v "cb" + j * stepSize v ≤ p.1 ∧ p.1 < v "cb" + v "W4" * stepSize v := by
  obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  have : j * stepSize v + (v "W4" - j) * stepSize v = v "W4" * stepSize v := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  dsimp only
  omega

theorem later_fit (v : String → Nat) (hl : LoopGuard v) (j : Nat) (hj : j ≤ v "W4") :
    ∀ p ∈ laterBands v j, p.1 < v "dim" := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrec, -, -, hrd, -⟩ := id hl
  intro p hp
  have := (later_lt v j hj p hp).2
  omega

theorem state_fit (F : Nat) (c : Ctx) (v : String → Nat) (hl : LoopGuard v) (j : Nat)
    (hj : j ≤ v "W4") : ∀ p ∈ state F c v j, p.1 < v "dim" :=
  fit_app (core_fit v hl _) (later_fit v hl j hj)

section trip
variable (v : String → Nat) (j a : Nat)

theorem sv_w4 : stepValues v j a "w4" = v "w4" := rfl
theorem sv_f : stepValues v j a "f" = v "f" := rfl
theorem sv_accBase : stepValues v j a "accBase" = v "accBase" := rfl
theorem sv_addrBase : stepValues v j a "addrBase" = v "addrBase" := rfl
theorem sv_res : stepValues v j a "res" = v "res" := rfl
theorem sv_acc : stepValues v j a "acc" = a := rfl
theorem sv_cb : stepValues v j a "cb" = v "cb" + j * stepSize v := rfl
theorem size_sv : stepSize (stepValues v j a) = stepSize v := rfl
theorem fuel_sv (F : Nat) : fuel F (stepValues v j a) = fuel F v := rfl
theorem addrC_sv (x : Nat) : addrC (stepValues v j a) x = addrC v x := rfl
theorem ppZ_sv : ppZ (stepValues v j a) = ppZ v := rfl
theorem rail0_sv (x : Nat) : rail0 (stepValues v j a) x = rail0 v x := rfl
theorem rail1_sv (x : Nat) : rail1 (stepValues v j a) x = rail1 v x := rfl
theorem carryZ_sv : carryZ (stepValues v j a) = carryZ v := rfl
theorem flagC_sv : flagC (stepValues v j a) = flagC v := rfl
theorem resW_sv (x : Nat) : resW (stepValues v j a) x = resW v x := rfl
theorem band_sv : band (stepValues v j a) =
    zeroBandCells (v "cb" + j * stepSize v) (stepSize v) := rfl

end trip


/-! ## §5 The parsed row -/

def recordBand : Band := .range .q (.var "cb")
  (.add (.var "cb") (.mul (.var "W4") HoareLoop4Admission.sizeExpr))
def resData : Writer :=
  .ketE (.var "res") (HoareLoop4Window.dataBand "resBase" (.mul (.var "W4") (.var "w4")))
/-- the parsed `assumes` -/
def input : Writer :=
  ((((((Writer.ketConst false HoareLoop4Window.addressBand).tensor
    (.ketConst false HoareLoop4Window.productBand)).tensor
    (.ketE (.var "acc0") (HoareLoop4Window.dataBand "accBase" (.add (.var "f") (.lit 1))))).tensor
    resData).tensor (.ketConst false (HoareLoop4Window.workBand false))).tensor
    (.ketConst false (HoareLoop4Window.workBand true))).tensor (.ketConst false recordBand)
/-- the parsed `ensures` -/
def output : Writer :=
  (((((Writer.ketE loopAccumulatorExpr
    (HoareLoop4Window.dataBand "accBase" (.add (.var "f") (.lit 1)))).tensor resData).tensor
    (.ketConst false HoareLoop4Window.addressBand)).tensor
    (.ketConst false HoareLoop4Window.productBand)).tensor
    (.ketConst false (HoareLoop4Window.workBand false))).tensor
    (.ketConst false (HoareLoop4Window.workBand true))

def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "cb"))
    (.sum "res" (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
      (.sum "acc0" (.var "trunc")
        (.smul (.amp "α" (.add (.var "z") (.mul (.pow (.lit 2) (.var "cb"))
          (.add (.var "res") (.mul (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
            (.var "acc0")))))) (.w (HoareLoop4Window.withSpectator w)))))

theorem binders_shape : gL4Req.binders = [("i", some (.var "P")), ("α", none)] := rfl

theorem input_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs F c input =
      zeroBandCells (v "addrBase") (v "w4") ++ ppZ v ++ rail1 v (v "acc0") ++ resW v (v "res") ++
        rail0 v 0 ++ wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 ++
        zeroBandCells (v "cb") (v "W4" * stepSize v) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have va := evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w4")
  have vp := evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w4"))
  have vz := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "addrBase") va
  have pp := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "ppBase") vp
  have ac := HoareLoop4Window.data_cells F c v hv "accBase" _ _ (v "f" + 1) (v "acc0")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "f") (lit 1)) (vv "acc0")
  have re := HoareLoop4Window.data_cells F c v hv "resBase" _ _ (v "W4" * v "w4") (v "res")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (vv "w4")) (vv "res")
  have rr := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "cb")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb")
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (HoareLoop4Admission.size_value F c v hv)))
  simp only [input, resData, writerCells_tensor, HoareLoop4Window.work_cells F c v hv,
    HoareLoop4Window.addressBand, HoareLoop4Window.productBand, recordBand, vz, pp, ac, re, rr,
    Nat.add_sub_cancel_left, rail1, resW, rail0, ppZ, Bool.false_eq_true, if_false, if_true,
    Nat.add_zero]

theorem output_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hp : 0 < v "trunc") :
    writerCells gDefs F c output =
      rail1 v (prefixAccumulator F c v (v "W4")) ++ resW v (v "res") ++
        zeroBandCells (v "addrBase") (v "w4") ++ ppZ v ++ rail0 v 0 ++
        wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have va := evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w4")
  have vp := evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w4"))
  have vz := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "addrBase") va
  have pp := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "ppBase") vp
  have ac := HoareLoop4Window.data_cells F c v hv "accBase" _ _ (v "f" + 1) _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "f") (lit 1)) (loop_accumulator_value F c v hv hp)
  have re := HoareLoop4Window.data_cells F c v hv "resBase" _ _ (v "W4" * v "w4") (v "res")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (vv "w4")) (vv "res")
  simp only [output, resData, writerCells_tensor, HoareLoop4Window.work_cells F c v hv,
    HoareLoop4Window.addressBand, HoareLoop4Window.productBand, vz, pp, ac, re,
    Nat.add_sub_cancel_left, rail1, resW, rail0, ppZ, Bool.false_eq_true, if_false, if_true,
    Nat.add_zero]

theorem later_end (v : String → Nat) : laterBands v (v "W4") = [] := by
  simp [laterBands, zeroBandCells]


#verify_clean guard_of_requires
#verify_clean binders_shape

end FormalRV.Audit.Gidney2025.HoareLoop4LoopCells
