import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Round
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopLowering
import FormalRV.QParamSpec.Hoare.LoweringEnv

/-!
# Inner third-loop range: lowering and accumulator

This module treats the executed inner third-loop range `statement` (`source_shape`: a `forRange "k"` up
to `W3b`), which multiplies the residue by one exponent window's modular power. It lowers each step and
the whole range (`step_lower`, `step_ground`, `lower`), defines the window factor `factor` and the
running `accumulator` with its recursion (`accumulator_zero`, `accumulator_succ`), and places the inner
state at entry in the ready frame (`ready_entry`). The generator is the context's table `Gpr[i]`:
`factor` and `accumulator` take the tables `T`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2InnerInvariant

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3InnerState (inner window)
open HoareLoop3Layout (values)
open HoareLoop3StepUse (parentEnv callEnv)
open HoareLoop3TableAgreement (fuel contribution)
open ResourceProof (gDefs)
open HoareLoop3A2Calls (candidate)
open HoareDlogTables (Tables)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := match GadgetEnv.find candidate "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq (.forRange _ _ _ (.seq s _)) _))) => s
    | _ => .skip
  | none => .skip

theorem source_shape : statement = .forRange "k" (.lit 0) (.var "W3b")
    HoareLoop3A2ParentCall.statement := rfl

def outerEnv (v : String → Nat) (j : Nat) : VarEnv := ("j", j) :: parentEnv v

noncomputable def command (v : String → Nat) (j : Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  (List.range (v "W3b")).foldl
    (fun C k ↦ .useq C (HoareLoop3A2Lowering.command (values v j k) aenv)) .cskip

theorem step_lower (G : Nat) (v : String → Nat) (j k : Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 45) (callEnv v j k) HoareLoop3A2ParentCall.statement).toBaseCom
      aenv (v "dim") (callEnv v j k) 0 =
        some (HoareLoop3A2Lowering.command (values v j k) aenv) := by
  rw [HoareLoop3A2ParentCall.parent_statement, HoareLoop3StepUse.source_shape]
  exact HoareLoop3A2Call.call_lower G (values v j k) aenv (callEnv v j k)
    HoareLoop3StepUse.args (HoareLoop3StepUse.argument_values v j k aenv)

theorem step_ground : groundAfter candidate 45 HoareLoop3A2ParentCall.statement = true := by decide

theorem lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 46) (outerEnv v j) statement).toBaseCom
      aenv (v "dim") (outerEnv v j) 0 = some (command v j aenv) := by
  have hs (k : Nat) :
      (elabAt candidate aenv (G + 45) (callEnv v j k) HoareLoop3A2ParentCall.statement).toBaseCom
        aenv (v "dim") (outerEnv v j) 0 =
          some (HoareLoop3A2Lowering.command (values v j k) aenv) := by
    have hg : isGround (elabAt candidate aenv (G + 45) (callEnv v j k)
        HoareLoop3A2ParentCall.statement) = true := by
      rw [elab_ge_of_groundAfter candidate aenv 45 (callEnv v j k)
        HoareLoop3A2ParentCall.statement step_ground (by omega)]
      exact isGround_of_groundAfter candidate aenv 45 _ step_ground _
    rw [toBaseCom_env_congr _ hg (v "dim") aenv (outerEnv v j) (callEnv v j k) 0]
    exact step_lower G v j k aenv
  rw [source_shape, elab_forRange]
  simp only [outerEnv, parentEnv, nexpr_eval, List.find?_cons, String.reduceBEq,
    Nat.sub_zero, Nat.zero_add]
  change (unrollAsc (fun k ↦ elabAt candidate aenv (G + 45) (callEnv v j k)
    HoareLoop3A2ParentCall.statement) (v "W3b")).toBaseCom aenv (v "dim") (outerEnv v j) 0 = _
  exact (ExE.toBaseCom_unrollAsc_lt aenv (outerEnv v j) 0 _ _ _ (fun k _ ↦ hs k)).trans
    (congrArg some (FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl _ _))

def factor (T : Tables) (v : String → Nat) (j x : Nat) :=
  T.gr (v "i") ^ (window (v "w3") j x * 2 ^ (j * v "w3"))

def accumulator (T : Tables) (v : String → Nat) (j k x r : Nat) :=
  (r % 2 ^ (k * v "w3") * factor T v j x) % v "modulus"

theorem accumulator_zero (T : Tables) (v : String → Nat) (j x r : Nat) :
    accumulator T v j 0 x r = 0 := by
  simp [accumulator, Nat.mod_one]

theorem accumulator_succ (T : Tables) (v : String → Nat) (j k x r : Nat)
    (hm : v "modulus" = T.pr (v "i")) :
    (accumulator T v j k x r + contribution T (v "w3") (v "i") j k
      (HoareLoop3Address.copied v (window (v "w3") j x) (window (v "w3") k r) 0)) %
      v "modulus" = accumulator T v j (k + 1) x r := by
  have hx : window (v "w3") j x < 2 ^ v "w3" := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : window (v "w3") k r < 2 ^ v "w3" := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold HoareLoop3Address.copied
  rw [HoareLoop1LookupAgreement.xor_zero_bounded _ _ (HoareCascadeFamily.packed_lt _ _ _ hy hx)]
  have hlo : HoareCascadeFamily.packed (v "w3")
      (window (v "w3") k r) (window (v "w3") j x) % 2 ^ v "w3" = window (v "w3") k r := by
    unfold HoareCascadeFamily.packed
    rw [Nat.add_comm, Nat.mul_comm (2 ^ v "w3")]
    exact Nat.mul_add_mod_of_lt hy
  have hhi : HoareCascadeFamily.packed (v "w3")
      (window (v "w3") k r) (window (v "w3") j x) / 2 ^ v "w3" = window (v "w3") j x := by
    unfold HoareCascadeFamily.packed
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]
  unfold contribution
  rw [hlo, hhi]
  simpa only [accumulator, factor, hm, window] using!
    HoareLoop3Round.round_arithmetic r (v "w3") k (factor T v j x) (T.pr (v "i"))


theorem ready_entry (v : String → Nat) (h : HoareLoop3Layout.Layout v) (x r : Nat) :
    ∀ p ∈ inner v 2 0 x r 0, p ∈ HoareLoop3InitFrame.ready v x r := by
  have hh := h.helper_address
  have hz : ∀ p ∈ HoareLoop3State.data v 0,
      p ∈ HoareLoop3InitFrame.zeros (v "helpBase") (v "addrBase") := by
    intro p hp
    rw [HoareLoop3InitFrame.mem_zeros]
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp; unfold ModAddBackRow.flagW; exact ⟨by omega, by omega, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
        List.mem_append, List.mem_map, List.mem_range, Nat.zero_testBit] at hq
      rcases hq with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      all_goals exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hp)))
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (hz p hp))))
  · have he : HoareLoop3InnerState.future v 2 0 =
        HoareLoop3InitFrame.zeros (v "cb" + HoareLoop3Layout.firstSize v)
          (HoareLoop3Layout.localEnd v) ++ HoareLoop3InitFrame.zeros (v "recBase")
            (HoareLoop3InnerState.persistentEnd v) := by
      simp only [HoareLoop3InnerState.future, HoareLoop3Layout.stepBase, HoareLoop3Layout.slot,
        Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [he] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hp))
    · exact List.mem_append_right _ (List.mem_append_right _ hp)

#verify_clean source_shape
#verify_clean step_lower
#verify_clean step_ground
#verify_clean lower
#verify_clean accumulator_zero
#verify_clean accumulator_succ
#verify_clean ready_entry

end FormalRV.Audit.Gidney2025.HoareLoop3A2InnerInvariant
