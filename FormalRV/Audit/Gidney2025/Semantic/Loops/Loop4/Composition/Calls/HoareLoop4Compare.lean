import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareInput
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4ComparisonLookup

/-!
# Comparator inside the parsed fourth-loop conditional

This module places the comparator inside the parsed fourth-loop conditional. Its geometry and fresh records
follow from the parent row (`geometry`, `records_within_step`, `fresh_subset`). The callee's row
(`spec gidneyCompare`, `∀ base < dim . ∀α .` at spectator scope, `HoareCompareCoherent`) is supplied at its
placement binder `base := accBase` under every amplitude (`parsed_contract`), and applied at the collected
amplitude of any admitted coherent family (`parsed_family_marginal`); the surrounding conditional's coherent
state handoff remains a separate obligation.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4Compare

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Examples.Lookup.SegCohGeneric
open ResourceProof (gDefs gGadgets gL4StepReq gCmpReq)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize)
open HoareLoop4Window (callEnv)
open HoareLoop4ComparisonLookup (nextBase next_base_value frame)

def statement : Circ := match HoareLoop4Window.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq (.cif _ (.seq _ (.seq cmp _))) _))))))))) => cmp
  | _ => .skip

def args : List GExpr := [.add (.var "f") (.lit 1),
  .add (.add (.var "cb")
    (.mul (.lit 2) (.sub (.pow (.lit 2) (.var "w4")) (.var "w4"))))
    (.mul (.lit 3) (.var "f"))]

theorem source_shape :
    statement = .embed (.var "accBase") (.call gCmpReq.unit args .idM) := rfl

theorem argument_values (v : String → Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (callEnv v) aenv) = [v "f" + 1, nextBase v] := by
  rw [next_base_value]
  rfl

/-- The entire comparator record interval fits, not merely its first slot. -/
theorem records_within_step (v : String → Nat) (hf : 1 ≤ v "f") :
    nextBase v + (v "f" + 1) ≤ v "cb" + stepSize v := by
  have hh := Nat.lt_two_pow_self (n := v "w4" / 2)
  have hl := Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2)
  have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
  rw [next_base_value]
  unfold stepSize
  omega

theorem geometry (v : String → Nat) (h : StepGuard v) :
    2 ≤ v "f" + 1 ∧ v "accBase" + (3 * (v "f" + 1) + 3) ≤ nextBase v ∧
      nextBase v + (v "f" + 1) ≤ v "dim" := by
  have hr := records_within_step v h.2.1
  have hb : v "cb" ≤ nextBase v := by rw [next_base_value]; omega
  rcases h with ⟨_, hf, _, _, _, _, _, _, har, _, _, _, hrec, hrt, _, htc, hd, _⟩
  exact ⟨by omega, by omega, by omega⟩

/-- the callee's context: its three scalars and its placement `base` at the accumulator -/
def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("n", ((v "f" + 1 : Nat) : ℂ)), ("cb", (nextBase v : ℂ)),
    ("dim", (v "dim" : ℂ)), ("base", (v "accBase" : ℂ))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) :
    HoareCompareCoherent.Values (context c v) (v "dim") (v "accBase") (v "f" + 1) (nextBase v) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [context, Ctx.lookupVar]

theorem callee_requires (F : Nat) (c : Ctx) (v : String → Nat) (h : StepGuard v) :
    SProp'.holds gDefs F (context c v) gCmpReq.requires := by
  obtain ⟨hn, hcb, hd⟩ := geometry v h
  exact HoareCompareCoherent.requires_of_layout F _ _ _ _ _ (context_values c v) ⟨hn, hcb, hd⟩

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (hf : 1 ≤ v "f") :
    (elabAt gGadgets aenv (G + 17) (callEnv v) statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 =
        some (HoareCompareSource.sourceCommand (v "dim") (v "accBase") (v "f" + 1)
          (nextBase v)) := by
  rw [source_shape, elab_embed]
  have hoff : (GExpr.var "accBase").eval (callEnv v) aenv = v "accBase" := rfl
  rw [hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
  exact HoareCompareSource.call_lower G _ _ _ _ (by omega) _ _ aenv args
    (argument_values v aenv)

/-- Supply the actual shifted callee's parsed row at its placement binder (`base := accBase`):
its `requires` at every amplitude, and its block under every amplitude binder.  The source
guard and all physical placement conditions follow from the parent requires. -/
theorem parsed_contract (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 17) (callEnv v) statement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      (∀ α : Nat → ℂ, SProp'.holds gDefs (F + 1)
        (HoareCompareCoherent.ampCtx (context c v) α) gCmpReq.requires) ∧
      underBinders gDefs (F + 1) gCmpReq.binders.tail (context c v) (fun cc ↦
        SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
          BlockAt gCmpReq gDefs (F + 1) cc (v "dim") C) := by
  have h := ((step_guard_iff F c v hv).mp hr).2
  obtain ⟨hn, hcb, hd⟩ := geometry v h
  refine ⟨_, lower G v aenv h.2.1, fun α ↦ ?_, ?_⟩
  · exact HoareCompareCoherent.requires_of_layout (F + 1) _ _ _ _ _
      (HoareCompareCoherent.values_amps _ _ _ _ _ (context_values c v) α) ⟨hn, hcb, hd⟩
  · exact HoareCompareCoherent.placed F (context c v) (v "dim") (v "accBase") (v "f" + 1)
      (nextBase v) (context_values c v)

def fresh (v : String → Nat) : List (Nat × Bool) :=
  (v "accBase" + (3 * (v "f" + 1) + 2), false) ::
    ((List.range (v "f" + 1)).map (fun i ↦ (v "accBase" + (3 * i + 2), false)) ++
      zeroBandCells (nextBase v) (v "f" + 1))

/-- The preceding lookup's retained frame supplies all fresh carries, the phase flag,
and each comparator record. It does not supply a coherent operand state by itself. -/
theorem fresh_subset (v : String → Nat) (h : StepGuard v) (r b : Nat) :
    ∀ p ∈ fresh v, p ∈ frame v r b := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_left _ List.mem_cons_self
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨(3 * i + 2, false), ?_, rfl⟩
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, hi, by simp⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    apply List.mem_append_right
    apply List.mem_append_right
    apply (mem_zeroBandCells _ _ _).mpr
    have hr := records_within_step v h.2.1
    exact ⟨i, by omega, rfl⟩


/-- Consume the parsed comparator spec on every admitted coherent caller family.
The marginal discards only the fresh comparator records; all spectator correlations remain.
All width, separation and capacity conditions come from the actual parent requires. -/
theorem parsed_family_marginal {ι : Type} (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires) (aenv : ArrEnv)
    (S : Finset ι) (α : ι → ℂ) (a b : ι → Nat) (states : ι → Nat → Bool)
    (hin : ∀ x ∈ S, a x < 2 ^ (v "f" + 1) ∧ b x < 2 ^ (v "f" + 1) ∧
      (∀ i < v "f" + 1, states x (v "accBase" + (3 * i)) = (a x).testBit i ∧
        states x (v "accBase" + (3 * i + 1)) = (b x).testBit i ∧
        states x (v "accBase" + (3 * i + 2)) = false) ∧
      (∀ k < v "f" + 1, states x (nextBase v + k) = false) ∧
        states x (v "accBase" + (3 * (v "f" + 1) + 2)) = false) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 17) (callEnv v) statement).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some C ∧
      forgetRest (v "dim")
          (HoareCompareCoherentUse.released (v "accBase") (v "f" + 1) (nextBase v) (v "dim"))
          (c_eval C (superOf (v "dim") S α states)) =
        forgetRest (v "dim")
          (HoareCompareCoherentUse.released (v "accBase") (v "f" + 1) (nextBase v) (v "dim"))
          (superOf (v "dim") S
            (fun x ↦ α x * HoareCompareSweep.comparisonPhase (v "f" + 1) (a x) (b x))
            states) := by
  have h := ((step_guard_iff F c v hv).mp hr).2
  obtain ⟨hn, hcb, hd⟩ := geometry v h
  refine ⟨_, lower G v aenv h.2.1, ?_⟩
  apply HoareCompareInput.source_family F (context c v) (v "accBase") (v "f" + 1)
    (nextBase v) (v "dim") ?_ hn hcb hd S α a b states hin
  simp [HoareCompareWriters.Values, context, Ctx.lookupVar]

#verify_clean geometry
#verify_clean callee_requires
#verify_clean lower
#verify_clean parsed_contract
#verify_clean fresh_subset
#verify_clean parsed_family_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4Compare
