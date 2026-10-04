import FormalRV.Examples.DJ.Proof
import FormalRV.Examples.Primer.NparHClean
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-!
The source side of the complete DJ compilation proof. These are wrappers around the
existing proofs of the actual parsed source program, including its probability-one
outcome. The context explicitly places logical classical slot zero at physical wire
`n + 1`, as required by the source declaration.
-/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.SourceSemantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateObligation
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.Examples.DJ.Spec
open FormalRV.QParamSpec.BasisRail
open Matrix

def runEnv (n a : Nat) : VarEnv := [("n", n), ("a", a)]

def context (dim n a : Nat) : Ctx :=
  { vars := (FormalRV.QParamSpecPPM.Obligation.ctxOfEnv dim (runEnv n a)).vars,
    rbase := n + 1 }

theorem context_for (dim n a : Nat) :
    ContextFor dim (runEnv n a) [] (context dim n a) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro name h
    simp only [runEnv, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl <;> simp [context, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv,
      Ctx.lookupVar, runEnv, nexpr_eval]
  · simp

theorem eval_n (de : DefEnv) (F dim n a : Nat) :
    SExpr.evalF de F (context dim n a) (.var "n") = (n : ℂ) := by
  exact valN_var de F _ "n" n (by
    simp [context, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, Ctx.lookupVar, runEnv])

theorem eval_a (de : DefEnv) (F dim n a : Nat) :
    SExpr.evalF de F (context dim n a) (.var "a") = (a : ℂ) := by
  exact valN_var de F _ "a" a (by
    simp [context, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, Ctx.lookupVar, runEnv])

/-- The proof context is the context computed from the parsed source header. -/
theorem block_context (de : DefEnv) (F dim n a : Nat) :
    blockCtx djCReq de F dim (runEnv n a) = context dim n a := by
  have hwidth : djCReq.qWidth = some (.add (.var "n") (.lit 1)) := rfl
  simp [blockCtx, hwidth, context, FormalRV.QParamSpecPPM.Obligation.ctxOfEnv,
    runEnv, SExpr.evalF, Ctx.lookupVar, toN, toI]

/-- Six source components, exactly the normal form returned by the existing elaborator. -/
noncomputable def model (dim n a : Nat) : BaseCom dim :=
  Com.useq
    ((List.range n).foldl (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
    (Com.useq (Com.embedU (BaseUCom.X n))
      (Com.useq (Com.embedU (BaseUCom.H n))
        (Com.useq
          ((List.range n).foldl (fun acc k => Com.useq acc
            (if a.testBit k then Com.embedU (BaseUCom.CNOT k n) else Com.cskip)) Com.cskip)
          (Com.useq
            ((List.range n).foldl
              (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
            ((List.range n).foldl
              (fun acc k => Com.useq acc (recCellCom dim k (n + 1 + k))) Com.cskip)))))

theorem source_pin (dim n a : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] 64 (runEnv n a) djProgC).toBaseCom
      [] dim (runEnv n a) 0 = some (model dim n a) :=
  djProgC_lower (runEnv n a)

theorem quantum_spec (de : DefEnv) (F dim n a : Nat)
    (hn : 0 < n) (hfit : n + 1 + n ≤ dim) :
    specTriple djCReq de F (context dim n a) dim (model dim n a) :=
  djC_correct de F _ dim (runEnv n a) hn (by change n + 1 ≤ dim; omega) hfit
    (eval_n de F dim n a) _ (source_pin dim n a)

theorem input_is_zero (de : DefEnv) (F dim n a : Nat) (pre : Assertion)
    (hpre : djCReq.assumes = some pre) :
    inputDensity de F (context dim n a) dim pre =
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false) := by
  rw [djC_assumes] at hpre
  cases hpre
  unfold inputDensity Assertion.toVec
  rw [toVec_ketConst_false]
  rfl

theorem classical_spec (de : DefEnv) (F dim n a : Nat) :
    specCregOf djCReq de F (context dim n a) dim (model dim n a) := by
  unfold specCregOf
  rw [djC_binders]
  change cregHolds _ _ _ _ _ []
  simp [cregHolds]

theorem outcome_spec (de : DefEnv) (F dim n a : Nat)
    (hn : 0 < n) (hfit : n + 1 + n ≤ dim) :
    specOutcomesOf djCReq de F (context dim n a) dim (model dim n a) := by
  unfold specOutcomesOf
  rw [djC_binders]
  intro _
  rw [djC_assumes]
  change specOutcomes djCReq de F (context dim n a) dim
    (c_eval (model dim n a) (inputDensity _ _ _ _ _))
  rw [input_is_zero de F dim n a _ djC_assumes]
  refine djC_outcomes de F _ dim (runEnv n a) hn (by change n + 1 ≤ dim; omega)
    hfit (eval_n de F dim n a) ?_ rfl _ (source_pin dim n a)
  rw [eval_a]
  simp [toN, toI, djA, runEnv, nexpr_eval]

theorem clean_input (de : DefEnv) (F dim n a : Nat) (pre : Assertion)
    (hpre : djCReq.assumes = some pre) (W : List Nat) (hW : ∀ w ∈ W, w < dim) :
    FormalRV.QParamSpecPPM.Junk.CleanOn dim W (inputDensity de F (context dim n a) dim pre) := by
  rw [input_is_zero de F dim n a pre hpre]
  exact FormalRV.Examples.Primer.NparHClean.cleanOn_zero dim W hW

/-- The real source never touches the VM resource region above its data and records. -/
theorem source_fresh (dim n a w : Nat) (hw : n + 1 + n ≤ w) :
    FormalRV.QParamSpecPPM.Junk.ComFresh w (model dim n a) := by
  have hH : FormalRV.QParamSpecPPM.Junk.ComFresh w
      ((List.range n).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip : BaseCom dim) := by
    apply FormalRV.QParamSpecPPM.ResourceCommutation.fresh_foldl _ _ (Com.cskip : BaseCom dim) trivial
    intro k hk
    simp only [List.mem_range] at hk
    change w ≠ k
    omega
  refine ⟨hH, ?_, ?_, ?_, hH, ?_⟩
  · change w ≠ n; omega
  · change w ≠ n; omega
  · apply FormalRV.QParamSpecPPM.ResourceCommutation.fresh_foldl _ _ (Com.cskip : BaseCom dim) trivial
    intro k hk
    simp only [List.mem_range] at hk
    split
    · change w ≠ k ∧ w ≠ n
      omega
    · trivial
  · apply FormalRV.QParamSpecPPM.ResourceCommutation.fresh_foldl _ _ (Com.cskip : BaseCom dim) trivial
    intro k hk
    simp only [List.mem_range] at hk
    change (w ≠ k ∧ w ≠ n + 1 + k ∧ True) ∧
      (w ≠ n + 1 + k ∧ w ≠ k ∧ True)
    exact ⟨⟨by omega, by omega, trivial⟩, by omega, by omega, trivial⟩

#verify_clean quantum_spec
#verify_clean outcome_spec
#verify_clean context_for

end FormalRV.Examples.DJ.SourceSemantic
