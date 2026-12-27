import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopEns
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeLower1
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopLowering
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareOutcomes

/-!
# Lowering of the top program's statements

This module lowers the top program's statements: its six statements lower in sequence, each call at its
parsed arguments, which evaluate to the callees' parameters (the record bases after the approximate
modexp's records and the measured accumulator's). `cwaG_eval` evaluates the parsed record width of the
approximate modexp, `hloop_lower` lowers the exponent band of Hadamards `hloopC`, and `gp_call_lower`
lowers the parsed call `gGradientPrep(g, gradBase)` to its body at any environment.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open FormalRV.QParam.Ex1W (hBandComW)
open ResourceProof (gGadgets)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)

/-- the first loop's record words and the relative records, as parsed -/
def t1G : GExpr :=
  .mul (.var "W1") (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1"))
    (.mul (.lit 2) (.var "D"))) (.lit 2))
def t2G : GExpr :=
  .mul (.var "W1") (.sub (.sub (.add (.pow (.lit 2) (.div (.var "w1") (.lit 2)))
    (.pow (.lit 2) (.sub (.var "w1") (.div (.var "w1") (.lit 2))))) (.var "w1")) (.lit 2))

/-- the approximate modexp's record width, as parsed -/
def cwaG : GExpr :=
  .add (.add (.add (.mul (.var "P") HoarePrimeLoopLowering.recordWidthExpr) t1G) (.var "D")) t2G

theorem cwaG_eval (env : VarEnv) (aenv : ArrEnv) (u : String → Nat)
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (hD : 2 ≤ u "D")
    (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a") : cwaG.eval env aenv = cWA u := by
  let v' : String → Nat := fun s ↦ (GExpr.var s).eval env aenv
  have hv' (s : String) (h : s ≠ "cb") : v' s = u s := hv s h
  have hw := HoarePrimeLoopLowering.record_width_eval env aenv v' (fun _ ↦ rfl)
    (by rw [hv' "D" (by decide)]; exact hD)
    (by rw [hv' "D" (by decide), hv' "cl" (by decide)]; exact hcl)
    (by rw [hv' "W3a" (by decide)]; exact ha)
  have hwu : HoarePrimeStepAdmission.recordWidth v' = pW u := by
    rw [← PrimesFramed.recordWidth_eq u hD hcl ha]
    unfold HoarePrimeStepAdmission.recordWidth HoarePrimeRecordWidth.widthInt
    simp (disch := decide) only [hv']
  change (GExpr.var "P").eval env aenv * HoarePrimeLoopLowering.recordWidthExpr.eval env aenv +
      (GExpr.var "W1").eval env aenv * (2 ^ (GExpr.var "w1").eval env aenv -
        (GExpr.var "w1").eval env aenv + 2 * (GExpr.var "D").eval env aenv - 2) +
      (GExpr.var "D").eval env aenv +
      (GExpr.var "W1").eval env aenv * (2 ^ ((GExpr.var "w1").eval env aenv / 2) +
        2 ^ ((GExpr.var "w1").eval env aenv - (GExpr.var "w1").eval env aenv / 2) -
        (GExpr.var "w1").eval env aenv - 2) = _
  rw [hw, hwu, hv "P" (by decide), hv "W1" (by decide), hv "w1" (by decide),
    hv "D" (by decide)]
  unfold cWA tailWidth HoareLoop1LookupContract.recordStride HoareTailRow.relStride
  ring

/-- the exponent band of Hadamards, the top's own first statement -/
def hloopC : Circ :=
  .forRange "b" (.lit 0) (.var "m") (.H (.add (.var "expBase") (.var "b")))

theorem hloop_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim E m : Nat)
    (hE : (GExpr.var "expBase").eval env aenv = E) (hm : (GExpr.var "m").eval env aenv = m) :
    (elabAt gGadgets aenv (F + 2) env hloopC).toBaseCom aenv dim env 0 =
      some (hBandComW dim (fun i ↦ E + i) m) := by
  have h : elabAt gGadgets aenv (F + 2) env hloopC =
      FormalRV.QParam.unrollAsc (fun k => elabAt gGadgets aenv (F + 1) (("b", 0 + k) :: env)
        (Circ.H (GExpr.add (GExpr.var "expBase") (GExpr.var "b"))))
        ((GExpr.var "m").eval env aenv - (GExpr.lit 0).eval env aenv) := rfl
  rw [h, hm, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero,
    FormalRV.QParamSpec.BasisRail.hBandComW_eq_foldl]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim env 0 _ _ (fun k ↦ ?_) m
  have hEk : (GExpr.var "expBase").eval (("b", 0 + k) :: env) aenv = E := by
    have := hE
    simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?] using! this
  have hbk : (GExpr.var "b").eval (("b", 0 + k) :: env) aenv = k := by
    simp [Symbolic.NExpr.eval, List.find?]
  show some (Com.embedU (BaseUCom.H (0 + ((GExpr.var "expBase").eval (("b", 0 + k) :: env) aenv +
    (GExpr.var "b").eval (("b", 0 + k) :: env) aenv)))) = _
  rw [hEk, hbk, Nat.zero_add]

/-- the parsed call `gGradientPrep(g, gradBase)` lowers to its body at any environment -/
theorem gp_call_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim g gb : Nat)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [g, gb]) :
    (elabAt gGadgets aenv (F + 4) env (.call "gGradientPrep" args .idM)).toBaseCom aenv dim env 0
      = some (SemanticProof.gpCom dim gb g) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gGradientPrep" = some d := ⟨_, rfl⟩
  rw [OnePrimeFramed.call_lits aenv (F + 3) env "gGradientPrep" d hd rfl args [g, gb] he]
  have h : elabAt gGadgets aenv (F + 4) env
      (Circ.call "gGradientPrep" ([g, gb].map GExpr.lit) MapExpr.idM) =
      Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets aenv (F + 1) (("i", 0 + i) :: env)
            (Circ.H (GExpr.add
              (GExpr.add (GExpr.lit gb) (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
              (GExpr.lit 1))))
          (g - 0))
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets aenv (F + 1) (("i", 0 + i) :: env)
            (Circ.Rz
              (GExpr.add
                (GExpr.add (GExpr.lit gb) (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
                (GExpr.lit 1))
              (GExpr.sub (GExpr.sub (GExpr.lit g) (GExpr.var "i")) (GExpr.lit 1))))
          (g - 0)) := rfl
  rw [h, Nat.sub_zero, SemanticProof.gpCom]
  have hik (k : Nat) : (GExpr.var "i").eval (("i", 0 + k) :: env) aenv = k := by
    simp [Symbolic.NExpr.eval, List.find?]
  refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParamSpec.BasisRail.hBandComW_eq_foldl]
    refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim env 0 _ _ (fun k ↦ ?_) g
    show some (Com.embedU (BaseUCom.H (0 + (gb + 3 * (GExpr.var "i").eval
      (("i", 0 + k) :: env) aenv + 1)))) = _
    rw [hik, SemanticProof.gpWire, show 0 + (gb + 3 * k + 1) = gb + 1 + 3 * k by omega]
  · rw [FormalRV.QParamSpec.BasisPhaseBand.rzCom_eq_foldl]
    refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim env 0 _ _ (fun k ↦ ?_) g
    show some (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (g - (GExpr.var "i").eval
      (("i", 0 + k) :: env) aenv - 1))) (0 + (gb + 3 * (GExpr.var "i").eval
        (("i", 0 + k) :: env) aenv + 1)))) = _
    rw [hik, FormalRV.QParamSpec.BasisPhaseBand.gradAngle, SemanticProof.gpWire,
      show 0 + (gb + 3 * k + 1) = gb + 1 + 3 * k by omega]

end FormalRV.Audit.Gidney2025.TopFramed
