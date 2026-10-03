import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees

/-! Integration of the actual Shor inverse-QFT callee with the compilation producer. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftClosure

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open FormalRV.QParamSpecPPM.ProductionConditions
open ShorLocalCallees (context parameters)

def gadget : GadgetDef := (GadgetEnv.find shGadgetsCtl "qftInv").get (by qppm_kernel_rfl)

noncomputable def generated (dim D R M : Nat) :
    ProductionFrontend.Generated (context dim D R M) 32 ⟨.lit 0, []⟩ (.lit 0) gadget.body :=
  (ProductionFrontend.build (context dim D R M) 32 ⟨.lit 0, []⟩ (.lit 0) gadget.body).get
    (by qppm_kernel_rfl)

theorem ancilla_cursor (dim D R M : Nat) :
    (generated dim D R M).draft.next =
      .add (.mul (.sub (.var "n") (.lit 0)) (.lit 3))
        (.mul (.sub (.div (.var "n") (.lit 2)) (.lit 0)) (.lit 9)) := by
  qppm_kernel_rfl

theorem record_capacity (dim D R M n base : Nat) :
    (generated dim D R M).draft.hi (parameters n base) = R + 9 * n + 27 * (n / 2) := by
  have h : (generated dim D R M).draft.hi (parameters n base) =
      R + (0 + n * 9) + 27 * (n / 2) := by
    qppm_kernel_rfl
  omega

def rung : Circ := .ctrl (.add (.var "base") (.var "s"))
  (.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))

theorem rung_resolution :
    (Circ.toQParamPPMAST rung).bind (Synthesis.resolve Synthesis.truncate) =
      some (.app .nop (.app .nop .nop)) := by
  qppm_kernel_rfl

def reversal : Circ := .forRange "i" (.lit 0) (.div (.var "n") (.lit 2))
  (.call "swapW" [.add (.var "base") (.var "i"),
    .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")] MapExpr.idM)

theorem body_pin : gadget.body = .seq
    (.forRange "i" (.lit 0) (.var "n")
      (.seq (.forRange "s" (.lit 0) (.var "i") rung)
        (.H (.add (.var "base") (.var "i"))))) reversal := by
  qppm_kernel_rfl

theorem rung_exact_backend_refused : ScopedCheckedRunIntervals.backendCheck rung = false := by
  qppm_kernel_rfl

noncomputable def rungGenerated (dim D R M : Nat) :
    ProductionFrontend.Generated (context dim D R M) 8 ⟨.lit 0, []⟩ (.lit 0) rung :=
  (ProductionFrontend.build (context dim D R M) 8 ⟨.lit 0, []⟩ (.lit 0) rung).get
    (by qppm_kernel_rfl)

def rungParameters (i s base : Nat) : VarEnv := [("i", i), ("s", s), ("base", base)]

theorem rung_conditions (dim D R M i s base : Nat)
    (hs : s < i) (hdata : base + i < D) (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    (rungGenerated dim D R M).draft.conditions (rungParameters i s base) := by
  qppm_discharge_conditions [context, rungParameters]

theorem rung_error (dim D R M i s base : Nat) :
    ((rungGenerated dim D R M).draft.bounds (rungParameters i s base)).error =
      RzTruncationPacket.error (i - s) := by
  qppm_kernel_rfl

def ladder : Circ := .forRange "s" (.lit 0) (.var "i") rung

noncomputable def ladderGenerated (dim D R M : Nat) :
    ProductionFrontend.Generated (context dim D R M) 12 ⟨.lit 0, []⟩ (.lit 0) ladder :=
  (ProductionFrontend.build (context dim D R M) 12 ⟨.lit 0, []⟩ (.lit 0) ladder).get
    (by qppm_kernel_rfl)

def ladderParameters (i base : Nat) : VarEnv := [("i", i), ("base", base)]

theorem ladder_conditions (dim D R M i base : Nat)
    (hdata : base + i < D) (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    (ladderGenerated dim D R M).draft.conditions (ladderParameters i base) := by
  qppm_discharge_conditions [context, ladderParameters]

theorem ladder_bounds (dim D R M i base : Nat) :
    (ladderGenerated dim D R M).draft.bounds (ladderParameters i base) =
      ScopedProductionCore.Bounds.loop
        (fun s ↦ ⟨RzTruncationPacket.error (i - s), 1, 1, 1⟩) i := by
  have h : (ladderGenerated dim D R M).draft.bounds (ladderParameters i base) =
      ScopedProductionCore.Bounds.loop
        (fun s ↦ ⟨RzTruncationPacket.error (i - (0 + s)), 1, 1, 1⟩) (i - 0) := by
    qppm_kernel_rfl
  simpa only [Nat.zero_add, Nat.sub_zero] using h

theorem ladder_error (dim D R M i base : Nat) :
    ((ladderGenerated dim D R M).draft.bounds (ladderParameters i base)).error =
      ((List.range i).map (fun s ↦ RzTruncationPacket.error (i - s))).sum := by
  rw [ladder_bounds, ScopedProductionCore.Bounds.loop_unit]

theorem ladder_compiler_correct (dim D R M i base : Nat)
    (hdata : base + i < D) (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 12 [] dim (ladderParameters i base) 0 ladder S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (ladderParameters i base)
        (ladderGenerated dim D R M).stage.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((ladderGenerated dim D R M).draft.lo (ladderParameters i base))
            ((ladderGenerated dim D R M).draft.hi (ladderParameters i base))) actual S J
          ((List.range i).map (fun s ↦ RzTruncationPacket.error (i - s))).sum := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (ladderGenerated dim D R M).correct
    ShorCompileStages.rawGs (by qppm_kernel_rfl) (ladderParameters i base)
    (ladder_conditions dim D R M i base hdata hanc hrec hfit)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  change Junk.ApproxLowersUpToJunkOn _ actual S J
    ((ladderGenerated dim D R M).draft.bounds (ladderParameters i base)).error at hj
  rwa [ladder_error] at hj

set_option maxHeartbeats 4000000 in
theorem conditions (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n + 9 * (n / 2) ≤ R)
    (hrec : R + 9 * n + 27 * (n / 2) ≤ M) (hfit : M < dim) :
    (generated dim D R M).draft.conditions (parameters n base) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals repeat' first
    | rfl
    | decide
    | (solve | simp [context, parameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval] at * <;> omega)
    | qppm_decide_true
    | qppm_and_true
    | apply And.intro
    | intro
  · have cap : R + (0 + n * 9) + 27 * (n / 2) ≤ M := by omega
    convert cap using 1 <;> qppm_kernel_rfl
  all_goals
    rename_i k hk
    have hkn : k < n / 2 := by
      convert hk using 1 <;> qppm_kernel_rfl
    have bound : (0 + (base + n - 1 - (0 + k))).succ ≤ D := by omega
    convert bound using 1 <;> qppm_kernel_rfl

open Lean Meta Elab Tactic in
elab "qppm_qft_endpoint" : tactic => withMainContext do
  let goal ← getMainGoal
  let expected ← goal.getType
  let args ← #[`dim, `D, `R, `M, `n, `base, `hdata, `hanc, `hrec, `hfit].mapM
    fun name => do return ← getFVarFromUserName name
  let dims := args.extract 0 4
  let ctx := mkAppN (mkConst ``context) dims
  let rawGs := mkConst ``ShorCompileStages.rawGs
  let gen := mkAppN (mkConst ``generated) dims
  let env := mkAppN (mkConst ``parameters) (args.extract 4 6)
  let cond := mkAppN (mkConst ``conditions) args
  let lib := mkAppN (mkConst ``CitedCallDraft.Generated.library)
    #[ctx, rawGs, mkNatLit 9, mkConst ``ShorLocalCallees.hadamardCall,
      mkAppN (mkConst ``ShorLocalCallees.hadamardGenerated) dims]
  let body := mkApp (mkConst ``GadgetDef.body) (mkConst ``gadget)
  let correct := mkAppN (mkConst ``ProductionFrontend.Generated.correct)
    #[ctx, mkNatLit 32, body, gen, rawGs, lib, env, cond]
  let correctType ← inferType correct
  let proof := mkAppN (mkConst ``And.right) #[correctType.getAppArgs[0]!, expected, correct]
  let used ← (collectFVars (collectFVars {} expected) proof).addDependencies
  let vars := (← getLCtx).getFVarIds.filter used.fvarSet.contains |>.map mkFVar
  let closedType ← mkForallFVars vars expected
  let closedProof ← mkLambdaFVars vars proof
  let levels := (collectLevelParams {} closedType).params.toList
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma levels closedType closedProof
  goal.assign (mkAppN (mkConst name (levels.map .param)) vars)
  replaceMainGoal []

set_option maxHeartbeats 4000000 in
theorem compiler_correct (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n + 9 * (n / 2) ≤ R)
    (hrec : R + 9 * n + 27 * (n / 2) ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 32 [] dim (parameters n base) 0 gadget.body S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base)
        (generated dim D R M).stage.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((generated dim D R M).draft.lo (parameters n base))
            ((generated dim D R M).draft.hi (parameters n base))) actual S J
          ((generated dim D R M).draft.bounds (parameters n base)).error := by
  qppm_qft_endpoint

#verify_clean rung_exact_backend_refused
#verify_clean ancilla_cursor
#verify_clean record_capacity
#verify_clean rung_resolution
#verify_clean body_pin
#verify_clean rung_conditions
#verify_clean rung_error
#verify_clean ladder_conditions
#verify_clean ladder_bounds
#verify_clean ladder_error
#verify_clean ladder_compiler_correct
#verify_clean conditions
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftClosure
