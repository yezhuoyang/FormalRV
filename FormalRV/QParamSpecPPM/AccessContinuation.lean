import FormalRV.QParamSpecPPM.AccessSummary
import FormalRV.QParamSpecPPM.ClosedScopeContinuation

/-! Definite assignment composes over the actual saved instruction continuations. These
rules preserve the existing path-sensitive summary; measured branches export no writes. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AccessContinuation

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open AccessSummary ClosedScopeSpine

theorem analyze_plug (env : VarEnv) (ae : ArrEnv) (xs : List QParamPPMAST)
    (tail : QParamPPMAST) :
    analyze env ae (plug xs tail) =
      (analyze env ae (plug xs .nop)).then (analyze env ae tail) := by
  induction xs with
  | nil => simp [plug, analyze, leaf]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, analyze, Summary.then_assoc] using
        congrArg (fun s ↦ (analyze env ae x).then s) ih

theorem supported_plug (xs : List QParamPPMAST) (tail : QParamPPMAST) :
    ResourceUsage.supported (plug xs tail) =
      (ResourceUsage.supported (plug xs .nop) && ResourceUsage.supported tail) := by
  induction xs with
  | nil => simp [plug, ResourceUsage.supported]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, ResourceUsage.supported, Bool.and_assoc] using
        congrArg (fun b ↦ ResourceUsage.supported x && b) ih

theorem parameterOnly_plug (xs : List QParamPPMAST) (tail : QParamPPMAST) :
    parameterOnly (plug xs tail) = (parameterOnly (plug xs .nop) && parameterOnly tail) := by
  induction xs with
  | nil => simp [plug, parameterOnly]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, parameterOnly, Bool.and_assoc] using
        congrArg (fun b ↦ parameterOnly x && b) ih

theorem app {env : VarEnv} {ae : ArrEnv} {a b : QParamPPMAST}
    (ha : Verified a env ae) (hb : Verified b env ae) : Verified (.app a b) env ae := by
  rcases ha with ⟨has, hap, har⟩
  rcases hb with ⟨hbs, hbp, hbr⟩
  simp [Verified, ResourceUsage.supported, parameterOnly, analyze, Summary.then,
    has, hap, har, hbs, hbp, hbr]

theorem splice {env : VarEnv} {ae : ArrEnv} (xs : List QParamPPMAST) (tail : QParamPPMAST)
    (ha : Verified (plug xs .nop) env ae) (hb : Verified tail env ae) :
    Verified (plug xs tail) env ae := by
  rcases ha with ⟨has, hap, har⟩
  rcases hb with ⟨hbs, hbp, hbr⟩
  unfold Verified
  rw [supported_plug, parameterOnly_plug, analyze_plug]
  simp [Summary.then, has, hap, har, hbs, hbp, hbr]

theorem nop (env : VarEnv) (ae : ArrEnv) : Verified .nop env ae := ⟨rfl, rfl, rfl⟩

theorem ite {env : VarEnv} {ae : ArrEnv} {a b : QParamPPMAST} (guard : GPred)
    (hg : guard.arrSyms.contains recRegsArr = false)
    (ha : Verified a env ae) (hb : Verified b env ae) : Verified (.ite guard a b) env ae := by
  refine ⟨by simp [ResourceUsage.supported, ha.1, hb.1],
    by simp only [parameterOnly, hg, Bool.not_false, ha.2.1, hb.2.1, Bool.and_true], ?_⟩
  simp only [analyze]
  split <;> [exact ha.2.2; exact hb.2.2]

theorem forRange (env : VarEnv) (ae : ArrEnv) (v : String) (lo hi : GExpr)
    (body : QParamPPMAST) (hl : lo.arrSyms = []) (hh : hi.arrSyms = [])
    (hb : ∀ e, Verified body e ae) : Verified (.forRange v lo hi body) env ae := by
  refine ⟨(hb env).1, ?_, ?_⟩
  · simp [parameterOnly, hl, hh, (hb env).2.1]
  · apply Summary.fold_closed
    intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    exact (hb _).2.2

#verify_clean analyze_plug
#verify_clean supported_plug
#verify_clean parameterOnly_plug
#verify_clean app
#verify_clean splice
#verify_clean nop
#verify_clean ite
#verify_clean forRange

end FormalRV.QParamSpecPPM.AccessContinuation
