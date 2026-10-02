import FormalRV.Compile.RankedCallCertificate
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.LookupRecursionFixture

/-! The actual Lookup gadget has two self-calls under its nonzero-depth branch. Its call
readiness is proved for every depth, every other parameter/array value, and every placement.
This is the recursive source fuel obligation, not whole-file QEC correctness. -/
namespace FormalRV.CompilerExportTests.RankedLookupCalls

open FormalRV.Compile FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)
open LookupRecursionFixture (source)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

artifact_string_def freshSource from "FormalRV/Examples/Lookup/Lookup.qppm"

theorem source_fresh : some freshSource = LookupRecursionFixture.sourceText := rfl

def candidate := RankedCallCertificate.generate source.gadgets "unaryQROMSegCoh"

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem actual_rank : certificate.rank = "d" := by decide +kernel

theorem actual_body_ready (ctx : Context) :
    SourceFuel.ready (SourceExecution.expand source.gadgets (ctx.index (.var "d")) ctx
      certificate.gadget.body) = true := by
  simpa only [actual_rank] using certificate.body_ready ctx

theorem actual_call_ready (ctx : Context) (args : List GExpr) (placement : MapExpr)
    (arity : certificate.gadget.params.length = args.length) :
    SourceFuel.ready (SourceExecution.expand source.gadgets
      (RankedCallCertificate.callFuel ctx args)
      ctx (.call "unaryQROMSegCoh" args placement)) = true :=
  certificate.call_ready ctx args placement arity

theorem actual_call_stable (ctx : Context) (args : List GExpr) (placement : MapExpr)
    (arity : certificate.gadget.params.length = args.length)
    (fuel : Nat) (enough : RankedCallCertificate.callFuel ctx args ≤ fuel) :
    SourceExecution.expand source.gadgets fuel ctx (.call "unaryQROMSegCoh" args placement) =
      SourceExecution.expand source.gadgets (RankedCallCertificate.callFuel ctx args) ctx
        (.call "unaryQROMSegCoh" args placement) :=
  certificate.call_stable ctx args placement arity fuel enough

theorem actual_insufficient_depth_refused :
    SourceFuel.ready (SourceExecution.expand source.gadgets 1 { env := [("d", 2)] }
      certificate.gadget.body) = false := by decide +kernel

theorem actual_zero_depth_ready :
    SourceFuel.ready (SourceExecution.expand source.gadgets 0 { env := [("d", 0)] }
      certificate.gadget.body) = true := by decide +kernel

def selfCalls : QParamPPMAST → Nat
  | .call name _ _ => if name == "unaryQROMSegCoh" then 1 else 0
  | .app a b | .ite _ a b => selfCalls a + selfCalls b
  | .cond _ body | .embed _ body | .forRange _ _ _ body
  | .forRangeH _ _ _ body | .forRangeDown _ _ body => selfCalls body
  | _ => 0

theorem two_recursive_children : selfCalls certificate.gadget.body = 2 := by decide +kernel

def withoutDecrease : QParamPPMAST → QParamPPMAST
  | .call name (_ :: rest) placement => .call name (.var "d" :: rest) placement
  | .app a b => .app (withoutDecrease a) (withoutDecrease b)
  | .ite p a b => .ite p (withoutDecrease a) (withoutDecrease b)
  | .cond site body => .cond site (withoutDecrease body)
  | .embed off body => .embed off (withoutDecrease body)
  | .forRange name lo hi body => .forRange name lo hi (withoutDecrease body)
  | .forRangeH name lo hi body => .forRangeH name lo hi (withoutDecrease body)
  | .forRangeDown name hi body => .forRangeDown name hi (withoutDecrease body)
  | other => other

def withoutGuard : QParamPPMAST → QParamPPMAST
  | .ite _ a b => .app a b
  | other => other

theorem nondecreasing_call_refused :
    (RankedCallAdmission.generate "unaryQROMSegCoh" "d" certificate.gadget.params.length false
      (withoutDecrease certificate.gadget.body)).isSome = false := by decide +kernel

theorem missing_rank_guard_refused :
    (RankedCallAdmission.generate "unaryQROMSegCoh" "d" certificate.gadget.params.length false
      (withoutGuard certificate.gadget.body)).isSome = false := by decide +kernel

theorem shadowed_rank_refused :
    (RankedCallAdmission.generate "unaryQROMSegCoh" "d" certificate.gadget.params.length false
      (.forRange "d" (.lit 0) (.lit 3) certificate.gadget.body)).isSome = false := by decide +kernel

#verify_clean source_fresh
#verify_clean accepted
#verify_clean actual_rank
#verify_clean actual_body_ready
#verify_clean actual_call_ready
#verify_clean actual_call_stable
#verify_clean actual_insufficient_depth_refused
#verify_clean actual_zero_depth_ready
#verify_clean two_recursive_children
#verify_clean nondecreasing_call_refused
#verify_clean missing_rank_guard_refused
#verify_clean shadowed_rank_refused

end FormalRV.CompilerExportTests.RankedLookupCalls
