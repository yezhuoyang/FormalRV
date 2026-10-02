import FormalRV.QParamSpecPPM.ScopedProducedSpec
import FormalRV.QParamSpecPPM.ScopedProductionBounds

/-! A structural regression with two nested calls, sequence normalization and a parametric
loop whose rotation exponent depends on the bound index. Every child packet is produced
by the shared induction. This is a compiler contract regression, not a saved Shor artifact. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.NestedRzProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedPacketProducer

def inner : GadgetDef := ⟨"inner", ["q", "k"], .Rz (.var "q") (.var "k"), ""⟩
def outer : GadgetDef :=
  ⟨"outer", ["q", "k"], .call "inner" [.var "q", .var "k"] MapExpr.idM, ""⟩
def gs : GadgetEnv := [inner, outer]
def compiled (g : GadgetDef) : PPMGadget :=
  ⟨g.name, g.params, (Circ.toQParamPPMAST g.body).getD .nop⟩
def rawGs : PPMGadgetEnv := gs.map compiled
def pgs : PPMGadgetEnv := (Synthesis.resolveGadgets Synthesis.truncate rawGs).getD []
def exponent : GExpr := .add (.var "j") (.var "i")
def args : List GExpr := [.var "q", exponent]
def body : Circ := .seq .skip (.call "outer" args MapExpr.idM)
def source : Circ := .forRange "i" (.lit 0) (.var "n") body
def raw : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def resolved : QParamPPMAST := (Synthesis.resolve Synthesis.truncate raw).getD .nop
def out : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") .nop
def start : Cursor := ⟨.lit 0, []⟩
def inside : Cursor := loopInside start "i" (.lit 0) (.var "n") .nop
def finish : Cursor := loopAfter start "i" (.lit 0) (.var "n") .nop
def config (q : Nat) : Placement := ⟨.lit (q+1), .lit (q+1), .lit (q+1), .lit 0⟩
def env (q j n : Nat) : VarEnv := [("q", q), ("j", j), ("n", n)]
noncomputable def budget (j n : Nat) : Bounds :=
  Bounds.loop (fun i ↦ ⟨RzTruncationPacket.error (j+i), 1, 1, 1⟩) n

theorem inner_link : ScopedProducedCalls.Linked gs rawGs "inner" args inner (compiled inner) :=
  .of_raw ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem outer_link : ScopedProducedCalls.Linked gs rawGs "outer" args outer (compiled outer) :=
  .of_raw ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pins : ScopedProducedSpec.Pins Synthesis.truncate rawGs pgs 64
    source raw resolved out (.lit 0) := by constructor <;> rfl

theorem admission (dim q j n : Nat) (hfit : q+1 < dim) :
    Checked gs rawGs (config q) [] dim (q+1) 5 (env q j n) start finish
      0 (q+1) (q+1) (q+1) source out (budget j n) := by
  have h := Checked.forRange (gs := gs) (rawGs := rawGs) (cfg := config q) (ae := [])
    (dim := dim) (D := q+1) (sf := 4) (env := env q j n) (st := start) (bodyAfter := inside)
    (off := 0) (M := q+1) (r := q+1) (pitch := 0) (body := body) (out := .nop)
    "i" (.lit 0) (.var "n") .skip (fun i ↦ ⟨RzTruncationPacket.error (j+i), 1, 1, 1⟩)
    rfl rfl le_rfl (by simp) hfit (by
      intro i hi
      have leaf := Checked.rz (gs := gs) (rawGs := rawGs) (cfg := config q) (ae := [])
        (dim := dim) (D := q+1) 0 (("i", i) :: env q j n) inside (q+1) (q+1)
        (.var "q") exponent (by simp [config, env, nexpr_eval]) le_rfl le_rfl hfit
      have first := Checked.call args inner_link (by decide) (by decide) (by decide) leaf
      have second := Checked.call args outer_link (by decide) (by decide) (by decide) first
      have empty := Checked.skip (gs := gs) (rawGs := rawGs) (cfg := config q) (ae := [])
        (dim := dim) (D := q+1) 2 (("i", i) :: env q j n) inside 0 (q+1) (q+1)
        le_rfl le_rfl hfit
      have combined := Checked.normalize (ScopedCheckedRunLoops.BodySyntax.normalized
        (raw := .app .nop .nop) rfl) (Checked.seq empty second)
      simpa [body, rzBounds, Bounds.seq, Bounds.exact, config, exponent, env, nexpr_eval]
        using combined)
  simpa [source, out, finish, budget, env, nexpr_eval] using h

theorem error_sum (j n : Nat) : (budget j n).error =
    ((List.range n).map (fun i ↦ RzTruncationPacket.error (j+i))).sum := by
  rw [budget, Bounds.loop_unit]

theorem correct (dim q j n : Nat) (hfit : q+1 < dim) :
    Circ.toQParamPPMAST source = some raw ∧ ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs 5 [] dim (env q j n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 64 [] dim (.lit (q+1))
        (.lit (q+1)) (.lit (q+1)) (env q j n) raw = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (q+1) (q+1) (q+1)) actual S J
          (((List.range n).map (fun i ↦ RzTruncationPacket.error (j+i))).sum) := by
  have h := ScopedProducedSpec.correct (admission dim q j n hfit) pins
  simpa only [error_sum] using h

theorem missing_argument_rejected : ScopedCalls.inlineCallsScoped pgs 64
    (.call "outer" [.var "q"] MapExpr.idM) = none := by decide

theorem nonzero_below_one : 0 < (budget 7 2).error ∧ (budget 7 2).error < 1 := by
  rw [error_sum]
  norm_num [List.range_succ, RzTruncationPacket.error]
  constructor
  · positivity
  · nlinarith [Real.pi_lt_four]

#verify_clean inner_link
#verify_clean outer_link
#verify_clean pins
#verify_clean admission
#verify_clean error_sum
#verify_clean correct
#verify_clean missing_argument_rejected
#verify_clean nonzero_below_one

end FormalRV.Audit.CompilationApproximation_2026_09_05.NestedRzProduction
