import FormalRV.QParamSpecPPM.ScopedGuardedLoops
import FormalRV.QParamSpecPPM.GuardedSpecTransport
import FormalRV.QParamSpecPPM.RzTruncationPacket
import FormalRV.QParamSpecPPM.MeasurementCapsule

/-! Regression for the shared guarded compiler contract, including an actual parametric
compiler/policy/scoper path with nonzero error. This is a contract regression, not a Shor
program certificate. Repeated read-only use is admitted; overwriting the guard is rejected. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedGuardedPacket
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open scoped Matrix.Norms.L2Operator

theorem repeated_read_allowed {dim r : Nat} {C : BaseCom dim} (h : ReadOnly r C) :
    ReadOnly r (Com.meas r C Com.cskip) := ⟨h, trivial⟩

theorem guard_read_is_not_fresh (dim r : Nat) (C : BaseCom dim) :
    ¬ ComFresh r (Com.meas r C Com.cskip) := by simp [ComFresh]

theorem guard_write_rejected (dim r : Nat) :
    ¬ ReadOnly r (Com.embedU (BaseUCom.X r) : BaseCom dim) := by
  simp [ReadOnly, BaseUCom.X, BaseUCom.is_fresh]

theorem guard_measurement_write_rejected (dim q r : Nat) :
    ¬ ReadOnly r (MeasurementCapsule.command dim q r) := by
  simp [MeasurementCapsule.command, ReadOnly, BaseUCom.X, BaseUCom.is_fresh]

def source : Circ := .forRange "i" (.lit 0) (.var "n")
  (.cif (.var "c") (.Rz (.var "q") (.var "k")))
def raw : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def body : QParamPPMAST := .cond ⟨.var "c", .c⟩ .nop
def target : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") body
def env (q c n k : Nat) : VarEnv := [("q", q), ("c", c), ("n", n), ("k", k)]
def start : Cursor := ⟨.lit 0, []⟩
def inside : Cursor := ⟨.add (.lit 0) (.mul (.sub (.var "i") (.lit 0))
  (recordPitch "i" (.var "n") (mWidth body))), []⟩
def finish : Cursor := ⟨.add (.lit 0) (.mul (.sub (.var "n") (.lit 0))
  (recordPitch "i" (.var "n") (mWidth body))), []⟩

theorem compilation : Circ.toQParamPPMAST source = some raw := by decide
theorem resolution : Synthesis.resolve Synthesis.truncate raw = some target := by decide
theorem scoping : ScopedCalls.inlineCallsScoped [] 3 target = some (target, .lit 0) := by decide

noncomputable def actualStep (dim c : Nat) : BaseCom dim := Com.meas c Com.cskip Com.cskip
noncomputable def idealStep (dim q c k : Nat) : BaseCom dim :=
  Com.meas c (RzTruncationPacket.sourceCommand dim q k) Com.cskip
noncomputable def junkStep (dim c : Nat) : DensityMat dim → DensityMat dim := conditionalJ c id
noncomputable def actual (dim c n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C _ ↦ Com.useq C (actualStep dim c)) Com.cskip
noncomputable def ideal (dim q c n k : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C _ ↦ Com.useq C (idealStep dim q c k)) Com.cskip
noncomputable def actualAmp (dim c : Nat) : ℝ := ExactChannelBounds.factor (actualStep dim c)
noncomputable def idealAmp (dim q c k : Nat) : ℝ :=
  2 * ExactChannelBounds.factor (idealStep dim q c k)
noncomputable def error (dim q c n k : Nat) : ℝ :=
  errorFoldL (fun _ ↦ RzTruncationPacket.error k) (fun _ ↦ idealAmp dim q c k)
    (fun _ ↦ actualAmp dim c) (List.range n) 0 1

theorem idealStep_readOnly (dim q c k : Nat) (hcq : c ≠ q) :
    ReadOnly c (idealStep dim q c k) := by
  exact ⟨hcq, trivial⟩

/-- No child packet or target quantum lemma is a caller premise. The shared local Rz rule,
retained-control rule, and preserved-loop rule construct the complete packet internally. -/
theorem packet (gs : GadgetEnv) (dim q c n k D M cursor : Nat) (ab mb ma : GExpr)
    (hq : q < D) (hc : c < D) (hcq : c ≠ q)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs 3 ⟨ab, mb, ma, .lit 0⟩ start finish [] dim (env q c n k) 0 D M cursor cursor
      ((List.range n).flatMap (fun _ ↦ [c])) source target
      (actual dim c n) (ideal dim q c n k) (junkFoldL (fun _ ↦ junkStep dim c) (List.range n) id)
      (error dim q c n k) (ampFoldL (fun _ ↦ actualAmp dim c) (List.range n) 1)
      (ampFoldL (fun _ ↦ idealAmp dim q c k) (List.range n) 1)
      (ampFoldL (fun _ ↦ (2 : ℝ)) (List.range n) 1) := by
  have h := Packet.forRange (gs := gs) (sf := 2) (cfg := ⟨ab, mb, ma, .lit 0⟩)
    (s0 := start) (ae := []) (dim := dim) (env := env q c n k) (off := 0)
    (D := D) (M := M) (body := .cif (.var "c") (.Rz (.var "q") (.var "k"))) (target := body)
    "i" (.lit 0) (.var "n") inside (.cif (.var "c") .skip) cursor 0
    (fun _ ↦ [c]) (fun _ ↦ actualStep dim c) (fun _ ↦ idealStep dim q c k)
    (fun _ ↦ junkStep dim c) (fun _ ↦ RzTruncationPacket.error k)
    (fun _ ↦ actualAmp dim c) (fun _ ↦ idealAmp dim q c k) (fun _ ↦ 2)
    (by decide) rfl hD (by simpa [env, nexpr_eval] using hcursor) hM ?_ ?_
  · simpa only [env, nexpr_eval, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] using h
  · intro i _
    have hp := ScopedGuardedPacket.of_plain
      (RzTruncationPacket.packet gs 0 ⟨ab, mb, ma, .lit 0⟩ inside [] dim
        (("i", i) :: env q c n k) D M cursor (.var "q") (.var "k")
        (by simpa [env, nexpr_eval] using hq) hD hcursor hM)
    have hh := hp.cif (.var "c") (by simpa [env, nexpr_eval] using hc)
      (by simpa [ReadOnly, RzTruncationPacket.sourceCommand, BaseUCom.Rz, BaseUCom.is_fresh,
        env, nexpr_eval] using hcq)
    simpa [body, start, inside, env, nexpr_eval, actualStep, idealStep, junkStep,
      actualAmp, idealAmp, one_add_one_eq_two] using hh
  · intro i j _ _ w hw
    have hwc : w = c := by simpa using hw
    subst w
    exact idealStep_readOnly dim q c k hcq

/-- A positive compilation-error budget survives a taken conditional, with no zero-error
specialization hidden in the regression. This instance has different data/control wires. -/
theorem one_iteration_error (dim q c k : Nat) :
    error dim q c 1 k = RzTruncationPacket.error k := by
  simp [error, errorFoldL, List.range_succ]

theorem nonzero_budget (k : Nat) : 0 < error 4 0 1 1 k := by
  rw [one_iteration_error]
  exact RzTruncationPacket.error_pos k

theorem nontrivial_budget : error 4 0 1 1 6 < 1 := by
  rw [one_iteration_error]
  norm_num [RzTruncationPacket.error]
  linarith [Real.pi_lt_four]

/-- End-to-end source-spec reuse for this parametric compiler regression. The source proof
is the only algorithmic semantic premise; the complete target packet is constructed above. -/
theorem transfer (dim q c n k D M cursor : Nat) (ab mb ma : GExpr)
    (hq : q < D) (hc : c < D) (hcq : c ≠ q)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim)
    (de : FormalRV.QParamSpec.QParamSpec.DefEnv) (fuel : Nat)
    (ctx : FormalRV.QParamSpec.QParamSpec.Ctx)
    (sourceSpec : FormalRV.QParamSpec.QParamSpec.SpecBlock)
    (compiler : Option FormalRV.QParamSpec.QParamSpec.SExpr)
    (continuity : FormalRV.QParamSpec.QParamSpec.SExpr)
    (sourceProof : SpecErrorResolved.approxSpecTriple sourceSpec de fuel ctx dim
      (ideal dim q c n k))
    (inputs : GuardedSpecTransport.Inputs de fuel ctx dim sourceSpec compiler continuity D
      ((List.range n).flatMap (fun _ ↦ [c])) (RegionComposition.pool M cursor cursor)
      (error dim q c n k) (ampFoldL (fun _ ↦ (2 : ℝ)) (List.range n) 1)) :
    ∃ compiled : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate [] 3 [] dim ab mb ma (env q c n k) raw =
        some compiled ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity sourceSpec)
        de fuel ctx dim compiled := by
  obtain ⟨_, _, compiled, ht, hs⟩ := GuardedSpecTransport.compiled_spec_resolved de fuel ctx
    sourceSpec compiler continuity Synthesis.truncate [] [] 3 (.lit 0) compilation rfl resolution
    scoping (packet [] dim q c n k D M cursor ab mb ma hq hc hcq hD hcursor hM) sourceProof inputs
  exact ⟨compiled, ht, hs⟩

theorem nonvacuous_bounds :
    0 < 2 ∧ 1 < 2 ∧ (1 : Nat) ≠ 0 ∧ 2 ≤ 2 ∧ 2 ≤ 3 ∧ 3 < 4 := by decide

#verify_clean repeated_read_allowed
#verify_clean guard_read_is_not_fresh
#verify_clean guard_write_rejected
#verify_clean guard_measurement_write_rejected
#verify_clean compilation
#verify_clean resolution
#verify_clean scoping
#verify_clean idealStep_readOnly
#verify_clean packet
#verify_clean one_iteration_error
#verify_clean nonzero_budget
#verify_clean nontrivial_budget
#verify_clean transfer
#verify_clean nonvacuous_bounds

end FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedCompilation
