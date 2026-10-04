import FormalRV.Compile.Lowering.Loops.CompiledLoopSyntax
import FormalRV.Examples.CompilerExport.LoopGapFixture

/-! Uniform replay of the actual LoopGap preparation loop. The two parameter-choice arms
reserve separate logical slots, although only one arm prepares an active port on each trip. -/
namespace FormalRV.CompilerExportTests.ConstructedPreparationLoop

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def cfg : LocalLowering.Config := { code := LoopGapFixture.target.codes[0] }
def environment (n : Nat) : TranslationValidation.Environment := { vars := [("n", n)] }
def body := match LoopGapFixture.source.progBody with
  | some (.app (.forRange _ _ _ inside) _) => inside
  | _ => .nop

def position : LocalLowering.State := { bindings.next := .mul (.var "i") (.lit 2) }
def start := CompiledLoopIterations.entry [] body {} position
def attempt := RecursiveChoice.lower cfg start 0 body

theorem accepted : attempt.toOption.isSome = true := by decide +kernel

def result := attempt.toOption.get accepted

theorem lowered : RecursiveChoice.lower cfg start 0 body = .ok result := rfl

def bodyEnv (n i : Nat) := CompiledLoopIterations.environment (environment n) "i" 0 i

def bodyCtx (n i : Nat) := CheckedExecution.sourceContext (bodyEnv n i)

theorem initial (n : Nat) : HierarchicalLowering.SparseInvariant cfg (bodyEnv n 0)
    (bodyCtx n 0) start ({} : Cursor) := by
  refine ⟨Nat.le_refl 0, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name; exact SourceScope.scalar_lookup _ _
  · intro wire; rfl
  · intro pair member; change pair ∈ ([] : List TargetExecution.Pair) at member; simp at member
  · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment, environment,
      EnvironmentTransport.bind] at member
  · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment, environment,
      EnvironmentTransport.bind] at member
  · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment, environment,
      EnvironmentTransport.bind] at member
  · intro serial equal
    have size := congrArg String.length equal
    simp [cfg, String.length_append] at size
    change 15 + serial.repr.length = 14 at size
    omega

theorem conditions (n i : Nat) : result.output.Conditions cfg (bodyEnv n i)
    LoopGapFixture.target.mergedDecls := by
  constructor <;> intro item member <;> obtain rfl := List.mem_singleton.mp member <;> trivial

theorem room (n i : Nat) : ReservationTraversal.Ordered
    (LocalLowering.bases (bodyEnv n i) result.after)
    (LocalLowering.bases (bodyEnv n (i + 1)) start) := by
  change 0 ≤ 0 ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ (0 + i) * 2 + 1 + 1 ≤ (0 + (i + 1)) * 2
  omega

theorem fresh (n i : Nat) : ChoiceSpine.Fresh (bodyEnv n i) := by
  intro serial
  have different (stem : String) (long : 1 < stem.length) (name : String)
      (short : name.length = 1) : stem ++ toString serial ≠ name := by
    intro equal
    have size := congrArg String.length equal
    simp only [String.length_append, short] at size
    omega
  have yi := different "rv_g" (by decide +kernel) "i" rfl
  have yn := different "rv_g" (by decide +kernel) "n" rfl
  have ni := different "rv_e" (by decide +kernel) "i" rfl
  have nn := different "rv_e" (by decide +kernel) "n" rfl
  change ChoiceSpine.yesName serial ≠ "i" at yi
  change ChoiceSpine.yesName serial ≠ "n" at yn
  change ChoiceSpine.noName serial ≠ "i" at ni
  change ChoiceSpine.noName serial ≠ "n" at nn
  change ([("i", 0 + i), ("n", n)].lookup (ChoiceSpine.yesName serial)).getD 0 = 0 ∧
    ([("i", 0 + i), ("n", n)].lookup (ChoiceSpine.noName serial)).getD 0 = 0
  simp [List.lookup, beq_eq_false_iff_ne.mpr yi, beq_eq_false_iff_ne.mpr yn,
    beq_eq_false_iff_ne.mpr ni, beq_eq_false_iff_ne.mpr nn]

/-- Both allocation branches are accounted for at every trip count, including zero. -/
theorem constructed (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code LoopGapFixture.target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 0) (.var "n") body))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 0) (.var "n") result.output))
      outputs ∧ ∀ c ∈ outputs,
        HierarchicalLowering.SparseInvariant cfg (bodyEnv n n) (bodyCtx n n) start c := by
  have proof := CompiledLoopSyntax.correct cfg (environment n) "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] body {} position 0 fuel LoopGapFixture.target.mergedDecls
    result lowered rfl rfl (by decide +kernel) (by decide +kernel)
    (fun i _ ↦ conditions n i) (fun i _ ↦ fresh n i) (fun i _ ↦ room n i) [({} : Cursor)]
    (by simp) (by intro c member; obtain rfl := List.mem_singleton.mp member; exact initial n)
  exact proof

#verify_clean accepted
#verify_clean lowered
#verify_clean initial
#verify_clean conditions
#verify_clean room
#verify_clean fresh
#verify_clean constructed

end FormalRV.CompilerExportTests.ConstructedPreparationLoop