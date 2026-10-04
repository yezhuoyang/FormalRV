import FormalRV.Compile.System.Physical.SystemPhysicalArena
import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.Compile.System.Physical.SystemChannelFrameLayout

/-! Connect declaration-derived charts to the strict physical reader and local channel
contracts. A selected contiguous block is checked against the declared identity space.
This does not infer which source region owns the block, or replace lifetime admission. -/
namespace FormalRV.Compile.SystemPhysicalBinding

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys SystemPhysicalArena
open PreparationExecution ObservedPreparationExecution
open scoped Kronecker

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

/-- Successful decoding covers every expanded operand, including count-sized allocations. -/
theorem read_operands (env : String → Nat) (arena : SystemEncoder.Block n) (op : SysOp)
    (action : SystemPhysicalInstrument.Action n)
    (accepted : SystemPhysicalInstrument.read env arena op = some action) :
    let count := match op.kind with
      | .requestAncilla count | .releaseAncilla count => count.eval env
      | _ => 1
    ∃ qs, (Lifetimes.keysOf env count op.qubits).mapM (SystemEncoder.wire arena) = some qs := by
  unfold SystemPhysicalInstrument.read at accepted
  dsimp only at accepted ⊢
  split_ifs at accepted
  all_goals
    obtain ⟨qs, hq, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨qs, hq⟩

/-- No actual accepted operand can address a different namespace or escape the caller arena. -/
theorem read_addresses (c : Certificate space arena) (env : String → Nat) (op : SysOp)
    (action : SystemPhysicalInstrument.Action n)
    (accepted : SystemPhysicalInstrument.read env arena op = some action) :
    let count := match op.kind with
      | .requestAncilla count | .releaseAncilla count => count.eval env
      | _ => 1
    ∃ qs, (Lifetimes.keysOf env count op.qubits).mapM (SystemEncoder.wire arena) = some qs ∧
      (Lifetimes.keysOf env count op.qubits).mapM space.address = some (qs.map c.ports) := by
  obtain ⟨qs, hq⟩ := read_operands env arena op action accepted
  exact ⟨qs, hq, c.reader_addresses _ _ hq⟩

/-- A local replacement contract lifts through the chart constructed from declared bounds. -/
theorem framed_contract (c : Certificate space arena)
    (channel : Kraus (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))))
    (prepared : Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)
    (contract : ∀ σ, channel.run σ = trace σ • prepared)
    (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :
    (SystemChannelFrameLayout.atLayout channel c.chart.index.symm).run ρ =
      (partialTrace (ρ.submatrix c.chart.index c.chart.index) ⊗ₖ prepared).submatrix
        c.chart.index.symm c.chart.index.symm :=
  SystemChannelFrameLayout.replacement channel c.chart.index.symm prepared contract ρ

#verify_clean read_operands
#verify_clean read_addresses
#verify_clean framed_contract

end FormalRV.Compile.SystemPhysicalBinding
