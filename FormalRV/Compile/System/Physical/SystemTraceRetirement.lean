import FormalRV.Compile.System.Physical.SystemReleaseChannels
import FormalRV.QParamSpecSys.SSA.LifetimeRetirement

/-!
Connect explicit lifetime retirement to quantum partial-trace composition. The caller supplies
the already proved local quantum interpretation of each suffix instruction. Lifetime execution
and historical SSA derive that the released private name is outside every suffix footprint.
The quantum conclusion holds for all input matrices, including correlations with the released
port. This does not erase allocation/resource events or assign identity semantics to release.
-/

namespace FormalRV.Compile.SystemTraceRetirement

open ObservedPreparationExecution PreparationExecution SystemReleaseChannels
open FormalRV.System.SysProg FormalRV.QParamSpecSys

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A suffix of local contracts admits one partial-trace proof by induction on its structure. -/
theorem trace_local {Instruction : Type*} (ops : List Instruction) (n : Nat)
    (ambient : Instruction → Kraus (P × Fin n) (P × Fin n))
    (retained : Instruction → Kraus P P)
    (separated : ∀ op ∈ ops, ambient op = spectator (retained op) n)
    (ρ : Matrix (P × Fin n) (P × Fin n) ℂ) :
    partialTrace (ops.foldl (fun state op ↦ (ambient op).run state) ρ) =
      ops.foldl (fun state op ↦ (retained op).run state) (partialTrace ρ) := by
  induction ops generalizing ρ with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    rw [ih (fun item member ↦ separated item (by simp [member]))]
    rw [separated op (by simp), release_after_gadget]

/-- The actual ownership and SSA run discharge future footprint separation for a private port. -/
theorem retired_trace {timing : SysParams} {env : String → Nat}
    {initial final : Lifetimes.Ledger} {front tail : List SysOp} {release : SysOp}
    {key : Lifetimes.Key}
    (ran : Lifetimes.run timing env (front ++ release :: tail) initial = some final)
    (ssa : WholeTraceSSA.check env (front ++ release :: tail) = true)
    (privateName : key ∉ PoolRealization.liveKeys initial)
    (returned : key ∈ Lifetimes.releasedKeys env release) (n : Nat)
    (ambient : SysOp → Kraus (P × Fin n) (P × Fin n)) (retained : SysOp → Kraus P P)
    (localContracts : ∀ op ∈ tail, key ∉ LifetimeFrame.touched env op →
      ambient op = spectator (retained op) n)
    (ρ : Matrix (P × Fin n) (P × Fin n) ℂ) :
    key ∉ PoolRealization.liveKeys final ∧
      partialTrace (tail.foldl (fun state op ↦ (ambient op).run state) ρ) =
        tail.foldl (fun state op ↦ (retained op).run state) (partialTrace ρ) := by
  obtain ⟨outside, absent⟩ := LifetimeRetirement.released_private ran ssa privateName returned
  exact ⟨absent, trace_local tail n ambient retained
    (fun op member ↦ localContracts op member (outside op member)) ρ⟩

#verify_clean trace_local
#verify_clean retired_trace

end FormalRV.Compile.SystemTraceRetirement
