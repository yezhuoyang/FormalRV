import FormalRV.Compile.Extraction.ExtractionSequence
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Reuse canonical local SSA composition for extraction regions whose independent decoders
may move through the schedule. The source-linked coverage check proves that regrouping changes
only order, never allocation, workspace or classical identities. This does not invent freshness
premises: local history proofs and disjoint frames are explicit obligations of the allocator.
-/
namespace FormalRV.Compile.ExtractionSequenceSSA
open FormalRV.Compile.ExtractionSequence FormalRV.QParamSpecSys
open FormalRV.System.SysProg
open FormalRV.QParamQEC.Syntax (File CodeBlock)

theorem regrouped {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : ExtractionSequence.check source code timing env parts ops = true) :
    (parts.flatMap Region.ops).Perm ops := by
  obtain ⟨_, _, dataExact, decodersExact, _, _⟩ := checked_coverage accepted
  have grouped : (parts.flatMap Region.ops).Perm
      (parts.flatMap Region.dataOps ++ parts.map Region.decoder) := by
    simpa only [← List.map_eq_flatMap, Region.ops] using
      (List.flatMap_append_perm parts Region.dataOps (fun part ↦ [part.decoder])).symm
  apply grouped.trans
  rw [← dataExact, ← decodersExact]
  exact List.perm_append_comm.trans (List.filter_append_perm isDecoder ops)

/-- Global SSA follows from local proofs and disjoint identity frames without another
whole-trace uniqueness search. Actual scheduling may interleave the decoder jobs. -/
theorem checked {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : ExtractionSequence.check source code timing env parts ops = true)
    (locals : ∀ part ∈ parts, WholeTraceSSA.check env part.ops = true)
    (apart : parts.Pairwise (fun left right ↦
      List.Disjoint (WholeTraceSSA.identities env left.ops)
        (WholeTraceSSA.identities env right.ops))) :
    WholeTraceSSA.check env ops = true :=
  WholeTraceSSA.reordered_checked (regrouped accepted)
    (WholeTraceSSA.flatMap_checked locals apart)

#verify_clean regrouped
#verify_clean checked
end FormalRV.Compile.ExtractionSequenceSSA
