import FormalRV.Compile.Extraction.SignedExtraction
import FormalRV.Compile.Extraction.ExtractionStorage

/-! Compose locally certified extraction/decode regions of one data block.
The candidate builder is untrusted: acceptance checks the complete source spine and complete
output trace independently. Extracted quantum operations follow source order, while independent
decoder jobs may be delayed or overlap. Every decoder waits for its own extraction. Quantum meaning
uses the existing signed-check instrument; resource, protocol and global SSA admission must
still be certified on this same trace. Calls, loops and guards in the source are not erased.
-/
namespace FormalRV.Compile.ExtractionSequence
open FormalRV.System.SysProg FormalRV.QParamQEC.Syntax
open FormalRV.QParamSpecSys FormalRV.Framework.PauliSem
open SystemSurgery SystemSurgeryQuantum

structure Region where
  request : DirectExtraction.Request
  dataOps : List SysOp
  decoder : SysOp

def Region.ops (region : Region) : List SysOp := region.dataOps ++ [region.decoder]

def localSource (source : File) (request : DirectExtraction.Request) : File :=
  { source with body := (.seq
      (.stmt (.extract request.rounds (some request.site)))
      (.stmt (.decode request.decodeRounds (some (.cSyn, request.decodeBand))))) }

theorem read_local (source : File) (request : DirectExtraction.Request) :
    DirectExtraction.read (localSource source request) = some request := rfl

def requests : List Prog → Option (List DirectExtraction.Request)
  | [] => some []
  | .stmt (.extract rounds (some site)) ::
      .stmt (.decode decodeRounds (some (.cSyn, band))) :: rest => do
      return ⟨rounds, site, decodeRounds, band⟩ :: (← requests rest)
  | _ => none

def isDecoder (op : SysOp) : Bool :=
  match op.kind with | .decodeSyndrome _ => true | _ => false

def belongs (env : String → Nat) (request : DirectExtraction.Request) (op : SysOp) : Bool :=
  match request.site.eanc with
  | none => false
  | some band => (Lifetimes.keysOf env 1 op.qubits).any (fun key ↦
      key.1 == .anc && band.lo.eval env ≤ key.2 && key.2 < band.hi.eval env)

-- Assign candidates by source scratch and syndrome bands, without trusting this assignment.
def infer (source : File) (env : String → Nat) (ops : List SysOp) : Option (List Region) := do
  (← requests source.body.spine).mapM fun request ↦ do
    let [decoder] := ops.filter (DirectExtraction.decoderMatches env request) | none
    return ⟨request, ops.filter (fun op ↦ !isDecoder op && belongs env request op), decoder⟩

def localCheck (source : File) (code : CodeBlock) (timing : SysParams)
    (env : String → Nat) (region : Region) : Bool :=
  SignedExtraction.check (localSource source region.request) code timing env
      region.dataOps region.decoder region.ops &&
    ExtractionStorage.check code env region.request region.ops

def completion (timing : SysParams) (env : String → Nat) : List SysOp → Nat
  | [] => 0
  | op :: ops => max (op.startAt.toNs env + opHoldNsAt timing env op.kind)
      (completion timing env ops)

def barriers (timing : SysParams) (env : String → Nat) : Nat → List Region → Bool
  | _, [] => true
  | earliest, region :: rest =>
      region.dataOps.all (fun op ↦ decide (earliest ≤ op.startAt.toNs env)) &&
        barriers timing env (max earliest (completion timing env region.dataOps)) rest

def check (source : File) (code : CodeBlock) (timing : SysParams) (env : String → Nat)
    (parts : List Region) (ops : List SysOp) : Bool :=
  !parts.isEmpty &&
    decide (source.body.spine = parts.flatMap (fun part ↦ part.request.instructions)) &&
    decide (ops.filter (fun op ↦ !isDecoder op) = parts.flatMap Region.dataOps) &&
    decide (ops.filter isDecoder = parts.map Region.decoder) &&
    parts.all (localCheck source code timing env) && barriers timing env 0 parts

theorem checked_coverage {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    parts ≠ [] ∧ source.body.spine = parts.flatMap (fun part ↦ part.request.instructions) ∧
      ops.filter (fun op ↦ !isDecoder op) = parts.flatMap Region.dataOps ∧
      ops.filter isDecoder = parts.map Region.decoder ∧
      (∀ part ∈ parts, localCheck source code timing env part = true) ∧
      barriers timing env 0 parts = true := by
  simpa only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, and_assoc] using accepted

def Recognized (code : CodeBlock) (env : String → Nat) (part : Region)
    (checks : List Check) : Prop :=
  decodeChecks env (part.request.rounds.eval env * code.stabs.length)
      (ScheduledExtraction.executionOrder env part.dataOps) = some checks ∧
    List.Forall₂ (fun c p ↦ c.observable code.n SignedExtraction.layout false = some p ∧
      (p.phase = .plus ∨ p.phase = .minus)) checks
      (SignedExtraction.expected code (part.request.rounds.eval env))

theorem local_recognized {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {part : Region}
    (accepted : localCheck source code timing env part = true) :
    ∃ checks, Recognized code env part checks := by
  simp only [localCheck, Bool.and_eq_true] at accepted
  have quantum := accepted.1
  obtain ⟨request, checks, read, _, _, _, parsed, equal⟩ := SignedExtraction.checked quantum
  rw [read_local] at read
  cases Option.some.inj read
  exact ⟨checks, parsed, SignedExtraction.aligned code checks _ equal⟩

theorem recognized_parts {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region}
    (accepted : ∀ part ∈ parts, localCheck source code timing env part = true) :
    ∃ chunks, List.Forall₂ (Recognized code env) parts chunks := by
  induction parts with
  | nil => exact ⟨[], .nil⟩
  | cons part parts ih =>
      obtain ⟨checks, head⟩ := local_recognized (accepted part (by simp))
      obtain ⟨chunks, tail⟩ := ih (fun part hp ↦ accepted part (by simp [hp]))
      exact ⟨checks :: chunks, .cons head tail⟩

theorem recognized_flatten {code : CodeBlock} {env : String → Nat}
    {parts : List Region} {chunks : List (List Check)}
    (accepted : List.Forall₂ (Recognized code env) parts chunks) :
    List.Forall₂ (fun c p ↦ c.observable code.n SignedExtraction.layout false = some p ∧
      (p.phase = .plus ∨ p.phase = .minus)) chunks.flatten
      (parts.flatMap (fun part ↦
        SignedExtraction.expected code (part.request.rounds.eval env))) := by
  induction accepted with
  | nil => exact .nil
  | cons head tail ih => exact List.rel_append head.2 ih

/-- Local recognition is reused for any number of regions and varying round counts.
Decoding does not alter the ideal quantum state here; its service and data dependencies
remain explicit in each region and in the separately admitted complete trace. -/
theorem checked_branch {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    source.body.spine = parts.flatMap (fun part ↦ part.request.instructions) ∧
      ops.filter (fun op ↦ !isDecoder op) = parts.flatMap Region.dataOps ∧
      ops.filter isDecoder = parts.map Region.decoder ∧
      ∃ chunks, List.Forall₂ (Recognized code env) parts chunks ∧
        ∀ outcomes : List Bool, outcomes.length = chunks.flatten.length → ∀ ρ : Density code.n,
          checksBranch code.n SignedExtraction.layout false chunks.flatten outcomes ρ =
            some (((parts.flatMap (fun part ↦ SignedExtraction.expected code
              (part.request.rounds.eval env))).zip outcomes).foldl
                (fun state pb ↦ FormalRV.QEC.Semantics.CanonicalSurgery.extractCheck
                  (SignedPauliMatrix.signedMatrix code.n pb.1) state pb.2) ρ) := by
  obtain ⟨_, sourceExact, outputExact, decoderExact, locals, _⟩ := checked_coverage accepted
  obtain ⟨chunks, recognized⟩ := recognized_parts locals
  exact ⟨sourceExact, outputExact, decoderExact, chunks, recognized,
    fun outcomes length ρ ↦ checksBranch_eq _ _ _ _ _ _
      (recognized_flatten recognized) length ρ⟩

/-- The next extraction waits for completion of the previous extraction's physical operations. -/
theorem barriers_next {timing : SysParams} {env : String → Nat} {earliest : Nat}
    {part next : Region} {rest : List Region}
    (accepted : barriers timing env earliest (part :: next :: rest) = true) :
    ∀ op ∈ next.dataOps, completion timing env part.dataOps ≤ op.startAt.toNs env := by
  simp only [barriers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  intro op member
  exact le_trans (le_max_right _ _) (accepted.2.1 op member)

theorem local_decoder_after {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {part : Region}
    (accepted : localCheck source code timing env part = true) :
    ∀ op ∈ part.dataOps, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
      part.decoder.startAt.toNs env := by
  simp only [localCheck, Bool.and_eq_true] at accepted
  have quantum := accepted.1
  simp only [SignedExtraction.check, read_local] at quantum
  split at quantum
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at quantum
    exact quantum.1.1.1.2

theorem local_completes {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {part : Region}
    (accepted : localCheck source code timing env part = true) :
    ∀ op ∈ part.ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
      part.decoder.startAt.toNs env + opHoldNsAt timing env part.decoder.kind := by
  intro op member
  rcases List.mem_append.mp member with member | member
  · exact le_trans (local_decoder_after accepted op member) (Nat.le_add_right _ _)
  · have equal : op = part.decoder := by simpa using member
    subst op
    exact le_rfl

theorem completion_bound (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
      completion timing env ops := by
  induction ops with
  | nil => simp
  | cons first rest ih =>
      intro op member
      rcases List.mem_cons.mp member with rfl | member
      · exact le_max_left _ _
      · exact le_trans (ih op member) (le_max_right _ _)

theorem barriers_floor {timing : SysParams} {env : String → Nat} {earliest : Nat}
    {parts : List Region} (accepted : barriers timing env earliest parts = true) :
    ∀ part ∈ parts, ∀ op ∈ part.dataOps, earliest ≤ op.startAt.toNs env := by
  induction parts generalizing earliest with
  | nil => simp
  | cons part parts ih =>
      simp only [barriers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
      intro other member op present
      rcases List.mem_cons.mp member with rfl | member
      · exact accepted.1 op present
      · exact le_trans (le_max_left _ _) (ih accepted.2 other member op present)

/-- The extraction circuits follow source order for every admitted machine timing.
This strengthens an adjacent-boundary test to every pair of earlier/later regions. -/
theorem checked_order {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    parts.Pairwise (fun earlier later ↦ ∀ op ∈ earlier.dataOps, ∀ next ∈ later.dataOps,
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ next.startAt.toNs env) := by
  have barriers := (checked_coverage accepted).2.2.2.2.2
  clear accepted
  suffices ∀ earliest, ExtractionSequence.barriers timing env earliest parts = true →
      parts.Pairwise (fun earlier later ↦ ∀ op ∈ earlier.dataOps, ∀ next ∈ later.dataOps,
        op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ next.startAt.toNs env) from
    this 0 barriers
  clear barriers
  induction parts with
  | nil => simp
  | cons part parts ih =>
      intro earliest barriers
      simp only [ExtractionSequence.barriers, Bool.and_eq_true] at barriers
      apply List.pairwise_cons.mpr
      constructor
      · intro later member op hop next hnext
        exact le_trans (completion_bound timing env part.dataOps op hop)
          (le_trans (le_max_right _ _) (barriers_floor barriers.2 later member next hnext))
      · exact ih _ barriers.2

theorem checked_storage {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    ∀ part ∈ parts, ExtractionStorage.check code env part.request part.ops = true := by
  intro part member
  have localAccepted := (checked_coverage accepted).2.2.2.2.1 part member
  simp only [localCheck, Bool.and_eq_true] at localAccepted
  exact localAccepted.2

/-- Every emitted decoder has the source's precise rounds and syndrome inputs, and starts
only after completion of every physical operation in its own extraction region. -/
theorem checked_decoders {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    ∀ part ∈ parts, DirectExtraction.decoderMatches env part.request part.decoder = true ∧
      ∀ op ∈ part.dataOps, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
        part.decoder.startAt.toNs env := by
  intro part member
  have localAccepted := (checked_coverage accepted).2.2.2.2.1 part member
  refine ⟨?_, local_decoder_after localAccepted⟩
  simp only [localCheck, Bool.and_eq_true] at localAccepted
  obtain ⟨request, _, read, _, _, decoded, _, _⟩ := SignedExtraction.checked localAccepted.1
  rw [read_local] at read
  cases Option.some.inj read
  exact decoded

/-- The abstract branch outcomes belong to the exact source syndrome range, in order.
The check ancillas also retain their declared source identities; neither list is reconstructed
from the source alone and then assumed to describe the target. -/
theorem checked_addresses {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp}
    (accepted : check source code timing env parts ops = true) :
    ∀ part ∈ parts, ∃ checks,
      decodeChecks env (part.request.rounds.eval env * code.stabs.length)
        (ScheduledExtraction.executionOrder env part.dataOps) = some checks ∧
      checks.map Check.ancilla = ancillaRange
        ((part.request.site.eanc.map (fun band ↦ band.lo.eval env)).getD 0)
        (part.request.rounds.eval env * code.stabs.length) ∧
      checks.map Check.result = recordRange .syndrome (part.request.site.edst.lo.eval env)
        (part.request.rounds.eval env * code.stabs.length) := by
  intro part member
  have localAccepted := (checked_coverage accepted).2.2.2.2.1 part member
  simp only [localCheck, Bool.and_eq_true] at localAccepted
  have quantum := localAccepted.1
  simp only [SignedExtraction.check, read_local] at quantum
  cases parsed : decodeChecks env (part.request.rounds.eval env * code.stabs.length)
      (ScheduledExtraction.executionOrder env part.dataOps) with
  | none => simp [parsed] at quantum
  | some checks =>
      simp only [parsed, Bool.and_eq_true, decide_eq_true_eq] at quantum
      exact ⟨checks, rfl, quantum.1.2, quantum.2⟩

#verify_clean read_local
#verify_clean checked_coverage
#verify_clean local_recognized
#verify_clean recognized_parts
#verify_clean recognized_flatten
#verify_clean checked_branch
#verify_clean barriers_next
#verify_clean local_decoder_after
#verify_clean local_completes
#verify_clean completion_bound
#verify_clean barriers_floor
#verify_clean checked_order
#verify_clean checked_storage
#verify_clean checked_decoders
#verify_clean checked_addresses
end FormalRV.Compile.ExtractionSequence
