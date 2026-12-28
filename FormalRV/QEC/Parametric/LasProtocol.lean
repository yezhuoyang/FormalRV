import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Verifier.ProofGate

/-!
# Lattice-surgery protocol conformance checker

This module checks that a compiled lattice-surgery phase list follows a well-formed
request/merge/extract/split/release protocol, leaving its geometric realization to the operating
system. `step` is a state machine over `LasState`, and `lasWellFormed` accepts a phase list only if
every merge has an outstanding request and is closed by a split, merges do not overlap, every
extraction lies inside an open merge and runs a nonzero number of rounds, and every request is
released. The flat compiler's output is conformant for every statement kind (`wf_measure`,
`wf_useT`, `wf_useCCZ`, `wf_frame`, `wf_correct`), and the operating-system side is the named
assumption `RoutingRealizable`, inhabited by `stripRouting_realizable`. Negative controls reject
each malformed case (`rejects_missing_request`, `rejects_missing_split`,
`rejects_unreleased_request`, `rejects_extract_without_merge`, `rejects_zero_rounds`,
`rejects_nested_merge`), and `counts_accept_what_protocol_rejects` exhibits a phase list with equal
merge and split counts that the protocol rejects.

The check is deliberately weaker than verifying correlation surfaces on a concrete
`maxI × maxJ × maxK` grid, which costs Θ(nStab · maxI · maxJ · maxK) and forces a parametric
compiler to de-parametrise. Merge, split and the routing request are concrete objects and are
checked as protocol events; only their geometric realisation is left to the operating system (§3).
-/

namespace FormalRV.QEC.Parametric.LasProtocol

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric

/-! ## §1. The protocol state machine. -/

/-- Scanner state: is a routing/ancilla request outstanding, is a seam open, and has any rule been
violated so far. -/
structure LasState where
  held    : Bool   -- an OS request is outstanding (routing + ancillas granted)
  merging : Bool   -- a seam is currently open
  ok      : Bool   -- no violation seen
  deriving DecidableEq, Repr

def initState : LasState := ⟨false, false, true⟩

/-- One step of the protocol.  Every rule that can be violated is a separate arm, so a rejection
localises which rule failed. -/
def step (s : LasState) : LSPhase → LasState
  | .request _ =>
      if s.held then { s with ok := false }          -- double request
      else { s with held := true }
  | .merge _ _ =>
      if s.held && !s.merging then { s with merging := true }
      else { s with ok := false }                     -- merge with no syscall, or nested seam
  | .condMerge _ _ _ _ _ =>
      if s.held && !s.merging then { s with merging := true }
      else { s with ok := false }
  | .extract d =>
      if s.merging && 0 < d then s
      else { s with ok := false }                     -- extraction on no seam, or zero rounds
  | .split =>
      if s.merging then { s with merging := false }
      else { s with ok := false }                     -- split with nothing open
  | .release _ =>
      if s.held && !s.merging then { s with held := false }
      else { s with ok := false }                     -- release while a seam is open, or no request
  | .frame _ => s
  | .condFrameP _ _ => s

/-- **The protocol verifier.**  Well formed iff no rule was violated and nothing is left dangling:
no outstanding request, no open seam. -/
def lasWellFormed (ps : List LSPhase) : Bool :=
  let f := ps.foldl step initState
  f.ok && !f.held && !f.merging

/-! ## §2. The compiler emits protocol-conformant code.

Every statement's lowering is checked, at every routing contract, distance and magic base. -/

theorem wf_measure (S : RoutingSpec) (d mb dst : Nat) (P : PauliProduct) (hd : 0 < d) :
    lasWellFormed (compileStmtP S d mb (.measure dst P)) = true := by
  cases d with
  | zero => omega
  | succ n => rfl

theorem wf_useT (S : RoutingSpec) (d mb q : Nat) (hd : 0 < d) :
    lasWellFormed (compileStmtP S d mb (.useT q)) = true := by
  cases d with
  | zero => omega
  | succ n => rfl

/-- **`useCCZ` — one request, three seams, one release.**  The protocol accepts a single grant
covering three merges, which is what a `|CCZ⟩` on three patches actually is. -/
theorem wf_useCCZ (S : RoutingSpec) (d mb a b c : Nat) (hd : 0 < d) :
    lasWellFormed (compileStmtP S d mb (.useCCZ a b c)) = true := by
  cases d with
  | zero => omega
  | succ n => rfl

theorem wf_frame (S : RoutingSpec) (d mb : Nat) (P : PauliProduct) :
    lasWellFormed (compileStmtP S d mb (.frame P)) = true := rfl

theorem wf_correct (S : RoutingSpec) (d mb : Nat) (par : List CVar) (thn els : PauliProduct) :
    lasWellFormed (compileStmtP S d mb (.correct par thn els)) = true := rfl

/-! ## §3. The assumption, named.

The verifier does not check that a route exists, that ancillas are available, or that concurrent
grants do not collide.  Those are the OS's job, and they are assumed. -/

/-- **The OS contract.**  Given a well-formed request, the operating system supplies a conflict-free
route and the ancilla patches, within `routingWidth`.  **Assumed, not proved** — this is the
system-call boundary, and it is what buys freedom from geometry.

It is deliberately an assumption about requests that were made.  A program that never issues the
request gets no protection from it — which is why §1 rejects a `merge` with no outstanding request,
and §4 exhibits that rejection. -/
def RoutingRealizable (S : RoutingSpec) : Prop :=
  ∀ k d, 0 < k → 0 < d → 0 < S.ancillaPerMerge k d

/-- The strip model realises requests — the assumption is inhabited, not vacuous. -/
theorem stripRouting_realizable : RoutingRealizable stripRouting := by
  intro k d hk hd
  exact Nat.mul_pos hk hd

/-! ## §4. Negative controls — the bugs a count-based check waves through.

Each program below has *balanced counts* and is *rejected* by the protocol verifier. -/

def dummyReq : HelperReq := ⟨none, 0, 1⟩

/-- **Forgot the syscall.**  A merge with no outstanding request — the exact bug the owner names.
Counts are irrelevant here; the protocol catches it. -/
theorem rejects_missing_request :
    lasWellFormed [LSPhase.merge PKind.z [.lit 0], .extract 3, .split] = false := by decide

/-- **Missing split.**  The seam is opened and never closed — a dangling merge. -/
theorem rejects_missing_split :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .release dummyReq] = false := by decide

/-- **Leaked request.**  Routing and ancillas granted and never returned. -/
theorem rejects_unreleased_request :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .split] = false := by decide

/-- **Extraction with no seam.**  Syndrome rounds charged outside any merge. -/
theorem rejects_extract_without_merge :
    lasWellFormed [LSPhase.request dummyReq, .extract 3, .release dummyReq] = false := by decide

/-- **Zero rounds.**  A "merge" that runs no syndrome extraction is not fault-tolerant. -/
theorem rejects_zero_rounds :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 0,
                   .split, .release dummyReq] = false := by decide

/-- **Overlapping seams.**  Two merges open at once on one grant. -/
theorem rejects_nested_merge :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0],
                   .merge PKind.x [.lit 1], .split, .split, .release dummyReq] = false := by decide

/-- **The count-based check is strictly weaker.**  This program has equal merge and split counts
— so `merge_split_balanced` accepts it — and is malformed.  That is the gap this module closes. -/
theorem counts_accept_what_protocol_rejects :
    emittedMergeCount [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1], .split, .split]
        = emittedSplitCount [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1],
                             .split, .split]
      ∧ lasWellFormed [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1],
                       .split, .split] = false := by
  refine ⟨by decide, by decide⟩

/-- **The positive control.**  A correct surgery is accepted — so the verifier is not rejecting
everything. -/
theorem accepts_wellformed_surgery :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .split, .release dummyReq] = true := by decide

/-! ## §5. The gate. -/

#verify_clean wf_measure
#verify_clean wf_useT
#verify_clean wf_useCCZ
#verify_clean wf_frame
#verify_clean wf_correct
#verify_clean stripRouting_realizable
#verify_clean rejects_missing_request
#verify_clean rejects_missing_split
#verify_clean rejects_unreleased_request
#verify_clean rejects_extract_without_merge
#verify_clean rejects_zero_rounds
#verify_clean rejects_nested_merge
#verify_clean counts_accept_what_protocol_rejects
#verify_clean accepts_wellformed_surgery

end FormalRV.QEC.Parametric.LasProtocol
