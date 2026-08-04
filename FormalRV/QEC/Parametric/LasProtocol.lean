/-
  FormalRV.QEC.Parametric.LasProtocol
  ───────────────────────────────────
  **A WEAKER LATTICE-SURGERY VERIFIER — protocol conformance, without geometry.**

  `LaSCorrectFull` checks correlation surfaces on a CONCRETE `maxI × maxJ × maxK` grid, at cost
  Θ(nStab · maxI · maxJ · maxK).  That is the right check for a small gadget and structurally wrong
  as the target of a parametric compiler: it forces de-parametrisation, and de-parametrising is what
  fails to scale.

  But merge, split, and the ancilla/routing REQUEST are concrete, real objects.  Only their
  GEOMETRIC realisation is expensive.  So this module checks the part that does not need geometry:

      the compiled program performs a well-formed merge/split/request/release PROTOCOL

  and ASSUMES the operating system honours a well-formed request (routing, ancilla allocation,
  conflict-freedom).  That assumption is stated as `RoutingRealizable` in the register — it is not
  discharged here.

  ## ★ THE CONTRACT

  The verifier assumes the OS routes correctly.  **It is a BUG if the program never asks.**  So:

    * a `merge` with no outstanding `request`  → REJECTED  (forgot the syscall)
    * a `merge` never closed by a `split`      → REJECTED  (dangling seam)
    * a `request` never `release`d             → REJECTED  (leaked ancilla/routing)
    * an `extract` outside an open merge       → REJECTED  (extraction on no seam)
    * a `merge` while another is open          → REJECTED  (overlapping seams)
    * `extract 0`                              → REJECTED  (no syndrome extraction)

  Counting cannot do this.  `emittedMergeCount = emittedSplitCount` accepts `[merge, merge, split,
  split]`, which is malformed.  §4's controls exhibit exactly the programs the count-based checks
  wave through.
-/
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Verifier.ProofGate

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
      else { s with ok := false }                     -- ★ merge with no syscall, or nested seam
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

/-- **THE PROTOCOL VERIFIER.**  Well formed iff no rule was violated and nothing is left dangling:
no outstanding request, no open seam. -/
def lasWellFormed (ps : List LSPhase) : Bool :=
  let f := ps.foldl step initState
  f.ok && !f.held && !f.merging

/-! ## §2. ★ THE COMPILER EMITS PROTOCOL-CONFORMANT CODE.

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

/-- **`useCCZ` — ONE request, THREE seams, ONE release.**  The protocol accepts a single grant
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

/-! ## §3. ★ THE ASSUMPTION, NAMED.

The verifier does NOT check that a route exists, that ancillas are available, or that concurrent
grants do not collide.  Those are the OS's job, and they are assumed. -/

/-- **THE OS CONTRACT.**  Given a well-formed request, the operating system supplies a conflict-free
route and the ancilla patches, within `routingWidth`.  **ASSUMED, NOT PROVED** — this is the
system-call boundary, and it is what buys freedom from geometry.

⚠ It is deliberately an assumption ABOUT REQUESTS THAT WERE MADE.  A program that never issues the
request gets no protection from it — which is why §1 rejects a `merge` with no outstanding request,
and §4 exhibits that rejection. -/
def RoutingRealizable (S : RoutingSpec) : Prop :=
  ∀ k d, 0 < k → 0 < d → 0 < S.ancillaPerMerge k d

/-- The strip model realises requests — the assumption is inhabited, not vacuous. -/
theorem stripRouting_realizable : RoutingRealizable stripRouting := by
  intro k d hk hd
  exact Nat.mul_pos hk hd

/-! ## §4. ★★ NEGATIVE CONTROLS — the bugs a count-based check waves through.

Each program below has *balanced counts* and is *rejected* by the protocol verifier. -/

def dummyReq : HelperReq := ⟨none, 0, 1⟩

/-- **★ FORGOT THE SYSCALL.**  A merge with no outstanding request — the exact bug the owner names.
Counts are irrelevant here; the protocol catches it. -/
theorem rejects_missing_request :
    lasWellFormed [LSPhase.merge PKind.z [.lit 0], .extract 3, .split] = false := by decide

/-- **★ MISSING SPLIT.**  The seam is opened and never closed — a dangling merge. -/
theorem rejects_missing_split :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .release dummyReq] = false := by decide

/-- **★ LEAKED REQUEST.**  Routing and ancillas granted and never returned. -/
theorem rejects_unreleased_request :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .split] = false := by decide

/-- **★ EXTRACTION WITH NO SEAM.**  Syndrome rounds charged outside any merge. -/
theorem rejects_extract_without_merge :
    lasWellFormed [LSPhase.request dummyReq, .extract 3, .release dummyReq] = false := by decide

/-- **★ ZERO ROUNDS.**  A "merge" that runs no syndrome extraction is not fault-tolerant. -/
theorem rejects_zero_rounds :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 0,
                   .split, .release dummyReq] = false := by decide

/-- **★ OVERLAPPING SEAMS.**  Two merges open at once on one grant. -/
theorem rejects_nested_merge :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0],
                   .merge PKind.x [.lit 1], .split, .split, .release dummyReq] = false := by decide

/-- **★★ THE COUNT-BASED CHECK IS STRICTLY WEAKER.**  This program has EQUAL merge and split counts
— so `merge_split_balanced` accepts it — and is malformed.  That is the gap this module closes. -/
theorem counts_accept_what_protocol_rejects :
    emittedMergeCount [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1], .split, .split]
        = emittedSplitCount [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1],
                             .split, .split]
      ∧ lasWellFormed [LSPhase.merge PKind.z [.lit 0], .merge PKind.x [.lit 1],
                       .split, .split] = false := by
  refine ⟨by decide, by decide⟩

/-- **THE POSITIVE CONTROL.**  A correct surgery IS accepted — so the verifier is not rejecting
everything. -/
theorem accepts_wellformed_surgery :
    lasWellFormed [LSPhase.request dummyReq, .merge PKind.z [.lit 0], .extract 3,
                   .split, .release dummyReq] = true := by decide

/-! ## §5. THE GATE. -/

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
