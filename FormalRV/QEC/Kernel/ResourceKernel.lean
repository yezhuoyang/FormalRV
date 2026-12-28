import FormalRV.QEC.Parametric.LasProtocol
import FormalRV.Verifier.ProofGate

/-!
# Verified resource kernel for lattice-surgery system calls

This module defines a reference monitor for lattice-surgery system calls: a state machine `step`
over `QECOp` that tracks occupied tile regions (`Region`) and the routing grant on a finite
`Device`, checks each call (`canAlloc`, `canRequest`, `canMerge`, ...) and maintains the invariant
`KernOK` (disjoint regions within capacity). A `request` must present a witness region, a merge must
be touched by that region and span at least two patches, and every transition is checked against the
device, which refutes the four attacks on the Boolean `LasProtocol` scanner
(`attack1_disconnected_grant_refused` to `attack4_admission_rejects_billion`). The main theorems are
`step_preserves`, `run_preserves` and `runLoop_preserves`, the last by induction on the trip count,
so a loop body is covered at any number of iterations, together with the admission test `admits` and
`admits_of_run`. The module proves space safety and protocol conformance, not fault tolerance, and
it checks a route offered by the runtime rather than computing one.

The four attacks on the Boolean scanner are: (1) `RoutingRealizable` is met by an OS granting one
qubit for any merge; (2) cost is distance-blind, pricing merges on near and far patches alike; (3) a
merge over no patches is accepted; (4) a request for any number of routing channels is accepted,
since no device bounds demand. The design is the resource-kernel pattern (capability, admission
control, reference monitor); checking a witness route is what lets the routing heuristic stay
unverified. Because `runLoop_preserves` does not grow with the trip count, a compact parametric
program can be a complete compilation result rather than an estimate. Not covered: that the emitted
syndrome circuit is fault-tolerant, or that the logical distance survives concurrent operations. A
`Region` is a list of floorplan tiles, not physical qubits; the per-tile cost is
`CycleModel.patchQubits`.
-/

namespace FormalRV.QEC.Kernel

open FormalRV.QEC.Parametric

/-! ## §1. Geometry: tiles, regions, disjointness. -/

/-- A tile on the machine's two-dimensional floorplan. -/
abbrev Cell := Nat × Nat

/-- An occupied set of tiles: a patch footprint, or a routing corridor. -/
abbrev Region := List Cell

/-- `a` and `b` share no tile. -/
def disjointR (a b : Region) : Bool := a.all (fun c => decide (c ∉ b))

/-- `r` shares no tile with any region in `rs`. -/
def disjointAll (r : Region) (rs : List Region) : Bool := rs.all (fun x => disjointR r x)

/-- Every pair of regions in the list is disjoint. -/
def pairwiseDisjoint : List Region → Bool
  | [] => true
  | r :: rs => disjointAll r rs && pairwiseDisjoint rs

/-- Total tiles occupied by a list of regions. -/
def cellsOf : List Region → Nat
  | [] => 0
  | r :: rs => r.length + cellsOf rs

theorem disjointR_iff (a b : Region) : disjointR a b = true ↔ ∀ c ∈ a, c ∉ b := by
  unfold disjointR
  rw [List.all_eq_true]
  constructor
  · intro h c hc; exact of_decide_eq_true (h c hc)
  · intro h c hc; exact decide_eq_true (h c hc)

/-- Disjointness is symmetric.  Load-bearing: the kernel checks a new patch against the grant in
one direction while the invariant records the grant against the live set in the other. -/
theorem disjointR_symm (a b : Region) (h : disjointR a b = true) : disjointR b a = true := by
  rw [disjointR_iff] at h ⊢
  intro c hcb hca
  exact h c hca hcb

theorem disjointAll_cons (r x : Region) (xs : List Region) :
    disjointAll r (x :: xs) = true ↔ disjointR r x = true ∧ disjointAll r xs = true := by
  show (disjointR r x && disjointAll r xs) = true ↔ _
  simp

theorem pairwiseDisjoint_cons (r : Region) (rs : List Region) :
    pairwiseDisjoint (r :: rs) = true ↔ disjointAll r rs = true ∧ pairwiseDisjoint rs = true := by
  show (disjointAll r rs && pairwiseDisjoint rs) = true ↔ _
  simp

/-- Dropping the most recent patch preserves pairwise disjointness. -/
theorem pairwiseDisjoint_tail (rs : List Region) (h : pairwiseDisjoint rs = true) :
    pairwiseDisjoint rs.tail = true := by
  cases rs with
  | nil => exact h
  | cons x xs => exact ((pairwiseDisjoint_cons x xs).mp h).2

theorem disjointAll_tail (g : Region) (rs : List Region) (h : disjointAll g rs = true) :
    disjointAll g rs.tail = true := by
  cases rs with
  | nil => exact h
  | cons x xs => exact ((disjointAll_cons g x xs).mp h).2

theorem cellsOf_tail (rs : List Region) : cellsOf rs.tail ≤ cellsOf rs := by
  cases rs with
  | nil => exact Nat.le_refl 0
  | cons x xs => simp only [List.tail_cons, cellsOf]; omega

theorem length_tail_le (rs : List Region) : rs.tail.length ≤ rs.length := by
  cases rs with
  | nil => exact Nat.le_refl 0
  | cons x xs => simp

/-! ## §2. The device — a finite machine.

Attack 4 succeeds because no predicate anywhere relates demand to a machine.  This supplies the
missing half: the machine. -/

/-- A concrete, finite lattice-surgery machine. -/
structure Device where
  name : String
  /-- Logical patch slots on the floorplan. -/
  maxPatches : Nat
  /-- Total tiles: patches plus routing corridors. -/
  maxCells : Nat
  /-- Magic-state factories running in parallel. -/
  factoryCount : Nat
  /-- Stabilizer checks the decoder can absorb per round. -/
  decoderChecksPerRound : Nat
  deriving Repr

/-- A machine roughly at GE2021's scale: 6200 patch slots. -/
def ge2021Board : Device :=
  { name := "GE2021-scale board"
    maxPatches := 6200
    maxCells := 20000
    factoryCount := 14
    decoderChecksPerRound := 4000000 }

/-! ## §3. Kernel state and the invariant.

The invariant is deliberately global (pairwise disjointness over the whole live set, total area
against the device) while §5's transition guards are local (one new region against the live set).
Keeping the two different is what makes §6 a theorem rather than a guard restating its own input —
this repository has shipped guards that certified exactly the defect they were written to catch. -/

/-- The kernel's view of the machine at one instant. -/
structure Kern where
  /-- Footprints of the currently live logical patches, most recent first. -/
  live    : List Region
  /-- The outstanding routing grant — the capability `request` hands back. -/
  grant   : Option Region
  /-- Is a seam currently open. -/
  merging : Bool
  /-- Syndrome-extraction rounds elapsed. -/
  cycle   : Nat
  deriving Repr

def emptyKern : Kern := ⟨[], none, false, 0⟩

/-- Tiles held by an optional grant. -/
def grantCells : Option Region → Nat
  | none => 0
  | some g => g.length

/-- Tiles in use: live patches plus any outstanding grant. -/
def used (s : Kern) : Nat := cellsOf s.live + grantCells s.grant

/-- **The kernel invariant.**  Patches never overlap; a routing grant never overlaps a patch; the
device's patch and tile budgets hold; a seam is only ever open while a grant is held. -/
structure KernOK (M : Device) (s : Kern) : Prop where
  disj    : pairwiseDisjoint s.live = true
  grantOK : ∀ g, s.grant = some g → disjointAll g s.live = true
  patches : s.live.length ≤ M.maxPatches
  area    : used s ≤ M.maxCells
  seam    : s.merging = true → s.grant.isSome = true

theorem emptyKern_ok (M : Device) : KernOK M emptyKern where
  disj := rfl
  grantOK := by intro g h; exact absurd h (by simp [emptyKern])
  patches := by simp [emptyKern]
  area := by simp [emptyKern, used, cellsOf, grantCells]
  seam := by intro h; exact absurd h (by simp [emptyKern])

/-! ## §4. Adjacency — what makes a grant a route rather than a number.

Attack 1 succeeds because `RoutingRealizable` asks only that the routing cost be positive.  A route
is not a number; it is a region that actually reaches the patches it joins. -/

/-- Two tiles share an edge. -/
def adjacent (c₁ c₂ : Cell) : Bool :=
  (decide (c₁.1 = c₂.1) && (decide (c₁.2 + 1 = c₂.2) || decide (c₂.2 + 1 = c₁.2)))
  || (decide (c₁.2 = c₂.2) && (decide (c₁.1 + 1 = c₂.1) || decide (c₂.1 + 1 = c₁.1)))

/-- The corridor reaches the patch: some tile of the corridor abuts some tile of the patch. -/
def touches (g r : Region) : Bool := g.any (fun c => r.any (fun c' => adjacent c c'))

/-! ## §5. The system calls, and the reference monitor that checks them.

`step` is total and returns `none` on any violation.  The runtime may compute its route however it
likes — A*, congestion negotiation, a hand-tuned heuristic — because the kernel checks the witness
rather than the algorithm.  This is the classical capability-kernel split. -/

/-- A kernel operation.  `request` carries the witness region: the syscall returns a capability,
not an integer. -/
inductive QECOp where
  /-- Bring a logical patch online at a given footprint. -/
  | alloc (r : Region)
  /-- Retire the most recently allocated patch. -/
  | free
  /-- Syscall: ask for a routing corridor, presenting the corridor itself. -/
  | request (g : Region)
  /-- Open a seam over the live patches at the given indices. -/
  | merge (ps : List Nat)
  /-- Run syndrome extraction. -/
  | extract (rounds : Nat)
  /-- Close the seam. -/
  | split
  /-- Syscall: hand the corridor back. -/
  | release
  /-- Syscall: submit `rounds` of accumulated syndrome to the decoder and wait for the
  result.  It changes no space state — decoding is a classical service — but it is a real
  system call with real latency and bandwidth, so it is a node rather than an omission. -/
  | decode (rounds : Nat)
  /-- Syscall: draw `n` magic states of the given species from the factory bank.  Like `decode` it
  changes no floorplan state — the bank is a separate resource — but it has real latency and real
  qubits, which `Resource`/`Audit` charge. -/
  | magic (kind : MagicKind) (n : Nat)
  /-- **A Pauli-frame update.**  Appended at the end, never in the middle.

  It touches no floorplan state: no patch comes online, no corridor is granted, no seam opens, no
  magic is drawn.  So `step` accepts it unconditionally and every `Resource` column charges it
  zero — and because it is a constructor rather than an omission, "a frame costs nothing" is a
  fact the ground semantics states rather than a claim in a docstring.

  It is not `skip`, and there is no `skip` here.  `QECOp` is the reference monitor's alphabet;
  the reason this arm exists is that `evalStmt` must be total on `QECStmt`, which gained
  `frameUpd`/`condFrame` so the `.qec` layer could stop erasing the 2978 frame statements its own
  source carries. -/
  | frame
  deriving Repr

/-- Local guard for `alloc`: the new footprint fits, and clashes with nothing live or granted. -/
def canAlloc (M : Device) (s : Kern) (r : Region) : Bool :=
  disjointAll r s.live
  && (match s.grant with | none => true | some g => disjointR r g)
  && decide (s.live.length + 1 ≤ M.maxPatches)
  && decide (used s + r.length ≤ M.maxCells)

/-- Local guard for `request`: no grant outstanding, the corridor is clear, and it fits. -/
def canRequest (M : Device) (s : Kern) (g : Region) : Bool :=
  s.grant.isNone && disjointAll g s.live && decide (used s + g.length ≤ M.maxCells)

/-- Local guard for `free`: no open seam, and something to retire. -/
def canFree (s : Kern) : Bool := !s.merging && decide (0 < s.live.length)

/-- Local guard for `merge`: a grant is held, no seam is open, at least two patches participate,
and the granted corridor actually reaches every one of them.  That last conjunct is precisely what
a positive routing number cannot express. -/
def canMerge (s : Kern) (ps : List Nat) : Bool :=
  !s.merging
  && s.grant.isSome
  && decide (2 ≤ ps.length)
  && ps.all (fun i => match s.live[i]? with
                      | none => false
                      | some r => touches (s.grant.getD []) r)

/-- Local guard for `extract`. -/
def canExtract (s : Kern) (r : Nat) : Bool := s.merging && decide (0 < r)

/-- Local guard for `release`: a grant is held and no seam is open. -/
def canRelease (s : Kern) : Bool := s.grant.isSome && !s.merging

/-- **The reference monitor.**  Every arm is `if <local guard> then <update> else none`;
`none` is a refusal. -/
def step (M : Device) (s : Kern) : QECOp → Option Kern
  | .alloc r => if canAlloc M s r then some { s with live := r :: s.live } else none
  | .free => if canFree s then some { s with live := s.live.tail } else none
  | .request g => if canRequest M s g then some { s with grant := some g } else none
  | .merge ps => if canMerge s ps then some { s with merging := true } else none
  | .extract r => if canExtract s r then some { s with cycle := s.cycle + r } else none
  | .split => if s.merging then some { s with merging := false } else none
  | .release => if canRelease s then some { s with grant := none } else none
  | .decode _ => some s
  | .magic _ _ => some s
  -- Unconditionally accepted, and the state is unchanged: a frame update is classical
  --   bookkeeping.  There is no guard because there is nothing it could violate.
  | .frame => some s

/-! ## §6. One-step preservation.

The local guard plus the global invariant give the global invariant again.  `alloc` is the case
with content: it needs `disjointR_symm`, because the guard checks the new patch against the grant
while the invariant records the grant against the live set. -/

theorem used_alloc (s : Kern) (r : Region) :
    used { s with live := r :: s.live } = used s + r.length := by
  simp only [used, cellsOf]; omega

theorem step_preserves (M : Device) (s s' : Kern) (op : QECOp)
    (hinv : KernOK M s) (hstep : step M s op = some s') : KernOK M s' := by
  cases op with
  | alloc r =>
      simp only [step] at hstep
      by_cases hg : canAlloc M s r = true
      · rw [ite_eq_left hg] at hstep
        cases hstep
        simp only [canAlloc, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨⟨hd, hdg⟩, hp⟩, ha⟩ := hg
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact pairwiseDisjoint_cons r s.live |>.mpr ⟨hd, hinv.disj⟩
        · intro g hgs
          refine (disjointAll_cons g r s.live).mpr ⟨?_, hinv.grantOK g hgs⟩
          rw [hgs] at hdg
          exact disjointR_symm r g hdg
        · simpa using hp
        · rw [used_alloc]; exact ha
        · exact hinv.seam
      · rw [ite_eq_right hg] at hstep; simp at hstep
  | free =>
      simp only [step] at hstep
      by_cases hf : canFree s = true
      · rw [ite_eq_left hf] at hstep
        cases hstep
        simp only [canFree, Bool.and_eq_true, Bool.not_eq_true'] at hf
        refine ⟨pairwiseDisjoint_tail _ hinv.disj, ?_, ?_, ?_, ?_⟩
        · intro g hgs; exact disjointAll_tail g _ (hinv.grantOK g hgs)
        · exact Nat.le_trans (length_tail_le s.live) hinv.patches
        · have h := hinv.area
          have ht := cellsOf_tail s.live
          simp only [used] at h ⊢; omega
        · intro h; exact absurd h (by rw [hf.1]; simp)
      · rw [ite_eq_right hf] at hstep; simp at hstep
  | request g =>
      simp only [step] at hstep
      by_cases hq : canRequest M s g = true
      · rw [ite_eq_left hq] at hstep
        cases hstep
        simp only [canRequest, Bool.and_eq_true, decide_eq_true_eq,
                   Option.isNone_iff_eq_none] at hq
        obtain ⟨⟨hnone, hd⟩, ha⟩ := hq
        refine ⟨hinv.disj, ?_, hinv.patches, ?_, ?_⟩
        · intro g' hg'; simp only [Option.some.injEq] at hg'; subst hg'; exact hd
        · simp only [used, grantCells] at ha ⊢
          rw [hnone] at ha; omega
        · intro _; simp
      · rw [ite_eq_right hq] at hstep; simp at hstep
  | merge ps =>
      simp only [step] at hstep
      by_cases hc : canMerge s ps = true
      · rw [ite_eq_left hc] at hstep
        cases hstep
        simp only [canMerge, Bool.and_eq_true] at hc
        exact ⟨hinv.disj, hinv.grantOK, hinv.patches, hinv.area, fun _ => hc.1.1.2⟩
      · rw [ite_eq_right hc] at hstep; simp at hstep
  | extract r =>
      simp only [step] at hstep
      by_cases he : canExtract s r = true
      · rw [ite_eq_left he] at hstep
        cases hstep
        exact ⟨hinv.disj, hinv.grantOK, hinv.patches, hinv.area, hinv.seam⟩
      · rw [ite_eq_right he] at hstep; simp at hstep
  | split =>
      simp only [step] at hstep
      by_cases hm : s.merging = true
      · rw [ite_eq_left hm] at hstep
        cases hstep
        exact ⟨hinv.disj, hinv.grantOK, hinv.patches,
          hinv.area, by intro h; exact absurd h (by simp)⟩
      · rw [ite_eq_right hm] at hstep; simp at hstep
  | decode r =>
      simp only [step] at hstep
      cases hstep
      exact hinv
  | magic k n =>
      simp only [step] at hstep
      cases hstep
      exact hinv
  -- The frame case is the `decode`/`magic` case: the state is returned unchanged, so the
  --   invariant is the hypothesis.  No guard, because there is nothing a frame could violate.
  | frame =>
      simp only [step] at hstep
      cases hstep
      exact hinv
  | release =>
      simp only [step] at hstep
      by_cases hr : canRelease s = true
      · rw [ite_eq_left hr] at hstep
        cases hstep
        simp only [canRelease, Bool.and_eq_true, Bool.not_eq_true'] at hr
        refine ⟨hinv.disj, ?_, hinv.patches, ?_, ?_⟩
        · intro g hg; exact absurd hg (by simp)
        · have := hinv.area
          simp only [used, grantCells] at this ⊢; omega
        · intro h; exact absurd h (by rw [hr.2]; simp)
      · rw [ite_eq_right hr] at hstep; simp at hstep

/-! ## §7. The scalability theorem.

Safety for a trace of any length, and for a loop body run any number of times, from one induction.
Nothing here grows with the program's runtime — the property that lets a compact parametric
generator stand in for an unmaterialised trace. -/

/-- Run a finite list of operations; `none` if any is refused. -/
def run (M : Device) (s : Kern) : List QECOp → Option Kern
  | [] => some s
  | op :: ops => match step M s op with
                 | none => none
                 | some s' => run M s' ops

/-- **Safety for a trace of any length.** -/
theorem run_preserves (M : Device) : ∀ (ops : List QECOp) (s s' : Kern),
    KernOK M s → run M s ops = some s' → KernOK M s'
  | [], s, s', hinv, hrun => by
      rw [run] at hrun; cases hrun; exact hinv
  | op :: ops, s, s', hinv, hrun => by
      rw [run] at hrun
      cases hst : step M s op with
      | none => rw [hst] at hrun; simp at hrun
      | some t =>
          rw [hst] at hrun
          exact run_preserves M ops t s' (step_preserves M s t op hinv hst) hrun

/-- Run a loop body `n` times. -/
def runLoop (M : Device) (body : List QECOp) : Kern → Nat → Option Kern
  | s, 0 => some s
  | s, n + 1 => match run M s body with
                | none => none
                | some s' => runLoop M body s' n

/-- **Safety at every trip count.**  Proved by induction on `n`, at arbitrary `n`: a body run
`10^10` times is covered by the same proof term as a body run twice.  This is what makes a
parametric Shor-scale program verifiable without expanding it. -/
theorem runLoop_preserves (M : Device) (body : List QECOp) : ∀ (n : Nat) (s s' : Kern),
    KernOK M s → runLoop M body s n = some s' → KernOK M s'
  | 0, s, s', hinv, hrun => by rw [runLoop] at hrun; cases hrun; exact hinv
  | n + 1, s, s', hinv, hrun => by
      rw [runLoop] at hrun
      cases hb : run M s body with
      | none => rw [hb] at hrun; simp at hrun
      | some t =>
          rw [hb] at hrun
          exact runLoop_preserves M body n t s' (run_preserves M body s t hinv hb) hrun

/-- **The device bound is never exceeded**, at any trip count.  This is what a resource claim
actually needs: not "the tally says it fits" but "the machine is never over-committed, at any point
of any execution". -/
theorem runLoop_respects_device (M : Device) (body : List QECOp) (n : Nat) (s s' : Kern)
    (hinv : KernOK M s) (hrun : runLoop M body s n = some s') :
    s'.live.length ≤ M.maxPatches ∧ used s' ≤ M.maxCells :=
  let h := runLoop_preserves M body n s s' hinv hrun
  ⟨h.patches, h.area⟩

/-- **And patches never overlap**, at any trip count — the space-safety half. -/
theorem runLoop_no_overlap (M : Device) (body : List QECOp) (n : Nat) (s s' : Kern)
    (hinv : KernOK M s) (hrun : runLoop M body s n = some s') :
    pairwiseDisjoint s'.live = true :=
  (runLoop_preserves M body n s s' hinv hrun).disj

/-! ## §8. Admission control — the predicate whose absence is attack 4.

Safety says the machine is never over-committed *during* a run.  Admission says *before* the run
whether it can be accepted at all.  Both are needed: safety alone is satisfied by a kernel that
refuses everything. -/

/-- A program's peak demand, as offered to the admission controller. -/
structure Demand where
  patches        : Nat
  cells          : Nat
  magicStates    : Nat
  checksPerRound : Nat
  deriving Repr

/-- **The admission test.**  Accept only what the machine can actually serve. -/
def admits (M : Device) (D : Demand) : Bool :=
  decide (D.patches ≤ M.maxPatches)
  && decide (D.cells ≤ M.maxCells)
  && decide (D.checksPerRound ≤ M.decoderChecksPerRound)

/-- **Admission is sound for the kernel.**  Anything the kernel actually runs to completion was
admissible.  This is the link that makes the planning-time test meaningful rather than advisory. -/
theorem admits_of_run (M : Device) (ops : List QECOp) (s s' : Kern)
    (hinv : KernOK M s) (hrun : run M s ops = some s') :
    admits M ⟨s'.live.length, used s', 0, 0⟩ = true := by
  have h := run_preserves M ops s s' hinv hrun
  simp only [admits, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.patches, h.area⟩, Nat.zero_le _⟩

/-! ## §9. The four attacks, refuted — and a positive control.

Each attack below differs from `baseline_accepted` in exactly one way, so a refusal is
attributable to the defect it targets.  A negative control that differs in two places proves
nothing about either. -/

def tinyBoard : Device :=
  { name := "tiny"
    maxPatches := 4
    maxCells := 16
    factoryCount := 1
    decoderChecksPerRound := 100 }

/-- Two patches one tile apart, and the single corridor tile between them. -/
def pA : Region := [(0, 0)]
def pB : Region := [(0, 2)]
def corridorAB : Region := [(0, 1)]

/-- A patch far away, and the corridor that actually reaches it. -/
def pFar : Region := [(0, 8)]
def corridorFar : Region := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)]

/-- **The positive control.**  A complete, legal two-patch surgery is accepted.  Without this the
preservation theorems would be vacuous: a kernel refusing everything satisfies them all. -/
theorem baseline_accepted :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pB, .request corridorAB, .merge [0, 1],
       .extract 3, .split, .release]).isSome = true := by decide

/-- **Attack 1 refuted — a grant must be a route, not a number.**  Same program, same one-tile
grant, but placed where it touches neither patch: the merge is refused.  `RoutingRealizable`'s
`0 < ancillaPerMerge` cannot express this, because it never sees a region. -/
theorem attack1_disconnected_grant_refused :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pB, .request [(3, 3)], .merge [0, 1],
       .extract 3, .split, .release]).isSome = false := by decide

/-- **Attack 2 refuted — the kernel sees distance.**  The corridor that joins two neighbouring
patches does not join two distant ones.  Attack 2 is that `ancillaPerMerge k d` prices these
identically; here they are not even both legal. -/
theorem attack2_far_merge_refused_with_short_corridor :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pFar, .request corridorAB, .merge [0, 1],
       .extract 3, .split, .release]).isSome = false := by decide

/-- ...and the distant merge is legal once a corridor that actually spans the gap is granted — so
the refusal above is about reach, not about distance being forbidden.  The far merge costs seven
corridor tiles where the near one costs one: cost now tracks geometry. -/
theorem attack2_far_merge_accepted_with_long_corridor :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pFar, .request corridorFar, .merge [0, 1],
       .extract 3, .split, .release]).isSome = true := by decide

/-- The two corridors are genuinely different sizes — the quantitative content of attack 2's
refutation. -/
theorem far_costs_more_than_near : corridorAB.length < corridorFar.length := by decide

/-- **Attack 3 refuted — a merge over no patches.**  `LasProtocol` accepts `merge z []`; the
kernel refuses it. -/
theorem attack3_empty_merge_refused :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pB, .request corridorAB, .merge [],
       .extract 3, .split, .release]).isSome = false := by decide

/-- ...and a single-patch "joint" measurement too — a one-patch merge is a single-patch measurement
wearing a seam's clothes. -/
theorem attack3_singleton_merge_refused :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pB, .request corridorAB, .merge [0],
       .extract 3, .split, .release]).isSome = false := by decide

/-- **Attack 4 refuted — demand is bounded by a device.**  A corridor larger than the machine is
refused at the syscall. -/
theorem attack4_oversized_request_refused :
    (run tinyBoard emptyKern
      [.alloc pA, .alloc pB,
       .request (List.map (fun i => (5, i)) (List.range 100))]).isSome = false := by decide

/-- ...and at planning time the admission test rejects it too, on a GE2021-scale machine. -/
theorem attack4_admission_rejects_billion :
    admits ge2021Board ⟨1, 1000000000, 0, 0⟩ = false := by decide

/-- **The admission test is not vacuously false**: a realistic demand is accepted. -/
theorem admission_accepts_realistic :
    admits ge2021Board ⟨6200, 20000, 10000, 3868800⟩ = true := by decide

/-! ### Further refusals the Boolean protocol scanner cannot make. -/

/-- Two patches may not overlap — the space-safety check `LasProtocol` has no state to perform. -/
theorem overlapping_patches_refused :
    (run tinyBoard emptyKern [.alloc pA, .alloc pA]).isSome = false := by decide

/-- A patch may not be allocated on top of an outstanding routing corridor. -/
theorem alloc_onto_grant_refused :
    (run tinyBoard emptyKern
      [.alloc pA, .request corridorAB, .alloc corridorAB]).isSome = false := by decide

/-- The device's patch budget binds. -/
theorem patch_budget_binds :
    (run tinyBoard emptyKern
      [.alloc [(0,0)], .alloc [(1,0)], .alloc [(2,0)], .alloc [(3,0)],
       .alloc [(4,0)]]).isSome = false := by decide

/-- **And the invariant holds of the accepted run.**  Ties §9's positive control back to §6: the
program that is accepted is accepted *in a state satisfying the invariant*. -/
theorem baseline_run_preserves_invariant (s' : Kern)
    (h : run tinyBoard emptyKern
      [.alloc pA, .alloc pB, .request corridorAB, .merge [0, 1],
       .extract 3, .split, .release] = some s') : KernOK tinyBoard s' :=
  run_preserves tinyBoard _ emptyKern s' (emptyKern_ok tinyBoard) h

/-! ## §10. The gate. -/

#verify_clean disjointR_symm
#verify_clean pairwiseDisjoint_tail
#verify_clean disjointAll_tail
#verify_clean cellsOf_tail
#verify_clean emptyKern_ok
#verify_clean used_alloc
#verify_clean step_preserves
#verify_clean run_preserves
#verify_clean runLoop_preserves
#verify_clean runLoop_respects_device
#verify_clean runLoop_no_overlap
#verify_clean admits_of_run
#verify_clean baseline_accepted
#verify_clean attack1_disconnected_grant_refused
#verify_clean attack2_far_merge_refused_with_short_corridor
#verify_clean attack2_far_merge_accepted_with_long_corridor
#verify_clean far_costs_more_than_near
#verify_clean attack3_empty_merge_refused
#verify_clean attack3_singleton_merge_refused
#verify_clean attack4_oversized_request_refused
#verify_clean attack4_admission_rejects_billion
#verify_clean admission_accepts_realistic
#verify_clean overlapping_patches_refused
#verify_clean alloc_onto_grant_refused
#verify_clean patch_budget_binds
#verify_clean baseline_run_preserves_invariant

end FormalRV.QEC.Kernel
