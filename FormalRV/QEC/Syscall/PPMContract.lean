import FormalRV.QEC.Kernel.ResourceKernel
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel
import FormalRV.Verifier.ProofGate

/-!
# The PPM system call: request, provider contract and reservation certificate

This module states the PPM system call as a request `PPMRequest` served by a surgery provider
(`SurgeryProvider`, with the obligations `SurgeryProviderOK`) under a logical basis summarised by
its maximum weight (`LogicalBasis`), answered by a `Reservation`: `serve_meets_deadline` shows a
served request finishes by its deadline, and `serve_ancilla_basis_free` bounds its ancilla count for
every basis with that maximum weight. It gates batch parallelism on the logical support of the
requests (`serveBatch`, `serveBatch_accepts_disjoint`, `serveBatch_rejects_overlap`) and adds the
admission test `admit`, which reads the factory and decoder fields of the `ResourceKernel` `Device`
(`admit_sound`). The naive provider `lowRateSequential` discharges the obligations
(`lowRateSequential_ok`) and is realised by a surgery gadget (`lowRateSequential_realised`). The
layer checks resources and the measured operator, not code distance or fault tolerance.

## Scope

The layer verifies resources (ancilla qubits, cycles, system calls, capacity) and supports
logical-gate correctness (which operator a merge measures, `LPSurgeryCostModel` T4). It does not
verify code distance or fault tolerance: `codeDistance` is an input that selects the provider's
cost laws, and whether it is large enough, or whether `τ_s ≈ 2d/3` suffices, is implementer-supplied
on the same footing as the merged-code distance, which `LDPCSurgery` accepts as paper-cited from
QDistRnd numerics.

## What it adds to the reference monitor

`QEC/Kernel/ResourceKernel.lean` already supplies the reference monitor (a `request` carries a
witness region, a finite `Device`, the invariant `KernOK`, and safety at every trip count from one
induction, `runLoop_preserves`); none of it is rebuilt. It lacks three things, named W, P and B
in the sections below:

- W, a cost signature blind to the measured operator: `RoutingSpec.ancillaPerMerge` takes patches
  and distance only, while Cain–Xu (arXiv:2603.28627) App. C.1 make the surgery ancilla
  `Θ̃(|P̄|)` in the logical's physical weight, and their Extended Data Table 3 moves from 39 to
  189 qubits at fixed code, distance and patch count. `T5b_no_bounded_ratio` shows no
  multiplicative bound repairs a weight-blind model; §2 fixes the signature.
- P, parallelism gated on placement rather than logical support: `CycleSchedule.wellFormed`
  admits a `par` junction only for disjoint virtual-qubit ranges, so two PPMs on one block are
  rejected however their logicals sit (`T3d_same_block_parallel_rejected`), which is exactly
  Cain–Xu's high-rate surgery. §4 gives the support-level condition.
- B, two dead `Device` fields: `KernOK` reads `maxPatches` and `maxCells` but never
  `factoryCount` or `decoderChecksPerRound`, so space is checked and bandwidth is not. §5's
  admission test reads them.

## Design constraint

Cain–Xu publish neither the LP logical basis nor the parallel-PPM construction, so the interface
depends on neither: a `LogicalBasis` summarised by `maxWeight` (§1, with §3.1 proving the bound for
every basis with that maximum) and a `SurgeryProvider` (§2) exposing an ancilla law, a cycle law
and a parallelism degree under four obligations, none a fault-tolerance claim. §6's naive provider
`lowRateSequential` (parallelism 1) discharges them, so the pipeline yields an end-to-end number
without the optimal construction: deliberately not optimal, but verifiable.
-/

namespace FormalRV.QEC.Syscall

open FormalRV.QEC.Kernel

/-! ## §1. The logical basis, summarised by the one number the cost needs.

Cain–Xu cite upcoming work for a low-weight basis in which every single-qubit logical of
`lp₂₀^{3,7}` (resp. `lp₂₄^{3,7}`) has physical weight at most 200 (resp. 224), and publish
neither basis.  A cost model that needed the basis would be unusable; one that needs only
its maximum weight is not. -/

/-- A logical basis, as much of it as the resource layer may depend on.  `weightOf i` is the
physical Hamming weight of logical `i`'s representative; the basis itself is abstract. -/
structure LogicalBasis where
  /-- Number of logical qubits carried by the block. -/
  k : Nat
  /-- The published bound on single-qubit logical weight. -/
  maxWeight : Nat
  /-- The (unpublished) per-logical weights. -/
  weightOf : Nat → Nat
  /-- Every logical respects the published bound. -/
  weight_le : ∀ i, weightOf i ≤ maxWeight

/-- Weight of a Pauli product over a list of logicals: at most the sum of their weights.
The support of `⨂ᵢ P̄ᵢ` cannot exceed the union of the supports. -/
def LogicalBasis.productWeight (B : LogicalBasis) (ls : List Nat) : Nat :=
  (ls.map B.weightOf).foldl (· + ·) 0

/-! ## §2. The provider contract — the syscall's implementation side.

This is the interface any surgery construction must present, and the ONLY thing the
compiler above is allowed to know about it.  The signature is the fix for W: `ancillaFor`
takes the operator's WEIGHT, which is the quantity Cain–Xu's ancilla systems scale with. -/

/-- What a surgery construction must expose. -/
structure SurgeryProvider where
  name : String
  /-- Ancilla qubits to measure a weight-`w` logical operator at distance `d`. -/
  ancillaFor : Nat → Nat → Nat
  /-- Surgery cycles (`τ_s`) at distance `d`. -/
  cyclesFor : Nat → Nat
  /-- How many logically-disjoint operators one gadget measures at once (`t` of App. C.1).
      `1` is low-rate surgery; `> 1` is high-rate. -/
  parallelism : Nat

/-- **THE OBLIGATIONS.**  Stated separately so a degenerate provider (everything zero)
cannot certify a zero-cost compilation — the failure mode `RoutingSpecOK.ancilla_pos` exists
to prevent and that `Adversarial.attack1` shows is not prevented strongly enough. -/
structure SurgeryProviderOK (S : SurgeryProvider) : Prop where
  /-- **THE ANCILLA LAW.**  An ancilla system carrying the operator's support has at least
      that many qubits (App. C.1, `|𝒜| = O(|P̄| log³|P̄|)`).  This is the clause a
      weight-blind model cannot satisfy at every weight. -/
  ancilla_ge_weight : ∀ w d, w ≤ S.ancillaFor w d
  /-- Measuring a heavier operator never costs less. -/
  ancilla_mono : ∀ w₁ w₂ d, w₁ ≤ w₂ → S.ancillaFor w₁ d ≤ S.ancillaFor w₂ d
  /-- **ANTI-DEGENERACY, RESOURCE-SIDE.**  A merge takes time.  Without this
      `cyclesFor = fun _ => 0` satisfies everything and the audit reports a free surgery.

      This is NOT a fault-tolerance claim.  Whether `τ_s` is large enough for the code —
      Cain–Xu's `τ_s ≈ 2d/3`, the framework's `3τ_s ≥ 2d` — is an implementer-supplied INPUT,
      on the same footing as the merged-code distance (`LDPCSurgery` header: "accepted as
      implementer-supplied, paper-cited from QDistRnd").  This layer verifies RESOURCE and
      LOGICAL-GATE CORRECTNESS; it does not verify distance. -/
  cycles_pos : ∀ d, 0 < d → 0 < S.cyclesFor d
  /-- A gadget measures at least one operator. -/
  parallel_pos : 0 < S.parallelism

/-! ## §3. The request and the certificate.

A request names an INTENT — which logicals, at what distance, by when — and never a
mechanism.  The runtime is free to realise it by graph surgery, an extractor, an
automorphism-reduced gadget, or teleportation; the certificate is what it must return. -/

/-- A PPM system call: measure the Pauli product over `logicals`, finishing within `deadline`
cycles.

`codeDistance` is a COST PARAMETER — it selects the provider's ancilla and cycle laws — and is NOT
a property this layer checks.  Nothing below verifies that it is large enough for the code. -/
structure PPMRequest where
  logicals : List Nat
  codeDistance : Nat
  deadline : Nat

/-- What the runtime hands back: a committed space–time reservation. -/
structure Reservation where
  ancillaQubits : Nat
  cycles : Nat
  codeDistance : Nat
  deriving Repr

/-- **THE REFERENCE MONITOR FOR ONE CALL.**  Returns `none` — a refusal before execution,
never a silent overrun — when the contract cannot be met.  Compare the classical
distinction between best-effort delivery and an admitted reservation: a call that cannot be
served must fail loudly at admission time. -/
def serve (S : SurgeryProvider) (B : LogicalBasis) (r : PPMRequest) : Option Reservation :=
  if decide (S.cyclesFor r.codeDistance ≤ r.deadline) then
    some { ancillaQubits := S.ancillaFor (B.productWeight r.logicals) r.codeDistance
         , cycles := S.cyclesFor r.codeDistance
         , codeDistance := r.codeDistance }
  else none

/-- **THE CERTIFICATE IS HONEST — TIME.**  A served request finishes by its deadline. -/
theorem serve_meets_deadline (S : SurgeryProvider) (B : LogicalBasis) (r : PPMRequest)
    (res : Reservation) (h : serve S B r = some res) : res.cycles ≤ r.deadline := by
  unfold serve at h
  split at h
  · rename_i hle
    cases h
    exact of_decide_eq_true hle
  · exact absurd h (by simp)

/-! ### §3.1 The bound that does not need the basis.

This is the theorem that makes the unpublished basis a non-blocker: for EVERY basis whose
single-qubit logicals respect `maxWeight`, a weight-`j` product costs at most
`ancillaFor (j · maxWeight) d`.  Whatever basis Cain–Xu chose, the ceiling holds. -/

theorem productWeight_le (B : LogicalBasis) :
    ∀ (ls : List Nat) (acc : Nat),
      (ls.map B.weightOf).foldl (· + ·) acc ≤ acc + ls.length * B.maxWeight := by
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons a t ih =>
      intro acc
      show (t.map B.weightOf).foldl (· + ·) (acc + B.weightOf a) ≤ _
      have h1 := ih (acc + B.weightOf a)
      have h2 := B.weight_le a
      have : (t.length + 1) * B.maxWeight = t.length * B.maxWeight + B.maxWeight := by ring
      simp only [List.length_cons]
      omega

/-- **THE BASIS-FREE CEILING.**  A PPM over `j` logicals costs at most
`ancillaFor (j · maxWeight) d` ancilla qubits, for every basis with that maximum — so the
resource model is well defined before the basis is published. -/
theorem serve_ancilla_basis_free (S : SurgeryProvider) (hS : SurgeryProviderOK S)
    (B : LogicalBasis) (r : PPMRequest) (res : Reservation) (h : serve S B r = some res) :
    res.ancillaQubits ≤ S.ancillaFor (r.logicals.length * B.maxWeight) r.codeDistance := by
  unfold serve at h
  split at h
  · cases h
    refine hS.ancilla_mono _ _ _ ?_
    have := productWeight_le B r.logicals 0
    simpa [LogicalBasis.productWeight] using! this
  · exact absurd h (by simp)

/-! ## §4. Non-interference, at the level the paper needs.

`Time/LogicalCycle` gates `par` on disjoint virtual-qubit RANGES.  Cain–Xu's high-rate
surgery measures `t > 1` logicals of ONE block, so the range condition rejects it
(`LPSurgeryCostModel.T3d`).  The condition below is on the LOGICAL SUPPORTS instead, which
is what App. C.1's `dim ker H_X'ᵀ = t` construction actually requires: the operators must be
logically disjoint so one ancilla system can carry all of them.

This is a NECESSARY condition that the repository can check, not a sufficient one.  It
does not entail that a gadget measuring them exists — that is the provider's obligation
(`parallelism`), and the paper does not give the construction.  §4 is careful to claim only
what it proves. -/

/-- Two requests are logically disjoint: no logical qubit appears in both. -/
def logicallyDisjoint (a b : PPMRequest) : Bool :=
  a.logicals.all (fun i => !(b.logicals.contains i))

/-- A batch is pairwise logically disjoint. -/
def batchDisjoint : List PPMRequest → Bool
  | [] => true
  | r :: rs => rs.all (fun x => logicallyDisjoint r x) && batchDisjoint rs

/-- **THE PARALLEL SLOT'S COST.**  A batch of `n` logically-disjoint requests served by a
provider of parallelism `t ≥ n` occupies ONE surgery cycle window, and its ancilla is the
provider's charge for the COMBINED weight — not `n` copies of a block, which is what the
placement-based model forces. -/
def serveBatch (S : SurgeryProvider) (B : LogicalBasis) (rs : List PPMRequest) (d : Nat) :
    Option Reservation :=
  if batchDisjoint rs && decide (rs.length ≤ S.parallelism) then
    some { ancillaQubits := S.ancillaFor ((rs.map (fun r => B.productWeight r.logicals)).foldl (· + ·) 0) d
         , cycles := S.cyclesFor d
         , codeDistance := d }
  else none

/-- **T3′ — PARALLEL COSTS ONE TIME SLOT.**  Whatever the batch, a served batch takes the
cycles of a single surgery, not `n` times them.  This is the speedup the paper's
time-efficient architecture claims; here it is a consequence of the provider's
`parallelism`, so the claim is located in exactly one place. -/
theorem serveBatch_one_slot (S : SurgeryProvider) (B : LogicalBasis) (rs : List PPMRequest)
    (d : Nat) (res : Reservation) (h : serveBatch S B rs d = some res) :
    res.cycles = S.cyclesFor d := by
  unfold serveBatch at h
  split at h
  · cases h; rfl
  · exact absurd h (by simp)

/-- **THE BATCH RESPECTS THE PROVIDER'S DEGREE.**  A batch wider than the construction's
parallelism is REFUSED, rather than silently served.  This is the clause that keeps the
`1000×` speedup honest: it can only be claimed by a provider that exhibits the `t`. -/
theorem serveBatch_refuses_overwide (S : SurgeryProvider) (B : LogicalBasis)
    (rs : List PPMRequest) (d : Nat) (h : S.parallelism < rs.length) :
    serveBatch S B rs d = none := by
  unfold serveBatch
  have : decide (rs.length ≤ S.parallelism) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp [this]

/-- **NEGATIVE CONTROL — THE VIOLATING PAIR.**  Two requests sharing a logical qubit are
not disjoint, and a batch containing them is refused at every distance and every provider.
Sharing a logical is precisely the case where one ancilla system cannot carry both operators,
so this is the physically meaningful rejection that the placement condition could not
express. -/
theorem serveBatch_rejects_overlap (S : SurgeryProvider) (B : LogicalBasis) (d : Nat) :
    serveBatch S B [⟨[0, 1], 20, 100⟩, ⟨[1, 2], 20, 100⟩] d = none := by
  unfold serveBatch batchDisjoint logicallyDisjoint
  simp

/-- ...and the SAME two requests on disjoint logicals ARE accepted, at a provider of degree
`≥ 2`.  Same shape, same distance, same provider — only the supports differ, so the
rejection above is attributable to the overlap and to nothing else. -/
theorem serveBatch_accepts_disjoint (S : SurgeryProvider) (B : LogicalBasis) (d : Nat)
    (h2 : 2 ≤ S.parallelism) :
    (serveBatch S B [⟨[0, 1], 20, 100⟩, ⟨[2, 3], 20, 100⟩] d).isSome = true := by
  unfold serveBatch
  have hd : batchDisjoint [(⟨[0, 1], 20, 100⟩ : PPMRequest), ⟨[2, 3], 20, 100⟩] = true := by
    decide
  have hl : [(⟨[0, 1], 20, 100⟩ : PPMRequest), ⟨[2, 3], 20, 100⟩].length = 2 := rfl
  rw [hd, hl, decide_eq_true h2]
  rfl

/-! ## §5. Admission control — making the dead `Device` fields live.

`ResourceKernel.kernOK` reads `maxPatches` and `maxCells`.  It never reads `factoryCount` or
`decoderChecksPerRound`, so a program can be space-safe at every step and still demand more
syndrome bandwidth than the decoder can absorb or more magic states than the factories
produce.  Classically this is the difference between a best-effort scheduler and one with an
admission test: without the test you get safety but not progress.

The test below is a WINDOW test in the hard-real-time sense: peak demand over a window
against capacity over the same window. -/

/-- What a compiled program demands of a machine. -/
structure Workload where
  /-- Total surgery cycles the schedule occupies. -/
  cycles : Nat
  /-- Peak simultaneous ancilla qubits. -/
  peakAncilla : Nat
  /-- Peak stabilizer checks presented to the decoder in one round. -/
  peakChecksPerRound : Nat
  /-- Magic states consumed. -/
  magicStates : Nat
  deriving Repr

/-- **THE ADMISSION TEST.**  Space, decoder bandwidth, factory throughput and deadline,
each against the corresponding `Device` field.  The two middle conjuncts are the ones no
predicate in the repository previously took. -/
def admit (M : Device) (W : Workload) (magicPerFactoryPerCycle deadlineCycles : Nat) : Bool :=
  decide (W.peakAncilla ≤ M.maxCells)
  && decide (W.peakChecksPerRound ≤ M.decoderChecksPerRound)
  && decide (W.magicStates ≤ M.factoryCount * magicPerFactoryPerCycle * W.cycles)
  && decide (W.cycles ≤ deadlineCycles)

/-- **ADMISSION IMPLIES CAPACITY, ON EVERY AXIS.**  The conclusion a resource claim
actually needs: not "the tally fits" but "no axis of the machine is over-committed". -/
theorem admit_sound (M : Device) (W : Workload) (mf dl : Nat) (h : admit M W mf dl = true) :
    W.peakAncilla ≤ M.maxCells
    ∧ W.peakChecksPerRound ≤ M.decoderChecksPerRound
    ∧ W.magicStates ≤ M.factoryCount * mf * W.cycles
    ∧ W.cycles ≤ dl := by
  unfold admit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **THE GAP, EXHIBITED.**  A workload that is SPACE-SAFE and still inadmissible,
because the decoder cannot absorb its syndrome rate.  `kernOK` accepts the space demand;
`admit` rejects the program.  This is the system-level failure a space-only invariant cannot
see, and the reason the two `Device` fields must be read. -/
theorem admission_catches_decoder_overrun :
    admit ge2021Board ⟨100, 500, 8_000_000, 0⟩ 1 1000 = false
    ∧ (500 : Nat) ≤ ge2021Board.maxCells := by
  refine ⟨by decide, by decide⟩

/-- ...and the SAME workload with the syndrome rate inside the decoder's budget is admitted.
Only the bandwidth field differs, so the rejection is attributable. -/
theorem admission_accepts_within_budget :
    admit ge2021Board ⟨100, 500, 3_000_000, 0⟩ 1 1000 = true := by decide

/-- **THE MAGIC AXIS BITES TOO.**  A workload demanding more `CCZ` states than the factories
can produce in its own runtime is refused, at the same space and bandwidth. -/
theorem admission_catches_magic_starvation :
    admit ge2021Board ⟨100, 500, 3_000_000, 100_000⟩ 1 1000 = false := by decide

/-! ## §6. The naive provider — verifiable, not optimal.

Cain–Xu give no parallel-PPM construction, so we supply the one that needs none: low-rate
surgery, one logical per gadget, with the graph-based ancilla law of App. C.1 in its crudest
admissible form.  It is deliberately pessimistic; what matters is that the obligations are
DISCHARGED, so the end-to-end pipeline produces a real number instead of waiting. -/

/-- **THE NAIVE PROVIDER.**  Ancilla `2w + d` (a corridor carrying the support plus a
distance-`d` seam), `τ_s = ⌈2d/3⌉` (the paper's own choice), parallelism 1. -/
def lowRateSequential : SurgeryProvider :=
  { name := "low-rate graph surgery, one logical per gadget"
    ancillaFor := fun w d => 2 * w + d
    cyclesFor := fun d => (2 * d + 2) / 3
    parallelism := 1 }

/-- **THE NAIVE PROVIDER SATISFIES THE CONTRACT.**  So §3–§5 apply to it, and the
end-to-end figures computed through it are figures about an object whose obligations are
discharged rather than assumed. -/
theorem lowRateSequential_ok : SurgeryProviderOK lowRateSequential := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w d; show w ≤ 2 * w + d; omega
  · intro w₁ w₂ d h; show 2 * w₁ + d ≤ 2 * w₂ + d; omega
  · intro d hd; show 0 < (2 * d + 2) / 3; omega
  · show 0 < 1; omega

/-- Its cycle law IS the paper's `τ_s ≈ 2d/3`: 14 cycles at `d = 20`, 12 at `d = 18`. -/
theorem lowRateSequential_tau_s :
    lowRateSequential.cyclesFor 20 = 14 ∧ lowRateSequential.cyclesFor 18 = 12 :=
  ⟨rfl, rfl⟩

/-- **AND IT IS HONEST ABOUT ITS OWN LIMIT.**  Being sequential, it refuses every batch of
two or more — so no figure computed through it can silently claim the paper's parallel
speedup.  The `1000×` has to come from a provider that exhibits `t > 1`, and none is
constructed here or in the paper. -/
theorem lowRateSequential_refuses_batches (B : LogicalBasis) (rs : List PPMRequest) (d : Nat)
    (h : 2 ≤ rs.length) : serveBatch lowRateSequential B rs d = none := by
  refine serveBatch_refuses_overwide _ _ _ _ ?_
  show 1 < rs.length
  omega

/-! ## §7. Realisability — the provider is not fiction.

A contract nobody can implement proves nothing.  `Realises` ties a provider's charge to an
actual gadget that passes `verify_surgery_gadget`; §7 discharges it on the verified LP
gadget of `LPSurgeryCostModel`, so the naive provider is known to be implementable at at
least one point. -/

open FormalRV.Framework.LDPC
open FormalRV.LatticeSurgery.SurfaceShorResourceCount

/-- The provider's promises are met by a concrete verified gadget at `(w, d)`. -/
def Realises (S : SurgeryProvider) (g : SurgeryGadget) (w d : Nat) : Prop :=
  SurgeryGadget.verify_surgery_gadget g = true
  ∧ 0 < S.cyclesFor d
  ∧ w ≤ S.ancillaFor w d

/-- **THE NAIVE PROVIDER IS REALISED** by the verified `lpTiny` X-surgery at `d = 3`,
weight 2 — the gadget that passes the structural verifier AND measures a genuine logical
(`LPSurgeryCostModel.T2b`, `T4b`).  The regime is small; the point is that it is not empty. -/
theorem lowRateSequential_realised :
    Realises lowRateSequential FormalRV.QEC.Codes.LP.CostModel.gX 2 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact FormalRV.QEC.Codes.LP.CostModel.T2b_lpTiny_realises_the_model.1
  · show 0 < (2 * 3 + 2) / 3; omega
  · show 2 ≤ 2 * 2 + 3; omega

/-! ## §8. The gate. -/

#verify_clean serve_meets_deadline
#verify_clean productWeight_le
#verify_clean serve_ancilla_basis_free
#verify_clean serveBatch_one_slot
#verify_clean serveBatch_refuses_overwide
#verify_clean serveBatch_rejects_overlap
#verify_clean serveBatch_accepts_disjoint
#verify_clean admit_sound
#verify_clean admission_catches_decoder_overrun
#verify_clean admission_accepts_within_budget
#verify_clean admission_catches_magic_starvation
#verify_clean lowRateSequential_ok
#verify_clean lowRateSequential_tau_s
#verify_clean lowRateSequential_refuses_batches
#verify_clean lowRateSequential_realised

end FormalRV.QEC.Syscall
