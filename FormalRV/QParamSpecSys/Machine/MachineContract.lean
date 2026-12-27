import FormalRV.QParamSpecSys.Core.Laws

/-!
# Machine declarations and service bounds

This module gives complete machine declarations and reusable service bounds for an explicitly
materialized system trace. A `Supply` (read by `supplyOf`) gives the `capacity` of each service `Axis`,
`weight` charges each operation, and `check` tests a trace (`check_service_bound`, `check_qubit_bound`);
`requiredSupply` with `required_capacity`, `accepted_meets_requirement` and `required_supply_accepts`
gives the least sufficient supply, and `check_refines_actual` and `check_refines_implementation` relate
the check to implementation contracts. It uses the nanosecond operation model and `Laws.peakSpec`, and
does not assume the unproved equality between the fast sweep and its specification.

## Scope and reservations

The qubit peak argument must be bound to the same trace by a lifetime certificate. This module alone
proves service capacity, not allocation discipline or quantum correctness. Network reservations charge
every explicit record read and write once and every routed qubit once, uniformly over its operation
window, rounded upwards to integral units per microsecond (`ratePerUs`). Internal traffic of an opaque
service requires a separate implementation contract, which may add a per-operation reservation on each
service axis. All reservations use the same operation window and the same semantic maximum; they do not
introduce another resource-checking path.
-/

namespace FormalRV.QParamSpecSys.MachineContract

open FormalRV.System.SysProg

/-- Physical supply; bandwidth fields use the units in the user's machine declaration. -/
structure Supply where
  qubits : Nat
  factories : Nat
  gates : Nat
  decoders : Nat
  classicalBitsPerUs : Nat
  routedQubitsPerUs : Nat
  ancillaQubitsPerUs : Nat
  deriving DecidableEq, Repr

/-- Missing supply is an error, including a bandwidth left as `??` by a text reader. -/
def supplyOf (fields : List (String × Nat)) : Except String Supply := do
  let read := fun key => match fields.filter (fun field => field.1 == key) with
    | [(_, value)] => .ok value
    | [] => .error s!"machine supply is missing: {key}"
    | _ => .error s!"machine supply is duplicated: {key}"
  return ⟨← read "qubits", ← read "factories", ← read "max_parallel_gates",
    ← read "decoders", ← read "classical_data_bandwidth", ← read "qubit_routing_bandwidth",
    ← read "ancilla_bandwidth"⟩

/-- Service axes are distinct: routing throughput is not a count of routing corridors. -/
inductive Axis where
  | gates | factories | decoders | classical | routing | ancilla
  deriving DecidableEq, Repr

def Axis.all : List Axis := [.gates, .factories, .decoders, .classical, .routing, .ancilla]

theorem Axis.mem_all (axis : Axis) : axis ∈ Axis.all := by cases axis <;> simp [Axis.all]

def capacity (supply : Supply) : Axis → Nat
  | .gates => supply.gates
  | .factories => supply.factories
  | .decoders => supply.decoders
  | .classical => supply.classicalBitsPerUs
  | .routing => supply.routedQubitsPerUs
  | .ancilla => supply.ancillaQubitsPerUs

/-- Inclusive physical ranges; a descending range has zero width. -/
def siteWidth (env : String → Nat) (site : Site) : Nat :=
  match site.hi with
  | none => 1
  | some hi => hi.eval env + 1 - site.idx.eval env

/-- A reservation rounded up in units per microsecond. Zero-time service is refused below. -/
def ratePerUs (units durationNs : Nat) : Nat :=
  (units * 1000 + durationNs - 1) / durationNs

/-- Count each acquisition once. Magic output is already allocated by requestAncilla;
only the private workspace is newly acquired by requestMagic. Release refunds ownership,
not preparation work. Shape and physical-identity consistency are checked by Lifetimes. -/
def preparedQubits (env : String → Nat) (op : SysOp) : Nat :=
  match op.kind with
  | .requestAncilla count => count.eval env
  | .requestMagic _ => (op.work.map (siteWidth env)).sum
  | _ => 0

/-- The instruction's declared service demand. Qubit lifetime is checked separately. -/
def weight (timing : SysParams) (env : String → Nat) (axis : Axis) (op : SysOp)
    (extra : Axis → SysOp → Nat := fun _ _ => 0) : Nat :=
  (match axis with
  | .gates => wGate op
  | .factories => wMagicAt env op
  | .decoders => wDecodeAt env op
  | .classical => ratePerUs (bandBits env op.reads + bandBits env op.writes)
      (match op.kind with
       | .decodeSyndromeInput _ input => max 1 (input.eval env)
       | _ => opHoldNsAt timing env op.kind)
  | .ancilla => ratePerUs (preparedQubits env op) (opHoldNsAt timing env op.kind)
  | .routing => match op.kind with
    | .route => ratePerUs ((op.qubits.map (siteWidth env)).sum)
        (opHoldNsAt timing env op.kind)
    | _ => 0) + extra axis op

/-- Only explicit lifetime declarations may have zero duration in a certified service trace. -/
def timed (timing : SysParams) (env : String → Nat) (op : SysOp) : Bool :=
  match op.kind with
  | .releaseAncilla _ => op.reads.isEmpty && op.writes.isEmpty
  | .decodeSyndromeInput _ input => 0 < input.eval env && 0 < opHoldNsAt timing env op.kind
  | _ => decide (0 < opHoldNsAt timing env op.kind)

/-- The caller supplies materialized operations, avoiding the representative-loop window walk. -/
def traceWindows (timing : SysParams) (env : String → Nat) (ops : List SysOp) : List Window :=
  ops.map fun op =>
    let start := op.startAt.toNs env
    (start, start + opHoldNsAt timing env op.kind, op)

/-- Service-capacity check on every axis, using the already proved semantic maximum. -/
def check (timing : SysParams) (env : String → Nat) (supply : Supply)
    (certifiedQubitPeak : Nat) (ops : List SysOp)
    (extra : Axis → SysOp → Nat := fun _ _ => 0) : Bool :=
  ops.all (timed timing env) && decide (certifiedQubitPeak ≤ supply.qubits) &&
    Axis.all.all (fun axis => decide
      (Laws.peakSpec (weight timing env axis (extra := extra))
        (traceWindows timing env ops) ≤ capacity supply axis))

/-- One accepted check bounds each service at every instant, not just at sampled times. -/
theorem check_service_bound (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true)
    (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := extra)) (traceWindows timing env ops) time ≤
      capacity supply axis := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact (Laws.loadAt_le_peakSpec _ _ _).trans (accepted.2 axis axis.mem_all)

/-- The machine check cannot forget its supplied lifetime peak. -/
theorem check_qubit_bound (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true) :
    qubitPeak ≤ supply.qubits := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.2

/-- Provision inferred from a fixed schedule, not an assertion about an author's hardware. -/
def requiredSupply (timing : SysParams) (env : String → Nat) (qubitPeak : Nat)
    (ops : List SysOp) (extra : Axis → SysOp → Nat := fun _ _ => 0) : Supply :=
  let peak := fun axis => Laws.peakSpec (weight timing env axis (extra := extra))
    (traceWindows timing env ops)
  ⟨qubitPeak, peak .factories, peak .gates, peak .decoders, peak .classical, peak .routing,
    peak .ancilla⟩

theorem required_capacity (timing : SysParams) (env : String → Nat) (qubitPeak : Nat)
    (ops : List SysOp) (axis : Axis) (extra : Axis → SysOp → Nat := fun _ _ => 0) :
    capacity (requiredSupply timing env qubitPeak ops extra) axis =
      Laws.peakSpec (weight timing env axis (extra := extra)) (traceWindows timing env ops) := by
  cases axis <;> rfl

/-- Every accepted provision must meet each inferred service requirement. -/
theorem accepted_meets_requirement (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true)
    (axis : Axis) :
    capacity (requiredSupply timing env qubitPeak ops extra) axis ≤ capacity supply axis := by
  rw [required_capacity (extra := extra)]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact accepted.2 axis axis.mem_all

/-- Exact per-axis provision suffices for this fixed trace under its declared service model. -/
theorem required_supply_accepts (timing : SysParams) (env : String → Nat) (qubitPeak : Nat)
    (ops : List SysOp) (durations : ops.all (timed timing env) = true)
    (extra : Axis → SysOp → Nat := fun _ _ => 0) :
    check timing env (requiredSupply timing env qubitPeak ops extra) qubitPeak ops extra =
      true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at durations ⊢
  refine ⟨⟨durations, Nat.le_refl _⟩, ?_⟩
  intro axis _
  exact le_of_eq (required_capacity timing env qubitPeak ops axis extra).symm

private theorem sum_map_le {α : Type} (items : List α) (left right : α → Nat)
    (bounded : ∀ item ∈ items, left item ≤ right item) :
    (items.map left).sum ≤ (items.map right).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons item items ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (bounded item (by simp))
        (ih (fun item member => bounded item (by simp [member])))

private theorem foldl_max_le (values : List Nat) (seed bound : Nat)
    (hseed : seed ≤ bound) (hvalues : ∀ value ∈ values, value ≤ bound) :
    values.foldl max seed ≤ bound := by
  induction values generalizing seed with
  | nil => exact hseed
  | cons value values ih =>
      apply ih (max seed value)
      · exact max_le hseed (hvalues value (by simp))
      · intro value member
        exact hvalues value (by simp [member])

/-- Pointwise reservations on the same active windows bound their aggregate instantaneous load. -/
theorem loadAt_mono (left right : SysOp → Nat) (windows : List Window) (time : Nat)
    (bounded : ∀ window ∈ windows, Laws.covers time window = true →
      left window.2.2 ≤ right window.2.2) :
    Laws.loadAt left windows time ≤ Laws.loadAt right windows time := by
  apply sum_map_le
  intro window member
  exact bounded window (List.mem_filter.mp member).1 (List.mem_filter.mp member).2

/-- Increasing a reservation cannot reduce the already used semantic peak. -/
theorem peakSpec_mono (left right : SysOp → Nat) (windows : List Window)
    (bounded : ∀ window ∈ windows, left window.2.2 ≤ right window.2.2) :
    Laws.peakSpec left windows ≤ Laws.peakSpec right windows := by
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro value member
  obtain ⟨window, hwindow, rfl⟩ := List.mem_map.mp member
  exact (loadAt_mono left right windows window.1 (fun w hw _ => bounded w hw)).trans
    (Laws.loadAt_le_peakSpec right windows window.1)

/-- Extra service reservations cannot erase any primitive demand. -/
theorem weight_le_extra (timing : SysParams) (env : String → Nat) (axis : Axis) (op : SysOp)
    (extra : Axis → SysOp → Nat) :
    weight timing env axis op ≤ weight timing env axis op extra := by
  unfold weight
  exact Nat.le_add_right _ _

/-- A stronger implementation contract produces a pointwise stronger operation reservation. -/
theorem weight_mono (timing : SysParams) (env : String → Nat) (axis : Axis) (op : SysOp)
    (left right : Axis → SysOp → Nat) (bounded : left axis op ≤ right axis op) :
    weight timing env axis op left ≤ weight timing env axis op right := by
  unfold weight
  exact Nat.add_le_add_left bounded _

/-- The required capacity on each service axis is monotone in its implementation reservations. -/
theorem required_capacity_mono (timing : SysParams) (env : String → Nat) (qubitPeak : Nat)
    (ops : List SysOp) (axis : Axis) (left right : Axis → SysOp → Nat)
    (bounded : ∀ op ∈ ops, left axis op ≤ right axis op) :
    capacity (requiredSupply timing env qubitPeak ops left) axis ≤
      capacity (requiredSupply timing env qubitPeak ops right) axis := by
  rw [required_capacity (extra := left), required_capacity (extra := right)]
  apply peakSpec_mono
  intro window member
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp member
  exact weight_mono timing env axis op left right (bounded op hop)

/-- Extra reservations can only increase the minimum required provision. -/
theorem required_capacity_le_extra (timing : SysParams) (env : String → Nat) (qubitPeak : Nat)
    (ops : List SysOp) (axis : Axis) (extra : Axis → SysOp → Nat) :
    capacity (requiredSupply timing env qubitPeak ops) axis ≤
      capacity (requiredSupply timing env qubitPeak ops extra) axis :=
  required_capacity_mono timing env qubitPeak ops axis (fun _ _ => 0) extra
    (fun _ _ => Nat.zero_le _)

/-- An implementation may vary its service use inside each reserved window. If it stays within
that window's reservation, the sum of its active service demands fits the accepted provision.
Activity outside the operation's window must be excluded by the implementation contract.
The sum uses the same active-window filter as `Laws.loadAt`; there is no alternative peak check.
-/
theorem check_refines_actual (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true)
    (axis : Axis) (time : Nat) (actual : Window → Nat → Nat)
    (bounded : ∀ window ∈ traceWindows timing env ops, Laws.covers time window = true →
      actual window time ≤ weight timing env axis window.2.2 extra) :
    (((traceWindows timing env ops).filter (Laws.covers time)).map
      (fun window => actual window time)).sum ≤ capacity supply axis := by
  apply Nat.le_trans _ (check_service_bound timing env supply qubitPeak ops accepted axis time)
  apply sum_map_le
  intro window member
  exact bounded window (List.mem_filter.mp member).1 (List.mem_filter.mp member).2

private theorem sum_map_eq_filter_of_zero {α : Type} (items : List α)
    (active : α → Bool) (demand : α → Nat)
    (outside : ∀ item ∈ items, active item = false → demand item = 0) :
    (items.map demand).sum = ((items.filter active).map demand).sum := by
  induction items with
  | nil => rfl
  | cons item items ih =>
      have tail := ih (fun item member => outside item (by simp [member]))
      cases hactive : active item with
      | false =>
          have zero := outside item (by simp) hactive
          simpa [List.filter_cons, hactive, zero] using! tail
      | true => simpa [List.filter_cons, hactive] using! congrArg (demand item + ·) tail

/-- A complete implementation contract bounds the total demand of all operation instances:
inside each reserved window demand is bounded by its reservation, and outside it demand is zero.
This includes zero-duration releases and excludes unaccounted activity after service completion.
-/
theorem check_refines_implementation (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true)
    (axis : Axis) (time : Nat) (actual : Window → Nat → Nat)
    (bounded : ∀ window ∈ traceWindows timing env ops, Laws.covers time window = true →
      actual window time ≤ weight timing env axis window.2.2 extra)
    (outside : ∀ window ∈ traceWindows timing env ops, Laws.covers time window = false →
      actual window time = 0) :
    ((traceWindows timing env ops).map (fun window => actual window time)).sum ≤
      capacity supply axis := by
  rw [sum_map_eq_filter_of_zero _ (Laws.covers time) _ outside]
  exact check_refines_actual timing env supply qubitPeak ops accepted axis time actual bounded


private def demoTiming : SysParams := ⟨25, 50, 550, 250, 1000, 1000, 120000, 25⟩
private def demoSupply : Supply := ⟨100, 1, 1, 1, 2, 2, 64⟩
private def emptyEnv : String → Nat := fun _ => 0
private def decodeOp : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 0, .ns⟩
    reads := [⟨.lit 0, .lit 1, .syndrome⟩] }
private def routeOp : SysOp :=
  { kind := .route, qubits := [⟨.data, .lit 0, some (.lit 1), none⟩]
    startAt := ⟨.lit 0, .ns⟩ }

theorem declared_rates_accept :
    check demoTiming emptyEnv demoSupply 2 [decodeOp, routeOp] = true := by decide

theorem decoder_limit_enforced :
    check demoTiming emptyEnv { demoSupply with decoders := 0 } 2 [decodeOp] = false := by decide

theorem classical_limit_enforced :
    check demoTiming emptyEnv { demoSupply with classicalBitsPerUs := 1 } 2 [decodeOp] = false := by
  decide

theorem routing_counts_qubits : weight demoTiming emptyEnv .routing routeOp = 2 := by decide

theorem routing_limit_enforced :
    check demoTiming emptyEnv { demoSupply with routedQubitsPerUs := 1 } 2 [routeOp] = false := by
  decide

theorem unknown_bandwidth_refused :
    supplyOf [("qubits", 9739), ("factories", 5), ("max_parallel_gates", 1), ("decoders", 5)] =
      .error "machine supply is missing: classical_data_bandwidth" := by decide

theorem duplicate_supply_refused :
    supplyOf [("qubits", 1), ("qubits", 9739)] =
      .error "machine supply is duplicated: qubits" := by decide

private def extraDecoder : Axis → SysOp → Nat
  | .decoders, _ => 1
  | _, _ => 0

/-- A reservation is charged in addition to the opcode's primitive decoder demand. -/
theorem implementation_reservation_enforced :
    check demoTiming emptyEnv demoSupply 2 [decodeOp] extraDecoder = false := by decide

theorem implementation_reservation_provisioned :
    check demoTiming emptyEnv { demoSupply with decoders := 2 } 2 [decodeOp]
      extraDecoder = true := by decide

#verify_clean Axis.mem_all
#verify_clean check_service_bound
#verify_clean check_qubit_bound
#verify_clean required_capacity
#verify_clean accepted_meets_requirement
#verify_clean required_supply_accepts
#verify_clean loadAt_mono
#verify_clean peakSpec_mono
#verify_clean weight_le_extra
#verify_clean weight_mono
#verify_clean required_capacity_mono
#verify_clean required_capacity_le_extra
#verify_clean check_refines_actual
#verify_clean check_refines_implementation
#verify_clean declared_rates_accept
#verify_clean decoder_limit_enforced
#verify_clean classical_limit_enforced
#verify_clean routing_counts_qubits
#verify_clean routing_limit_enforced
#verify_clean unknown_bandwidth_refused
#verify_clean duplicate_supply_refused
#verify_clean implementation_reservation_enforced
#verify_clean implementation_reservation_provisioned

end FormalRV.QParamSpecSys.MachineContract
