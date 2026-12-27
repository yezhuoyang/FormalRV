import Mathlib.Tactic

/-!
# Runtime schedules: start-time certificates and their meaning

A layer's program (`.prog`, `.qppm`, `.qec`) is extracted, in program order, to a list of
events. Each event names its quantum operands, the records it reads and writes, and the
service that executes it. A *contract* gives each service a duration in ticks, an optional
concurrency cap and whether each start consumes one factory state; it also gives the factory
pool. Contracts are assumptions (paper or machine service guarantees), never computed from
the runtime they bound.

A *certificate* gives each event a start tick and, for a factory request, the factory it
draws from. It is valid (`Valid`) when

* every pair of conflicting events keeps program order with the earlier one finished,
  `start b ≥ start a + dur a` (`DepsOK`); this holds for zero-duration events too, so a free
  operation still orders its successors;
* no capped service runs more than its cap at once (`CapOK`; half-open intervals);
* every request draws from a single-slot factory that is ready: at or after the factory's
  entry offset, and a full period after any other draw from it (`SupplyOK`).

The runtime bound of a certificate is its makespan, the largest finish, zero for the empty
program. `execution_meets_makespan` is the meaning: under the contract's service guarantee,
an executor that starts each executed event at its certified start finishes it by the
makespan, for every set of executed events, so for every measurement outcome when guarded
events are reserved (all-taken).

This module is the reference for the OCaml checker
`compiler/analysis/system_sensitivity/source_events.ml` (`check`): per-wire order and record
hazards are the transitive reduction of `DepsOK`, its per-service sweep is `CapOK` decided at
start ticks (`capOK_of_capAtStarts`), and its earliest-ready factory heap is one choice of the
factories that `SupplyOK` checks (`supplyRun_sound`).
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime

/-! ## §1. Events, services and contracts -/

/-- A service: its duration in ticks, an optional concurrency cap, and whether each start
consumes one factory state. -/
structure Service where
  ticks : ℕ
  cap : Option ℕ := none
  ccz : Bool := false
  deriving DecidableEq, Repr

/-- An event of a layer's program, in program order. -/
structure Event where
  quantum : List ℕ
  reads : List ℕ := []
  writes : List ℕ := []
  service : ℕ
  deriving DecidableEq, Repr

/-- Single-slot factories: `count` factories, each producing one state per `period` ticks
into one output slot and restarting when that state is consumed. -/
structure Factory where
  count : ℕ
  period : ℕ
  deriving DecidableEq, Repr

/-- A service contract. `tickNs` converts ticks to nanoseconds exactly. Service 0 is the ideal
zero-duration service. -/
structure Contract where
  tickNs : ℚ
  services : List Service
  factory : Option Factory

namespace Contract

/-- The ideal service: no duration, no cap, no factory state. -/
def ideal : Service := { ticks := 0 }

/-- Well-formed contracts: the conditions the OCaml `validate` refuses on. -/
def WF (c : Contract) : Prop :=
  0 < c.tickNs ∧ c.services[0]? = some ideal ∧
  (∀ s ∈ c.services, ∀ cap, s.cap = some cap → 0 < cap ∧ 0 < s.ticks) ∧
  (∀ s ∈ c.services, s.ccz = true → c.factory.isSome) ∧
  (∀ f, c.factory = some f → 0 < f.count ∧ 0 < f.period)

/-- An event's service must be declared. -/
def declares (c : Contract) (e : Event) : Prop := e.service < c.services.length

/-- An event's duration in ticks. -/
def dur (c : Contract) (e : Event) : ℕ :=
  match c.services[e.service]? with
  | some s => s.ticks
  | none => 0

/-- Does the event's start consume one factory state? -/
def ccz (c : Contract) (e : Event) : Bool :=
  match c.services[e.service]? with
  | some s => s.ccz
  | none => false

/-- The concurrency cap of an event's service, if any. -/
def capOf (c : Contract) (k : ℕ) : Option ℕ :=
  match c.services[k]? with
  | some s => s.cap
  | none => none

/-- The factory period, zero without factories. -/
def period (c : Contract) : ℕ :=
  match c.factory with
  | some f => f.period
  | none => 0

end Contract

/-- Two events conflict when they share a quantum operand, or when one writes a record the
other reads or writes. Program order between them is then a dependency. -/
def Event.Conflicts (a b : Event) : Prop :=
  (∃ q ∈ a.quantum, q ∈ b.quantum) ∨ (∃ r ∈ a.writes, r ∈ b.reads ∨ r ∈ b.writes) ∨
    (∃ r ∈ a.reads, r ∈ b.writes)

instance (a b : Event) : Decidable (a.Conflicts b) := by
  unfold Event.Conflicts; infer_instance

/-! ## §2. Certificates: certified events in program order -/

/-- A certified event: the event, its start tick and, for a factory request, its factory. -/
structure Timed where
  ev : Event
  start : ℕ
  fac : ℕ := 0
  deriving DecidableEq, Repr

/-- Finish tick of a certified event. -/
def finish (c : Contract) (a : Timed) : ℕ := a.start + c.dur a.ev

/-- Every conflicting pair keeps program order with the earlier event finished first. -/
def DepsOK (c : Contract) (ts : List Timed) : Prop :=
  ts.Pairwise (fun a b => a.ev.Conflicts b.ev → finish c a ≤ b.start)

instance (c : Contract) (e : Event) : Decidable (c.declares e) := by
  unfold Contract.declares; infer_instance

instance (c : Contract) (ts : List Timed) : Decidable (DepsOK c ts) := by
  unfold DepsOK; infer_instance

/-- The certified events of service `k` running at `time` (half-open intervals). -/
def active (c : Contract) (k : ℕ) (ts : List Timed) (time : ℕ) : List Timed :=
  ts.filter (fun a => a.ev.service = k ∧ a.start ≤ time ∧ time < finish c a)

/-- No capped service exceeds its cap at any time. -/
def CapOK (c : Contract) (ts : List Timed) : Prop :=
  ∀ k cap, c.capOf k = some cap → ∀ time, (active c k ts time).length ≤ cap

/-- The factory requests: the certified events whose start consumes a state. -/
def requests (c : Contract) (ts : List Timed) : List Timed :=
  ts.filter (fun a => c.ccz a.ev)

/-- Single-slot supply: each request's factory exists, was ready at its entry offset, and
had a full period to refill between two draws. -/
def SupplyOK (period : ℕ) (ready : List ℕ) (reqs : List Timed) : Prop :=
  (∀ a ∈ reqs, a.fac < ready.length ∧ ready.getD a.fac 0 ≤ a.start) ∧
  reqs.Pairwise (fun a b => a.fac = b.fac → a.start + period ≤ b.start ∨ b.start + period ≤ a.start)

/-- A certificate is valid from the factories' entry offsets `ready`. -/
structure Valid (c : Contract) (ready : List ℕ) (ts : List Timed) : Prop where
  declared : ∀ a ∈ ts, c.declares a.ev
  deps : DepsOK c ts
  cap : CapOK c ts
  supply : SupplyOK c.period ready (requests c ts)
  factories : c.factory = none → requests c ts = []

/-- The makespan: the largest finish, zero for the empty program. -/
def makespan (c : Contract) (ts : List Timed) : ℕ := (ts.map (finish c)).foldr max 0

@[simp] theorem makespan_nil (c : Contract) : makespan c [] = 0 := rfl

theorem finish_le_makespan (c : Contract) {ts : List Timed} {a : Timed} (h : a ∈ ts) :
    finish c a ≤ makespan c ts := by
  unfold makespan
  induction ts with
  | nil => simp at h
  | cons b rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem makespan_le {c : Contract} {ts : List Timed} {m : ℕ}
    (h : ∀ a ∈ ts, finish c a ≤ m) : makespan c ts ≤ m := by
  unfold makespan
  induction ts with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h b (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem makespan_append (c : Contract) (l₁ l₂ : List Timed) :
    makespan c (l₁ ++ l₂) = max (makespan c l₁) (makespan c l₂) := by
  apply le_antisymm
  · exact makespan_le (fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact le_trans (finish_le_makespan c h) (le_max_left _ _)
      · exact le_trans (finish_le_makespan c h) (le_max_right _ _))
  · exact max_le (makespan_le (fun a ha => finish_le_makespan c (List.mem_append_left _ ha)))
      (makespan_le (fun a ha => finish_le_makespan c (List.mem_append_right _ ha)))

/-- The runtime bound in nanoseconds, exact. -/
def boundNs (c : Contract) (ts : List Timed) : ℚ := c.tickNs * (makespan c ts : ℚ)

/-- The empty program needs no time. -/
theorem boundNs_nil (c : Contract) : boundNs c [] = 0 := by simp [boundNs]

/-! ## §3. Capacity is decided at start ticks

The OCaml checker sweeps sorted start/finish marks. The number of running events only rises
at a start, so checking every start of a capped service is enough. -/

/-- The cap checked at every certified start. -/
def capAtStarts (c : Contract) (ts : List Timed) : Bool :=
  ts.all (fun a => match c.capOf a.ev.service with
    | some cap => decide ((active c a.ev.service ts a.start).length ≤ cap)
    | none => true)

theorem active_length_le_at_latest_start (c : Contract) (k : ℕ) (ts : List Timed) (time : ℕ)
    (hne : active c k ts time ≠ []) :
    ∃ b ∈ ts, b.ev.service = k ∧
      (active c k ts time).length ≤ (active c k ts b.start).length := by
  classical
  have hne' : (active c k ts time).toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]; exact hne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ Timed.start hne'
  rw [List.mem_toFinset] at hb
  have hb' := hb
  simp only [active, List.mem_filter, decide_eq_true_eq] at hb'
  obtain ⟨hbts, hbk, -, hbf⟩ := hb'
  refine ⟨b, hbts, hbk, ?_⟩
  simp only [active, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x hx hxp
  simp only [decide_eq_true_eq] at hxp ⊢
  obtain ⟨hxk, hxs, hxf⟩ := hxp
  have hxmem : x ∈ (active c k ts time).toFinset := by
    rw [List.mem_toFinset]
    simp [active, List.mem_filter, hx, hxk, hxs, hxf]
  exact ⟨hxk, hmax x hxmem, by
    have hbt : b.start ≤ time := by
      simp only [active, List.mem_filter, decide_eq_true_eq] at hb; exact hb.2.2.1
    omega⟩

theorem capOK_of_capAtStarts {c : Contract} {ts : List Timed} (h : capAtStarts c ts = true) :
    CapOK c ts := by
  intro k cap hcap time
  by_cases hne : active c k ts time = []
  · simp [hne]
  obtain ⟨b, hb, hbk, hle⟩ := active_length_le_at_latest_start c k ts time hne
  have hb' := List.all_eq_true.mp h b hb
  rw [hbk, hcap] at hb'
  exact le_trans hle (of_decide_eq_true hb')

theorem capAtStarts_of_capOK {c : Contract} {ts : List Timed} (h : CapOK c ts) :
    capAtStarts c ts = true := by
  rw [capAtStarts, List.all_eq_true]
  intro a _
  cases hc : c.capOf a.ev.service with
  | none => rfl
  | some cap => exact decide_eq_true (h _ cap hc _)

/-! ## §4. Supply: a run over the requests in any order

`supplyRun` is the OCaml heap check with the factory choice made explicit: each request's
factory must be ready, and is then ready again one period after the draw. Any choice that
passes, the earliest-ready one included, satisfies `SupplyOK`. -/

/-- Draw each request from its factory, if ready. Returns the factories' next ready ticks. -/
def supplyRun (period : ℕ) : List ℕ → List Timed → Option (List ℕ)
  | st, [] => some st
  | st, a :: rest =>
    if a.fac < st.length ∧ st.getD a.fac 0 ≤ a.start then
      supplyRun period (st.set a.fac (a.start + period)) rest
    else none

theorem getD_set_ge {st : List ℕ} {f : ℕ} {v : ℕ} (hv : st.getD f 0 ≤ v) (g : ℕ) :
    st.getD g 0 ≤ (st.set f v).getD g 0 := by
  by_cases hfg : f = g
  · subst hfg
    by_cases hf : f < st.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some] at hv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_set_self hf, hf] using hv
    · have : st.set f v = st := List.set_eq_of_length_le (by omega)
      rw [this]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hfg]

/-- The invariant of a successful supply run. -/
theorem supplyRun_sound {period : ℕ} :
    ∀ (reqs : List Timed) (st st' : List ℕ), supplyRun period st reqs = some st' →
      (∀ a ∈ reqs, a.fac < st.length ∧ st.getD a.fac 0 ≤ a.start) ∧
      reqs.Pairwise (fun a b => a.fac = b.fac → a.start + period ≤ b.start) ∧
      st'.length = st.length ∧ (∀ g, st.getD g 0 ≤ st'.getD g 0) ∧
      (∀ a ∈ reqs, a.start + period ≤ st'.getD a.fac 0)
  | [], st, st', h => by
    simp only [supplyRun, Option.some.injEq] at h
    subst h
    simp
  | a :: rest, st, st', h => by
    simp only [supplyRun] at h
    split_ifs at h with hok
    obtain ⟨hf, hready⟩ := hok
    have hle : st.getD a.fac 0 ≤ a.start + period := le_trans hready (Nat.le_add_right _ _)
    obtain ⟨h1, h2, h3, h4, h5⟩ := supplyRun_sound rest _ st' h
    have hlen : (st.set a.fac (a.start + period)).length = st.length := List.length_set ..
    have hmono : ∀ g, st.getD g 0 ≤ (st.set a.fac (a.start + period)).getD g 0 :=
      getD_set_ge hle
    have hself : (st.set a.fac (a.start + period)).getD a.fac 0 = a.start + period := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hf]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hf, hready⟩
      · obtain ⟨hbf, hbs⟩ := h1 b hb
        exact ⟨by omega, le_trans (hmono b.fac) hbs⟩
    · refine List.pairwise_cons.mpr ⟨?_, h2⟩
      intro b hb hfac
      have := (h1 b hb).2
      rw [← hfac, hself] at this
      exact this
    · omega
    · intro g; exact le_trans (hmono g) (h4 g)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have := h4 b.fac; rw [hself] at this; exact this
      · exact h5 b hb

theorem supplyOK_of_supplyRun {period : ℕ} {ready st' : List ℕ} {reqs : List Timed}
    (h : supplyRun period ready reqs = some st') : SupplyOK period ready reqs := by
  obtain ⟨h1, h2, -, -, -⟩ := supplyRun_sound reqs ready st' h
  exact ⟨h1, h2.imp (fun hab hf => Or.inl (hab hf))⟩

/-! ## §5. Sub-executions: guarded events reserved as taken

An outcome executes a subset of the certified events. The same start ticks and factories stay
valid for it: removing events only removes dependencies, occupancy and draws. -/

theorem valid_filter {c : Contract} {ready : List ℕ} {ts : List Timed} (h : Valid c ready ts)
    (runs : Timed → Bool) : Valid c ready (ts.filter runs) := by
  refine ⟨fun a ha => h.declared a (List.mem_of_mem_filter ha), h.deps.filter runs, ?_, ?_, ?_⟩
  · intro k cap hcap time
    refine le_trans ?_ (h.cap k cap hcap time)
    simp only [active, List.filter_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x _ hx
    rw [Bool.and_eq_true] at hx
    exact hx.1
  · have hreq : requests c (ts.filter runs) = (requests c ts).filter runs := by
      simp only [requests, List.filter_filter, Bool.and_comm]
    rw [hreq]
    exact ⟨fun a ha => h.supply.1 a (List.mem_of_mem_filter ha), h.supply.2.filter runs⟩
  · intro hnone
    have hreq : requests c (ts.filter runs) = (requests c ts).filter runs := by
      simp only [requests, List.filter_filter, Bool.and_comm]
    rw [hreq, h.factories hnone]
    rfl

theorem makespan_filter_le (c : Contract) (ts : List Timed) (runs : Timed → Bool) :
    makespan c (ts.filter runs) ≤ makespan c ts :=
  makespan_le (fun _ ha => finish_le_makespan c (List.mem_of_mem_filter ha))

/-! ## §6. The meaning: an execution following the certificate meets the makespan

An executor runs the events an outcome selects (`runs`), each at its certified start, holds
each event's service slot over its certified interval and draws its state from its certified
factory. The *service guarantee* is the contract's assumption, stated without the runtime it
bounds: an event started at its certified tick, once every earlier conflicting executed event
has completed, completes within its service duration. Slots and factories are then free by
`valid_filter` (caps and supply of the executed events). The theorem: every executed event
completes by the certificate's makespan. -/

/-- The service guarantee for an execution `done` of the events `runs` selects. -/
def Guarantee (c : Contract) (ts : List Timed) (runs : ℕ → Bool) (done : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < ts.length), runs i = true →
    (∀ j (hj : j < i), runs j = true → ts[j].ev.Conflicts ts[i].ev → done j ≤ ts[i].start) →
      done i ≤ finish c ts[i]

theorem execution_meets_finish {c : Contract} {ts : List Timed} (hdeps : DepsOK c ts)
    {runs : ℕ → Bool} {done : ℕ → ℕ} (hg : Guarantee c ts runs done) :
    ∀ i (hi : i < ts.length), runs i = true → done i ≤ finish c ts[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hr
    apply hg i hi hr
    intro j hj hrj hconf
    have hjn : j < ts.length := by omega
    have hdep := (List.pairwise_iff_getElem.mp hdeps) j i hjn hi hj hconf
    exact le_trans (ih j hj hjn hrj) hdep

/-- **The runtime bound.** Under the service guarantee, every executed event completes by the
makespan, whatever the outcome selects; the executed events' reserved slots and factory draws
satisfy the caps and the supply. -/
theorem execution_meets_makespan {c : Contract} {ready : List ℕ} {ts : List Timed}
    (h : Valid c ready ts) {runs : ℕ → Bool} {done : ℕ → ℕ} (hg : Guarantee c ts runs done) :
    (∀ i, i < ts.length → runs i = true → done i ≤ makespan c ts) ∧
      ∀ sel : Timed → Bool, Valid c ready (ts.filter sel) :=
  ⟨fun i hi hr => le_trans (execution_meets_finish h.deps hg i hi hr)
      (finish_le_makespan c (List.getElem_mem hi)),
   fun sel => valid_filter h sel⟩

/-! The four results use only the standard axioms (the layer imports no proof gate, so the check is
Lean's own `#print axioms`, pinned by `#guard_msgs`). -/

/-- info: 'FormalRV.Resource.Runtime.capOK_of_capAtStarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms capOK_of_capAtStarts

/-- info: 'FormalRV.Resource.Runtime.supplyOK_of_supplyRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supplyOK_of_supplyRun

/-- info: 'FormalRV.Resource.Runtime.valid_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_filter

/-- info: 'FormalRV.Resource.Runtime.execution_meets_makespan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms execution_meets_makespan

end FormalRV.Resource.Runtime
