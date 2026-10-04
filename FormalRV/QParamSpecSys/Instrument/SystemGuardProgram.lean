import FormalRV.Compile.System.Physical.SystemGuardAssembly

/-! Whole-source guard dependency assembly. The state contains only the immediately preceding
classical selector transfers, with their original environments and absolute offsets. A guard
consumes a nonempty suffix with exact traffic multiplicities and fences its complete body.
Conditional bodies and calls cannot export a selector prefix. Calls consume separate proved
local contracts; this walk never opens their implementations. Physical/protocol admission and
the independent QEC predicate correspondence remain separate obligations.
-/
namespace FormalRV.QParamSpecSys.SystemGuardProgram
open FormalRV.System.SysProg FormalRV.Compile
open SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false

abbrev Callees := String → List Nat → Nat → Prop

def carry (env : Environment) (offset : Nat) (before : List Event) (op : SysOp) : List Event :=
  if SystemGuardValidation.serviceCheck env op.reads op then before ++ [⟨env, offset, op⟩]
  else []

structure Receipt (timing : SysParams) (env : Environment) (offset : Nat)
    (before : List Event) (bands : List RecordBand) (body : SysProg) where
  dropped : Nat
  nonempty : dropped < before.length
  predicate : bands ≠ []
  traffic : (SystemGuardAssembly.traffic (before.drop dropped)).Perm (Protocol.recordKeys env bands)
  services : (before.drop dropped).all (fun event ↦
    SystemGuardValidation.serviceCheck event.environment event.instruction.reads
      event.instruction && MachineContract.timed timing event.environment event.instruction) = true
  fence : SystemScheduleFloor.check (SystemGuardAssembly.finish timing (before.drop dropped))
    env offset body = true

def receipt (timing : SysParams) (env : Environment) (offset : Nat)
    (before : List Event) (bands : List RecordBand) (body : SysProg) :
    Option (Receipt timing env offset before bands body) :=
  let rec find : List Nat → Option (Receipt timing env offset before bands body)
    | [] => none
    | dropped :: rest =>
      if nonempty : dropped < before.length then
        if predicate : bands ≠ [] then
          if traffic : (SystemGuardAssembly.traffic (before.drop dropped)).Perm
              (Protocol.recordKeys env bands) then
            if services : (before.drop dropped).all (fun event ↦
                SystemGuardValidation.serviceCheck event.environment event.instruction.reads
                  event.instruction &&
                  MachineContract.timed timing event.environment event.instruction) = true then
              if fence : SystemScheduleFloor.check
                  (SystemGuardAssembly.finish timing (before.drop dropped)) env offset body = true
                then some ⟨dropped, nonempty, predicate, traffic, services, fence⟩
              else none
            else none
          else find rest
        else none
      else none
  find (List.range before.length).reverse

inductive Chain (step : Nat → List Event → List Event → Type) :
    List Nat → List Event → List Event → Type where
  | nil {before} : Chain step [] before before
  | cons {i indices before middle after} (head : step i before middle)
      (tail : Chain step indices middle after) : Chain step (i :: indices) before after

def Chain.history {step : Nat → List Event → List Event → Type}
    {indices : List Nat} {before after : List Event} (chain : Chain step indices before after) :
    Nat → List Event :=
  match chain with
  | .nil => fun _ ↦ before
  | .cons _ rest => fun index ↦ match index with
    | 0 => before
    | next + 1 => rest.history next

theorem Chain.first {step : Nat → List Event → List Event → Type}
    {indices : List Nat} {before after : List Event} (chain : Chain step indices before after) :
    chain.history 0 = before := by cases chain <;> rfl

theorem Chain.last {step : Nat → List Event → List Event → Type}
    {indices : List Nat} {before after : List Event} (chain : Chain step indices before after) :
    chain.history indices.length = after := by
  induction chain with
  | nil => rfl
  | cons head tail ih => exact ih

def Chain.link {step : Nat → List Event → List Event → Type}
    {indices : List Nat} {before after : List Event} (chain : Chain step indices before after) :
    (index : Fin indices.length) →
    step (indices.get index) (chain.history index.val) (chain.history (index.val + 1)) :=
  match chain with
  | .nil => fun index ↦ Fin.elim0 index
  | .cons head tail => fun index ↦ match index with
    | ⟨0, _⟩ => by
      simpa only [history, first, List.get_eq_getElem, List.getElem_cons_zero] using head
    | ⟨index + 1, bounded⟩ => tail.link ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

inductive Plan (timing : SysParams) (callees : Callees) :
    Environment → Nat → List Event → SysProg → List Event → Type where
  | skip {env offset before} : Plan timing callees env offset before .skip []
  | primitive {env offset before} (op : SysOp) :
      Plan timing callees env offset before (.op op) (carry env offset before op)
  | sequence {env offset before middle after a b}
      (first : Plan timing callees env offset before a middle)
      (second : Plan timing callees env offset middle b after) :
      Plan timing callees env offset before (.seq a b) after
  | guarded {env offset before after bands body}
      (boundary : Receipt timing env offset before bands body)
      (child : Plan timing callees env offset [] body after) :
      Plan timing callees env offset before (.guard bands body) []
  | loop {env offset before after binder lo hi period body}
      (states : Nat → List Event) (first : states 0 = before)
      (last : states (hi.eval env - lo.eval env) = after)
      (children : ∀ j ∈ List.range (hi.eval env - lo.eval env), Plan timing callees
        (bind env binder (lo.eval env + j)) (offset + j * period.toNs env)
        (states j) body (states (j + 1))) :
      Plan timing callees env offset before (.forRange binder lo hi period body) after
  | call {env offset before name args time}
      (proved : callees name (args.map (fun arg ↦ arg.eval env)) (offset + time.toNs env)) :
      Plan timing callees env offset before (.call name args time) []

def buildChain {step : Nat → List Event → List Event → Type}
    (child : ∀ i before, Option (Σ after, step i before after)) :
    (indices : List Nat) → (before : List Event) → Option (Σ after, Chain step indices before after)
  | [], before => some ⟨before, .nil⟩
  | i :: rest, before => do
    let ⟨middle, first⟩ ← child i before
    let ⟨after, second⟩ ← buildChain child rest middle
    return ⟨after, .cons first second⟩

/-- Each guard body is traversed once; choices are not enumerated. Opaque call proofs are
supplied by the local registry. Symbolic loop proofs can directly use `Plan.loop` and `Chain`.
The executable builder instantiates finite loops at its supplied environment.
-/
def build (timing : SysParams) (callees : Callees)
    (calls : ∀ name args start, Option (PLift (callees name args start)))
    (env : Environment) (offset : Nat) (before : List Event) :
    (program : SysProg) →
      Option (Σ after : List Event, Plan timing callees env offset before program after)
  | .skip => some ⟨[], .skip⟩
  | .op op => some ⟨carry env offset before op, .primitive op⟩
  | .seq a b => do
    let ⟨middle, first⟩ ← build timing callees calls env offset before a
    let ⟨after, second⟩ ← build timing callees calls env offset middle b
    return ⟨after, .sequence first second⟩
  | .guard bands body => do
    let boundary ← receipt timing env offset before bands body
    let ⟨_, child⟩ ← build timing callees calls env offset [] body
    return ⟨[], .guarded boundary child⟩
  | .forRange binder lo hi period body => do
    let ⟨after, children⟩ ← buildChain (fun j first ↦ build timing callees calls
      (bind env binder (lo.eval env + j)) (offset + j * period.toNs env) first body)
      (List.range (hi.eval env - lo.eval env)) before
    return ⟨after, .loop children.history children.first (by simpa using children.last)
      (fun j member ↦ by
        have link := children.link ⟨j, by simpa using List.mem_range.mp member⟩
        simpa using link)⟩
  | .call name args time => do
    let localProof ← calls name (args.map (fun arg ↦ arg.eval env)) (offset + time.toNs env)
    return ⟨[], .call localProof.down⟩
termination_by program => sizeOf program

theorem suffix_append {first middle after left right : List Event}
    (a : middle.IsSuffix (first ++ left)) (b : after.IsSuffix (middle ++ right)) :
    after.IsSuffix (first ++ (left ++ right)) := by
  obtain ⟨front, equal⟩ := a
  obtain ⟨suffix, joined⟩ := b
  refine ⟨front ++ suffix, ?_⟩
  rw [List.append_assoc, joined, ← List.append_assoc, equal, List.append_assoc]

theorem Chain.trailing {step : Nat → List Event → List Event → Type}
    (language : Nat → Language)
    (sound : ∀ i before after, step i before after →
      ∀ trace, language i trace → after.IsSuffix (before ++ trace))
    {indices : List Nat} {before after : List Event} (chain : Chain step indices before after)
    (trace : List Event) (permitted : trips language indices trace) :
    after.IsSuffix (before ++ trace) := by
  induction chain generalizing trace with
  | nil => cases permitted; exact ⟨[], by simp⟩
  | cons head tail ih =>
    obtain ⟨a, b, first, second, rfl⟩ := permitted
    exact suffix_append (sound _ _ _ head a first) (ih b second)

theorem range_trailing (language : Nat → Language) (states : Nat → List Event)
    (start count : Nat)
    (sound : ∀ i ∈ List.range' start count, ∀ trace, language i trace →
      (states (i + 1)).IsSuffix (states i ++ trace))
    (trace : List Event) (permitted : trips language (List.range' start count) trace) :
    (states (start + count)).IsSuffix (states start ++ trace) := by
  induction count generalizing start trace with
  | zero => cases permitted; exact ⟨[], by simp⟩
  | succ count ih =>
    rw [List.range'_succ] at permitted sound
    obtain ⟨a, b, first, second, rfl⟩ := permitted
    have tail := ih (start + 1)
      (fun i member ↦ sound i (by simp [member])) b second
    have result := suffix_append (sound start (by simp) a first) tail
    simpa only [Nat.add_assoc, Nat.add_comm 1] using result

/-- Trailing transfers are actual executed occurrences in every permitted path. A skipped
guard or opaque call cannot donate speculative selector traffic to its continuation.
-/
theorem Plan.trailing {timing : SysParams} {callees : Callees} (calls : CallLanguages)
    (program : SysProg) {env : Environment} {offset : Nat} {before after : List Event}
    (plan : Plan timing callees env offset before program after)
    (trace : List Event) (permitted : paths calls env offset program trace) :
    after.IsSuffix (before ++ trace) := by
  induction program generalizing env offset before after trace with
  | skip => cases plan; exact ⟨before ++ trace, by simp⟩
  | op op =>
    cases plan
    cases permitted
    unfold carry
    split
    · exact ⟨[], rfl⟩
    · exact ⟨before ++ [⟨env, offset, op⟩], by simp⟩
  | seq a b ia ib =>
    cases plan with
    | sequence first second =>
      obtain ⟨left, right, leftPath, rightPath, rfl⟩ := permitted
      exact suffix_append (ia first left leftPath) (ib second right rightPath)
  | guard bands body ih => cases plan; exact ⟨before ++ trace, by simp⟩
  | forRange binder lo hi period body ih =>
    cases plan with
    | loop states first last children =>
      have result := range_trailing _ states 0 (hi.eval env - lo.eval env)
        (fun i member ↦ ih (children i (by simpa [List.range_eq_range'] using member)))
        trace (by simpa only [paths, List.range_eq_range'] using permitted)
      simpa only [Nat.zero_add, first, last] using result
  | call name args time => cases plan; exact ⟨before ++ trace, by simp⟩

theorem Receipt.selector_suffix {timing : SysParams} {env : Environment} {offset : Nat}
    {before : List Event} {bands : List RecordBand} {body : SysProg}
    (boundary : Receipt timing env offset before bands body) :
    (before.drop boundary.dropped).IsSuffix before :=
  ⟨before.take boundary.dropped, List.take_append_drop _ _⟩

/-- The original executor itself respects the fence, including opaque descendants. This is
not a check against a rewritten or filtered body. Only successful physical execution supplies
outputs; every output's fresh trace starts after every selected transfer has completed.
-/
theorem Receipt.actual_body {α : Type*} {timing : SysParams} {env : Environment} {offset : Nat}
    {before : List Event} {bands : List RecordBand} {body : SysProg}
    (boundary : Receipt timing env offset before bands body)
    (original : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (state : FormalRV.QParamPPM.Instrument.State (α × List Event))
    (outputs : List (FormalRV.QParamPPM.Instrument.State α))
    (success : execute original gadgets globals fuel env offset body
      (SystemInstrumentTransport.stateMap Prod.fst state) = .ok outputs) :
    ∃ delta : List (FormalRV.QParamPPM.Instrument.State (α × List Event)),
      execute (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset body
        state = .ok (delta.map (SystemInstrumentTransport.stateMap (prepend state.quantum.2))) ∧
      (∀ next ∈ delta, ∀ selector ∈ before.drop boundary.dropped,
        ∀ event ∈ next.quantum.2, selector.start +
          opHoldNsAt timing selector.environment selector.instruction.kind ≤ event.start) ∧
      delta.map (SystemInstrumentTransport.stateMap Prod.fst) = outputs := by
  obtain ⟨delta, ran, after, projected⟩ := SystemScheduleFloor.checked_delta _ original gadgets
    globals fuel env offset body boundary.fence state outputs success
  refine ⟨delta, ran, ?_, projected⟩
  intro next member selector selected event executed
  exact (SystemGuardAssembly.event_finish_le timing _ selector selected).trans
    (after next member event executed)

#verify_clean receipt
#verify_clean Chain.first
#verify_clean Chain.last
#verify_clean Chain.link
#verify_clean buildChain
#verify_clean build
#verify_clean suffix_append
#verify_clean Chain.trailing
#verify_clean range_trailing
#verify_clean Plan.trailing
#verify_clean Receipt.selector_suffix
#verify_clean Receipt.actual_body
end FormalRV.QParamSpecSys.SystemGuardProgram
