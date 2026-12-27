import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Routing and classical-record protocol for system traces

This module checks routing and classical-record discipline for the same finite trace checked by
`Lifetimes`. It defines `Record`, `Route` and `State`, the readiness tests `rawReady`, `controlReady`,
`frameReady` and `routeReady`, the transition `validStep`, `advance`, `step` and `run`, `complete`, and
`check`. It proves `run_sound` for the `Execution` relation and the guarantees
`gate_has_ready_route`, `decode_has_ready_inputs`, `frame_inputs_are_decoded` and
`frame_has_decoded_inputs`.

## Rules

Every two-qubit gate needs a completed route containing both operands. A release, fresh allocation or
overlapping route invalidates the previous route capability. Syndrome outputs stay pending until an
explicit decoder reads them, and syndrome-controlled operations wait for decoding to finish. The final
check refuses orphan syndrome outputs. Measurement does not release a qubit.

## Scope

This is a protocol certificate, not a proof that a measured operator is the requested stabilizer or
that a decoder corrects physical faults. Input classical records are an explicit caller premise. Record
overwrites and symbolic synthesis are refused. Calls, loops and runtime guards use the same fail-closed
flattening boundary as the allocation checker; no body projection is certified.
-/

namespace FormalRV.QParamSpecSys.Protocol

open FormalRV.System.SysProg FormalRV.QEC.Parametric

abbrev RecordKey := CReg × Nat

structure Record where
  key : RecordKey
  readyAt : Nat
  decodedAt : Option Nat
  deriving DecidableEq, Repr

structure Route where
  keys : List Lifetimes.Key
  readyAt : Nat
  deriving DecidableEq, Repr

structure State where
  records : List Record
  routes : List Route
  lastStart : Nat
  deriving DecidableEq, Repr

def bandKeys (env : String → Nat) (b : RecordBand) : List RecordKey :=
  (List.range (b.lenOf env)).map fun i ↦ (b.reg, b.base.eval env + i)

def recordKeys (env : String → Nat) (bs : List RecordBand) : List RecordKey :=
  bs.flatMap (bandKeys env)

def bandsValid (env : String → Nat) (bs : List RecordBand) : Bool :=
  bs.all (fun b ↦ !(bandKeys env b).isEmpty) && decide (recordKeys env bs).Nodup

def rawReady (s : State) (t : Nat) (k : RecordKey) : Bool :=
  s.records.any fun r ↦ r.key == k && r.readyAt ≤ t

def controlReady (s : State) (t : Nat) (k : RecordKey) : Bool :=
  s.records.any fun r ↦ r.key == k && r.readyAt ≤ t &&
    (k.1 == .c || r.decodedAt.any (fun endTime ↦ endTime ≤ t))

/-- Logical frame corrections use decoded measurements in either record register.
Explicit classical inputs are supplied ready by the caller through `initial`. -/
def frameReady (s : State) (t : Nat) (k : RecordKey) : Bool :=
  s.records.any fun r ↦ r.key == k && r.readyAt ≤ t &&
    r.decodedAt.any (fun endTime ↦ endTime ≤ t)

def routeReady (s : State) (t : Nat) (ks : List Lifetimes.Key) : Bool :=
  s.routes.any fun r ↦ r.readyAt ≤ t && ks.all r.keys.contains

def routeOK (env : String → Nat) (s : State) (o : SysOp) : Bool :=
  let ks := Lifetimes.keysOf env 1 o.qubits
  match o.kind with
  | .gate2q _ => ks.length == 2 && Lifetimes.unique ks &&
      routeReady s (Time.toNs env o.startAt) ks
  | .route => 2 ≤ ks.length && Lifetimes.unique ks && Lifetimes.validSites env 1 o.qubits
  | _ => true

def recordsOK (env : String → Nat) (s : State) (o : SysOp) : Bool :=
  let reads := recordKeys env o.reads
  let writes := recordKeys env o.writes
  let t := Time.toNs env o.startAt
  bandsValid env o.reads && bandsValid env o.writes &&
    (!o.adaptive || !reads.isEmpty) &&
    writes.all (fun k ↦ !s.records.any (fun r ↦ r.key == k)) &&
    (match o.kind with
     | .pauliFrameUpdate => writes.isEmpty && reads.all (frameReady s t)
     | .decodeSyndrome rounds =>
         0 < rounds.eval env && !reads.isEmpty && writes.isEmpty && reads.all (rawReady s t)
     | .decodeSyndromeInput rounds input =>
         0 < input.eval env && 0 < rounds.eval env && !reads.isEmpty && writes.isEmpty &&
           reads.all (rawReady s t)
     | .measure _ => !writes.isEmpty &&
         writes.length == (Lifetimes.keysOf env 1 o.qubits).length &&
           reads.all (controlReady s t)
     | .idleExtract patches rounds =>
         0 < patches.eval env && 0 < rounds.eval env && !writes.isEmpty && reads.isEmpty &&
           writes.all (fun k ↦ k.1 == .syndrome)
     | .ppmRotate _ _ _ _ | .ppmRotateNeg _ _ _ _ => false
     | _ => writes.isEmpty && reads.all (controlReady s t))

def validStep (env : String → Nat) (s : State) (o : SysOp) : Bool :=
  routeOK env s o && recordsOK env s o && s.lastStart ≤ Time.toNs env o.startAt

def advance (P : SysParams) (env : String → Nat) (s : State) (o : SysOp) : State :=
  let t := Time.toNs env o.startAt
  let finish := t + opHoldNsAt P env o.kind
  let reads := recordKeys env o.reads
  let records := match o.kind with
    | .decodeSyndrome _ | .decodeSyndromeInput _ _ => s.records.map fun r ↦
        if reads.contains r.key then { r with decodedAt := some finish } else r
    | _ => s.records ++ (recordKeys env o.writes).map (fun k ↦ ⟨k, finish, none⟩)
  let invalidated := Lifetimes.releasedKeys env o ++ Lifetimes.allocationKeys env o ++
    Lifetimes.workspaceKeys env o ++
    (match o.kind with | .route => Lifetimes.keysOf env 1 o.qubits | _ => [])
  let kept := s.routes.filter fun r ↦ !r.keys.any invalidated.contains
  let routes := match o.kind with
    | .route => kept ++ [⟨Lifetimes.keysOf env 1 o.qubits, finish⟩]
    | _ => kept
  ⟨records, routes, t⟩

def step (P : SysParams) (env : String → Nat) (s : State) (o : SysOp) : Option State :=
  if validStep env s o then some (advance P env s o) else none

def run (P : SysParams) (env : String → Nat) : List SysOp → State → Option State
  | [], s => some s
  | o :: os, s => (step P env s o).bind (run P env os)

def complete (s : State) : Bool :=
  s.records.all fun r ↦ r.key.1 != .syndrome || r.decodedAt.isSome

def initial (inputs : List RecordKey) : State :=
  -- These are explicit ready classical inputs, not measurement results produced by this run.
  -- Strict whole-program certificates use no such inputs. Measurements still start undecoded.
  ⟨inputs.map (fun k ↦ ⟨k, 0, some 0⟩), [], 0⟩

/-- Closed extraction regions require a decode for every produced syndrome bit. -/
def check (P : SysParams) (env : String → Nat) (inputs : List RecordKey) (p : SysProg) :
    Option State := do
  if !(decide inputs.Nodup && inputs.all (fun k ↦ k.1 == .c)) then none
  else
    let final ← run P env (← Lifetimes.flatten p) (initial inputs)
    if complete final then some final else none

theorem step_valid {P : SysParams} {env : String → Nat} {s s' : State} {o : SysOp}
    (h : step P env s o = some s') : validStep env s o = true := by
  unfold step at h
  split at h
  · assumption
  · contradiction

theorem step_eq_advance {P : SysParams} {env : String → Nat} {s s' : State} {o : SysOp}
    (h : step P env s o = some s') : s' = advance P env s o := by
  unfold step at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

/-- The exact emitted trace has a checked state transition for every instruction. -/
inductive Execution (P : SysParams) (env : String → Nat) : State → List SysOp → State → Prop
  | nil (s : State) : Execution P env s [] s
  | cons {s final : State} {o : SysOp} {os : List SysOp}
      (valid : validStep env s o = true)
      (tail : Execution P env (advance P env s o) os final) :
      Execution P env s (o :: os) final

theorem run_sound {P : SysParams} {env : String → Nat} {s final : State} {os : List SysOp}
    (h : run P env os s = some final) : Execution P env s os final := by
  induction os generalizing s with
  | nil => cases Option.some.inj h; exact .nil _
  | cons o os ih =>
      simp only [run] at h
      cases hs : step P env s o with
      | none => simp [hs] at h
      | some next =>
          simp only [hs, Option.bind_some] at h
          have tail := ih h
          rw [step_eq_advance hs] at tail
          exact .cons (step_valid hs) tail

/-- Every accepted two-qubit gate has a completed route covering both exact operands. -/
theorem gate_has_ready_route {P : SysParams} {env : String → Nat} {s s' : State}
    {o : SysOp} {gate : Nat} (h : step P env s o = some s')
    (hk : o.kind = .gate2q gate) :
    ∃ r ∈ s.routes, r.readyAt ≤ Time.toNs env o.startAt ∧
      ∀ k ∈ Lifetimes.keysOf env 1 o.qubits, k ∈ r.keys := by
  have all := step_valid h
  simp only [validStep, Bool.and_eq_true] at all
  have hv := all.1.1
  simp only [routeOK, hk, Bool.and_eq_true] at hv
  simpa [routeReady, List.any_eq_true, List.all_eq_true] using! hv.2

/-- A decoder cannot start before the measurements producing its named input bits finish. -/
theorem decode_has_ready_inputs {P : SysParams} {env : String → Nat} {s s' : State}
    {o : SysOp} {rounds : IdxExpr} (h : step P env s o = some s')
    (hop : o.kind = .decodeSyndrome rounds) {k : RecordKey}
    (hk : k ∈ recordKeys env o.reads) :
    ∃ r ∈ s.records, r.key = k ∧ r.readyAt ≤ Time.toNs env o.startAt := by
  have all := step_valid h
  simp only [validStep, Bool.and_eq_true] at all
  have hv := all.1.2
  simp only [recordsOK, hop, Bool.and_eq_true] at hv
  have hr := List.all_eq_true.mp hv.2.2 k hk
  simpa [rawReady, List.any_eq_true] using! hr

/-- Frame inputs are decoded/ready in either register, not only in the syndrome register. -/
theorem frame_inputs_are_decoded {P : SysParams} {env : String → Nat} {s s' : State}
    {o : SysOp} (h : step P env s o = some s') (hop : o.kind = .pauliFrameUpdate)
    {k : RecordKey} (hk : k ∈ recordKeys env o.reads) :
    ∃ r ∈ s.records, r.key = k ∧ r.readyAt ≤ Time.toNs env o.startAt ∧
      ∃ finish, r.decodedAt = some finish ∧ finish ≤ Time.toNs env o.startAt := by
  have all := step_valid h
  simp only [validStep, Bool.and_eq_true] at all
  have hv := all.1.2
  simp only [recordsOK, hop, Bool.and_eq_true] at hv
  have hr := List.all_eq_true.mp hv.2.2 k hk
  simpa [frameReady, List.any_eq_true, Option.any_eq_true, and_assoc] using! hr

/-- Syndrome-controlled frame updates wait for the explicit decoder's completion time. -/
theorem frame_has_decoded_inputs {P : SysParams} {env : String → Nat} {s s' : State}
    {o : SysOp} (h : step P env s o = some s') (hop : o.kind = .pauliFrameUpdate)
    {k : RecordKey} (hk : k ∈ recordKeys env o.reads) (hreg : k.1 = .syndrome) :
    ∃ r ∈ s.records, r.key = k ∧ r.readyAt ≤ Time.toNs env o.startAt ∧
      ∃ finish, r.decodedAt = some finish ∧ finish ≤ Time.toNs env o.startAt := by
  clear hreg
  exact frame_inputs_are_decoded h hop hk

/-- Exact trace concatenation composes without rechecking against an empty protocol state. -/
theorem run_append (P : SysParams) (env : String → Nat) (a b : List SysOp) (s : State) :
    run P env (a ++ b) s = (run P env a s).bind (run P env b) := by
  induction a generalizing s with
  | nil => rfl
  | cons o os ih =>
      simp only [List.cons_append, run]
      cases hs : step P env s o with
      | none => rfl
      | some next => exact ih next

theorem check_complete {P : SysParams} {env : String → Nat} {inputs : List RecordKey}
    {p : SysProg} {s : State} (h : check P env inputs p = some s) : complete s = true := by
  unfold check at h
  split at h
  · contradiction
  · rcases Option.bind_eq_some_iff.mp h with ⟨ops, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨final, _, h⟩
    split at h
    · cases Option.some.inj h; assumption
    · contradiction

private def testParams : SysParams := ⟨1, 1, 1, 1, 1, 2, 3, 1⟩
private def testEnv : String → Nat := fun _ ↦ 0
private def testOp (kind : SysOpKind) (t : Nat) (qs : List Site)
    (writes reads : List RecordBand := []) : SysOp :=
  { kind := kind, startAt := ⟨.lit t, .ns⟩, qubits := qs, writes := writes, reads := reads }
private def pair : List Site := [Site.dataAt (.lit 0), Site.ancAt (.lit 0)]
private def syndrome : List RecordBand := [⟨.lit 0, .lit 0, .syndrome⟩]
private def route : SysOp := testOp .route 0 pair
private def gate : SysOp := testOp (.gate2q 0) 1 pair
private def measure : SysOp := testOp (.measure 0) 2 [Site.ancAt (.lit 0)] syndrome
private def decode : SysOp := testOp (.decodeSyndrome (.lit 1)) 3 [] [] syndrome
private def frame : SysOp := testOp .pauliFrameUpdate 5 [Site.dataAt (.lit 0)] [] syndrome
private def accepted (ops : List SysOp) : Bool :=
  (check testParams testEnv [] (ops.foldr (fun o p ↦ .seq (.op o) p) .skip)).isSome

#guard accepted [route, gate, measure, decode, frame]
#guard !accepted [gate, measure, decode, frame]
#guard !accepted [route, { gate with startAt := ⟨.lit 0, .ns⟩ }, measure, decode, frame]
#guard !accepted [{ route with qubits := [Site.dataAt (.lit 1), Site.ancAt (.lit 0)] },
  gate, measure, decode, frame]
#guard !accepted [route, gate, measure, frame]
#guard !accepted [route, gate, measure]
#guard !accepted [route, gate, measure, { decode with startAt := ⟨.lit 2, .ns⟩ }, frame]
#guard !accepted [route, gate, measure, decode, { frame with startAt := ⟨.lit 4, .ns⟩ }]
#guard !accepted [route, gate, measure,
  { decode with reads := [⟨.lit 1, .lit 1, .syndrome⟩] }, frame]
#guard !accepted [route, testOp (.releaseAncilla (.lit 1)) 1 [Site.ancAt (.lit 0)], gate]
#guard !accepted [route, testOp .route 1 [Site.ancAt (.lit 0), Site.dataAt (.lit 1)],
  { gate with startAt := ⟨.lit 2, .ns⟩ }]
#guard !accepted [testOp (.ppmRotate (.lit 1) (.lit 1) (.lit 1) (.lit 1)) 0 pair]
#guard !accepted [route, { gate with adaptive := true }, measure, decode, frame]

private def classical : List RecordBand := [⟨.lit 0, .lit 0, .c⟩]

theorem classical_frame_without_decode_refused :
    accepted [{measure with writes := classical}, {frame with reads := classical}] = false := by
  decide +kernel

theorem classical_frame_before_decode_finish_refused :
    accepted [{measure with writes := classical}, {decode with reads := classical},
      {frame with reads := classical, startAt := ⟨.lit 4, .ns⟩}] = false := by decide +kernel

theorem classical_frame_after_decode_accepted :
    accepted [{measure with writes := classical}, {decode with reads := classical},
      {frame with reads := classical}] = true := by decide +kernel

theorem explicit_classical_frame_input_accepted :
    (check testParams testEnv [(.c, 0)] (.op {frame with reads := classical})).isSome = true := by
  decide +kernel

#verify_clean step_valid
#verify_clean step_eq_advance
#verify_clean run_sound
#verify_clean gate_has_ready_route
#verify_clean decode_has_ready_inputs
#verify_clean frame_has_decoded_inputs
#verify_clean frame_inputs_are_decoded
#verify_clean classical_frame_without_decode_refused
#verify_clean classical_frame_before_decode_finish_refused
#verify_clean classical_frame_after_decode_accepted
#verify_clean explicit_classical_frame_input_accepted
#verify_clean run_append
#verify_clean check_complete

end FormalRV.QParamSpecSys.Protocol
