import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
Linear provenance for the exact, indexed physical trace used by the resource certificate.
The state has no ownership ledger, resource counter, route state or second timing model.
Only an actual magic request mints a token; destruction of a token never releases qubits.

Claims mark opaque quantum regions. This module proves their producer provenance, readiness
and one-use discipline, not their quantum meaning. A compiler adapter must independently
recognize each complete source-linked region before a claim can support a source theorem.
CCZ delivery/disposal is supported, but CCZ consumer claims are deliberately refused.

The transition runner supports chunking with a global cursor. Complete admission also audits
the finite witnesses against the original trace: actual producers, untouched pre-use intervals
and unique identities. The audit is a provenance check, not another resource interpreter.
-/

namespace FormalRV.QParamSpecSys.MagicUse

open FormalRV.System.SysProg

inductive Species where
  | t
  | ccz
  /-- `|AutoCCZ>`, nine blocks (`request_magic state=|AutoCCZ>`, tag 2).  Appended at the end. -/
  | autoCcz
  deriving DecidableEq, Repr

def Species.tag : Species → Nat
  | .t => 0
  | .ccz => 1
  | .autoCcz => 2

def speciesOf : Nat → Option Species
  | 0 => some .t
  | 1 => some .ccz
  | 2 => some .autoCcz
  | _ => none

structure Token where
  producer : Nat
  species : Species
  port : List Lifetimes.Key
  readyAt : Nat
  deriving DecidableEq, Repr

structure Claim where
  producer : Nat
  species : Species
  port : List Lifetimes.Key
  begin : Nat
  endExclusive : Nat
  deriving DecidableEq, Repr

structure Reservation where
  claim : Claim
  token : Token
  deriving DecidableEq, Repr

structure State where
  next : Nat := 0
  available : List Token := []
  reserved : List Reservation := []
  completed : List Reservation := []
  deriving DecidableEq, Repr

def opEnd (timing : SysParams) (env : String → Nat) (op : SysOp) : Nat :=
  Time.toNs env op.startAt + opHoldNsAt timing env op.kind

def overlaps (left right : List Lifetimes.Key) : Bool := left.any right.contains

/-- These events cannot occur on a port locked to an unfinished claimed region. -/
def hardKeys (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op ++
    Lifetimes.releasedKeys env op ++
    (match op.kind with
    | .requestMagic _ => Lifetimes.usedKeys env op
    | .requestAncilla _ | .releaseAncilla _ | .gate1q _ | .gate2q _ | .measure _ |
        .route | .decodeSyndrome _ | .decodeSyndromeInput _ _ |
        .pauliFrameUpdate | .idleExtract _ _ |
        .ppmRotate _ _ _ _ | .ppmRotateNeg _ _ _ _ => [])

/-- Frames and opaque quantum services are touches too. Routes and decoding are neutral. -/
def quantumKeys (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  match op.kind with
  | .gate1q _ | .gate2q _ | .measure _ | .pauliFrameUpdate | .idleExtract _ _ |
      .ppmRotate _ _ _ _ | .ppmRotateNeg _ _ _ _ => Lifetimes.usedKeys env op
  | .requestAncilla _ | .releaseAncilla _ | .requestMagic _ | .route |
      .decodeSyndrome _ | .decodeSyndromeInput _ _ => []

def invalidationKeys (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  hardKeys env op ++ quantumKeys env op

def untouched (env : String → Nat) (op : SysOp) (token : Token) : Bool :=
  !overlaps token.port (invalidationKeys env op)

/-- Exact output order and width are retained. A joint CCZ port is not split into T ports. -/
def mint (timing : SysParams) (env : String → Nat) (index : Nat) (op : SysOp) :
    Option (List Token) :=
  match op.kind with
  | .requestMagic tag => do
      let species ← speciesOf tag
      let port := Lifetimes.keysOf env 1 op.qubits
      if port.isEmpty || !Lifetimes.unique port then none else
        some [⟨index, species, port, opEnd timing env op⟩]
  | .requestAncilla _ | .releaseAncilla _ | .gate1q _ | .gate2q _ | .measure _ |
      .route | .decodeSyndrome _ | .decodeSyndromeInput _ _ |
      .pauliFrameUpdate | .idleExtract _ _ |
      .ppmRotate _ _ _ _ | .ppmRotateNeg _ _ _ _ => some []

def tokenMatches (claim : Claim) (token : Token) : Bool :=
  claim.producer == token.producer && claim.species == token.species &&
    claim.port == token.port

def claimShape (length : Nat) (claim : Claim) : Bool :=
  claim.species == .t && claim.producer < claim.begin &&
    claim.begin < claim.endExclusive && claim.endExclusive ≤ length &&
    !claim.port.isEmpty && Lifetimes.unique claim.port

/-- A completed region spends its reservation permanently, without changing physical ownership. -/
def closeAt (state : State) : State :=
  { state with
    reserved := state.reserved.filter fun item => item.claim.endExclusive != state.next
    completed := state.completed ++
      state.reserved.filter fun item => item.claim.endExclusive == state.next }

def reserve (length time : Nat) (state : State) (claim : Claim) : Option State := do
  if !claimShape length claim || claim.begin != state.next ||
      state.reserved.any (fun item => overlaps claim.port item.token.port) then none else
  let token ← state.available.find? (tokenMatches claim)
  if token.readyAt ≤ time then
    some { state with
      available := state.available.filter fun item => item.producer != token.producer
      reserved := state.reserved ++ [⟨claim, token⟩] }
  else none

def openAt (length time : Nat) (claims : List Claim) (state : State) : Option State :=
  (claims.filter fun claim => claim.begin == state.next).foldlM
    (reserve length time) state

/-- Unknown touches destroy available provenance; hard events cannot overlap a reservation. -/
def operate (timing : SysParams) (env : String → Nat) (index : Nat)
    (state : State) (op : SysOp) : Option State := do
  if state.reserved.any (fun item => overlaps item.token.port (hardKeys env op)) then none else
  let fresh ← mint timing env index op
  some { state with available := state.available.filter (untouched env op) ++ fresh }

def stepBody (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) (state : State) (op : SysOp) : Option State := do
  if (trace)[state.next]? != some op then none else
  let opened ← openAt trace.length (Time.toNs env op.startAt) claims (closeAt state)
  operate timing env state.next opened op

/-- A chunk must contain the actual operations at the incoming global cursor. -/
def step (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) (state : State) (op : SysOp) : Option State :=
  (stepBody timing env trace claims state op).map fun result =>
    { result with next := state.next + 1 }

def run (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) : List SysOp → State → Option State
  | [], state => some state
  | op :: rest, state => (step timing env trace claims state op).bind
      (run timing env trace claims rest)

/-- A witness is checked against the actual producer, not an alleged origin supplied by a user. -/
def origin (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (token : Token) : Bool :=
  match (trace)[token.producer]? with
  | none => false
  | some op => op.kind == .requestMagic token.species.tag &&
      token.port == Lifetimes.keysOf env 1 op.qubits &&
      token.readyAt == opEnd timing env op && !token.port.isEmpty &&
      Lifetimes.unique token.port

/-- Only the interval after delivery and before reservation must leave a token untouched. -/
def cleanUntil (env : String → Nat) (trace : List SysOp) (token : Token) (stop : Nat) : Bool :=
  trace.zipIdx.all fun entry =>
    if token.producer < entry.2 && entry.2 < stop then untouched env entry.1 token else true

def reservedClean (env : String → Nat) (trace : List SysOp) (claim : Claim) : Bool :=
  trace.zipIdx.all fun entry =>
    if claim.begin ≤ entry.2 && entry.2 < claim.endExclusive then
      !overlaps claim.port (hardKeys env entry.1) else true

def useValid (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (item : Reservation) : Bool :=
  origin timing env trace item.token && tokenMatches item.claim item.token &&
    claimShape trace.length item.claim && cleanUntil env trace item.token item.claim.begin &&
    reservedClean env trace item.claim &&
    (match (trace)[item.claim.begin]? with
    | none => false
    | some first => item.token.readyAt ≤ Time.toNs env first.startAt)

def allTokens (state : State) : List Token :=
  state.available ++ state.reserved.map Reservation.token ++ state.completed.map Reservation.token

/-- Independent finite provenance obligations; no resource acceptance is inferred here. -/
def audit (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) (state : State) : Bool :=
  state.next == trace.length && state.reserved.isEmpty &&
    state.available.all (fun token => origin timing env trace token &&
      token.producer < state.next && cleanUntil env trace token state.next) &&
    state.completed.all (useValid timing env trace) &&
    decide ((allTokens state).map Token.producer).Nodup &&
    decide ((state.completed.map Reservation.claim).Perm claims)

structure Certificate (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) where
  traversed : State
  execution : run timing env trace claims trace {} = some traversed
  final : State
  closed : final = closeAt traversed
  checked : audit timing env trace claims final = true

def certify (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) : Option (Certificate timing env trace claims) :=
  match execution : run timing env trace claims trace {} with
  | none => none
  | some traversed =>
      let final := closeAt traversed
      if checked : audit timing env trace claims final = true then
        some ⟨traversed, execution, final, rfl, checked⟩
      else none

def check (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) : Option State :=
  (certify timing env trace claims).map Certificate.final

theorem origin_sound {timing : SysParams} {env : String → Nat} {trace : List SysOp}
    {token : Token} (accepted : origin timing env trace token = true) :
    ∃ op, (trace)[token.producer]? = some op ∧ op.kind = .requestMagic token.species.tag ∧
      token.port = Lifetimes.keysOf env 1 op.qubits ∧
      token.readyAt = opEnd timing env op ∧ token.port ≠ [] ∧ token.port.Nodup := by
  cases found : (trace)[token.producer]? with
  | none => simp [origin, found] at accepted
  | some op =>
      simp only [origin, found, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, Lifetimes.unique, decide_eq_true_eq] at accepted
      exact ⟨op, rfl, accepted.1.1.1.1, accepted.1.1.1.2, accepted.1.1.2,
        accepted.1.2, accepted.2⟩

theorem step_cursor {timing : SysParams} {env : String → Nat} {trace : List SysOp}
    {claims : List Claim} {before after : State} {op : SysOp}
    (accepted : step timing env trace claims before op = some after) :
    after.next = before.next + 1 := by
  unfold step at accepted
  cases result : stepBody timing env trace claims before op with
  | none => simp [result] at accepted
  | some result =>
      simp only [result, Option.map_some, Option.some.injEq] at accepted
      exact congrArg State.next accepted.symm

theorem run_append (timing : SysParams) (env : String → Nat) (trace : List SysOp)
    (claims : List Claim) (left right : List SysOp) (state : State) :
    run timing env trace claims (left ++ right) state =
      (run timing env trace claims left state).bind (run timing env trace claims right) := by
  induction left generalizing state with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, run]
      cases result : step timing env trace claims state op with
      | none => rfl
      | some next => exact ih next

theorem run_cursor {timing : SysParams} {env : String → Nat} {trace chunk : List SysOp}
    {claims : List Claim} {before after : State}
    (accepted : run timing env trace claims chunk before = some after) :
    after.next = before.next + chunk.length := by
  induction chunk generalizing before with
  | nil => cases Option.some.inj accepted; simp
  | cons op rest ih =>
      simp only [run] at accepted
      cases stepped : step timing env trace claims before op with
      | none => simp [stepped] at accepted
      | some next =>
          simp only [stepped, Option.bind_some] at accepted
          have middle := step_cursor stepped
          have tail := ih accepted
          simp only [List.length_cons]
          omega

theorem tokenMatches_sound {claim : Claim} {token : Token}
    (accepted : tokenMatches claim token = true) :
    claim.producer = token.producer ∧ claim.species = token.species ∧
      claim.port = token.port := by
  simpa only [tokenMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] using accepted

theorem claimShape_sound {length : Nat} {claim : Claim}
    (accepted : claimShape length claim = true) :
    claim.species = .t ∧ claim.producer < claim.begin ∧
      claim.begin < claim.endExclusive ∧ claim.endExclusive ≤ length ∧
      claim.port ≠ [] ∧ claim.port.Nodup := by
  simpa only [claimShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, Lifetimes.unique, and_assoc] using accepted

theorem cleanUntil_untouched {env : String → Nat} {trace : List SysOp} {token : Token}
    {stop index : Nat} {op : SysOp} (accepted : cleanUntil env trace token stop = true)
    (member : (op, index) ∈ trace.zipIdx) (afterProducer : token.producer < index)
    (beforeStop : index < stop) : untouched env op token = true := by
  have point := List.all_eq_true.mp accepted (op, index) member
  simpa [afterProducer, beforeStop] using point

theorem reservedClean_no_hard_overlap {env : String → Nat} {trace : List SysOp}
    {claim : Claim} {index : Nat} {op : SysOp}
    (accepted : reservedClean env trace claim = true)
    (member : (op, index) ∈ trace.zipIdx) (afterBegin : claim.begin ≤ index)
    (beforeEnd : index < claim.endExclusive) : overlaps claim.port (hardKeys env op) = false := by
  have point := List.all_eq_true.mp accepted (op, index) member
  simpa [afterBegin, beforeEnd] using point

theorem useValid_fields {timing : SysParams} {env : String → Nat} {trace : List SysOp}
    {item : Reservation} (accepted : useValid timing env trace item = true) :
    origin timing env trace item.token = true ∧ tokenMatches item.claim item.token = true ∧
      claimShape trace.length item.claim = true ∧
      cleanUntil env trace item.token item.claim.begin = true ∧
      reservedClean env trace item.claim = true ∧
      ∃ first, (trace)[item.claim.begin]? = some first ∧
        item.token.readyAt ≤ Time.toNs env first.startAt := by
  simp only [useValid, Bool.and_eq_true] at accepted
  refine ⟨accepted.1.1.1.1.1, accepted.1.1.1.1.2, accepted.1.1.1.2,
    accepted.1.1.2, accepted.1.2, ?_⟩
  cases found : (trace)[item.claim.begin]? with
  | none => simp [found] at accepted
  | some first => exact ⟨first, rfl, by simpa [found] using accepted.2⟩

theorem audit_fields {timing : SysParams} {env : String → Nat} {trace : List SysOp}
    {claims : List Claim} {state : State}
    (accepted : audit timing env trace claims state = true) :
    state.next = trace.length ∧ state.reserved = [] ∧
      state.available.all (fun token => origin timing env trace token &&
        token.producer < state.next && cleanUntil env trace token state.next) = true ∧
      state.completed.all (useValid timing env trace) = true ∧
      ((allTokens state).map Token.producer).Nodup ∧
      (state.completed.map Reservation.claim).Perm claims := by
  simp only [audit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  have returned : state.reserved = [] := by
    cases found : state.reserved with
    | nil => rfl
    | cons item rest => simp [found] at accepted
  exact ⟨accepted.1.1.1.1.1, returned, accepted.1.1.1.2, accepted.1.1.2,
    accepted.1.2, accepted.2⟩

theorem Certificate.completed_valid {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {item : Reservation}
    (member : item ∈ certificate.final.completed) : useValid timing env trace item = true :=
  List.all_eq_true.mp (audit_fields certificate.checked).2.2.2.1 item member

theorem Certificate.claim_coverage {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) :
    (certificate.final.completed.map Reservation.claim).Perm claims :=
  (audit_fields certificate.checked).2.2.2.2.2

/-- Every requested claim is accounted for; an out-of-range or never-opened claim cannot vanish. -/
theorem Certificate.claim_completed {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {claim : Claim}
    (member : claim ∈ claims) :
    ∃ item ∈ certificate.final.completed, item.claim = claim := by
  have recorded := certificate.claim_coverage.mem_iff.mpr member
  exact List.mem_map.mp recorded

/-- The complete earlier producer, its entire output and its completion precede the actual use. -/
theorem Certificate.claim_origin_ready {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {claim : Claim}
    (member : claim ∈ claims) :
    ∃ producer first, (trace)[claim.producer]? = some producer ∧
      (trace)[claim.begin]? = some first ∧ producer.kind = .requestMagic 0 ∧
      claim.port = Lifetimes.keysOf env 1 producer.qubits ∧
      opEnd timing env producer ≤ Time.toNs env first.startAt ∧
      claim.producer < claim.begin ∧ claim.species = .t := by
  obtain ⟨item, recorded, same⟩ := certificate.claim_completed member
  obtain ⟨ho, hm, hs, _, _, first, hf, ready⟩ :=
    useValid_fields (certificate.completed_valid recorded)
  obtain ⟨op, atProducer, kind, port, finish, _, _⟩ := origin_sound ho
  obtain ⟨idMatch, speciesMatch, portMatch⟩ := tokenMatches_sound hm
  have shape := claimShape_sound hs
  subst claim
  refine ⟨op, first, ?_, hf, ?_, portMatch.trans port, ?_, shape.2.1, shape.1⟩
  · simpa only [idMatch] using atProducer
  · rw [← speciesMatch, shape.1] at kind
    exact kind
  · simpa only [finish] using ready

theorem Certificate.claim_no_hard_overlap {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {claim : Claim}
    (member : claim ∈ claims) {op : SysOp} {index : Nat}
    (actual : (op, index) ∈ trace.zipIdx) (afterBegin : claim.begin ≤ index)
    (beforeEnd : index < claim.endExclusive) : overlaps claim.port (hardKeys env op) = false := by
  obtain ⟨item, recorded, same⟩ := certificate.claim_completed member
  have valid := useValid_fields (certificate.completed_valid recorded)
  rw [same] at valid
  exact reservedClean_no_hard_overlap valid.2.2.2.2.1 actual afterBegin beforeEnd

theorem Certificate.tokens_unique {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) :
    ((allTokens certificate.final).map Token.producer).Nodup :=
  (audit_fields certificate.checked).2.2.2.2.1

/-- Producer ordinals in the supplied claims are unique, including identical duplicate claims. -/
theorem Certificate.claims_unique {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) :
    (claims.map Claim.producer).Nodup := by
  have whole := certificate.tokens_unique
  simp only [allTokens, List.map_append, List.map_map] at whole
  have completed : (certificate.final.completed.map
      (fun item => item.token.producer)).Nodup :=
    (List.nodup_append.mp whole).2.1
  have same : certificate.final.completed.map (fun item => item.token.producer) =
      certificate.final.completed.map (fun item => item.claim.producer) := by
    apply List.map_congr_left
    intro item member
    exact (tokenMatches_sound
      (useValid_fields (certificate.completed_valid member)).2.1).1.symm
  rw [same] at completed
  have permuted := certificate.claim_coverage.map Claim.producer
  exact permuted.nodup_iff.mp (by simpa only [List.map_map] using completed)

theorem Certificate.available_valid {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {token : Token}
    (member : token ∈ certificate.final.available) :
    origin timing env trace token = true ∧ token.producer < trace.length ∧
      cleanUntil env trace token trace.length = true := by
  have fields := audit_fields certificate.checked
  have good := List.all_eq_true.mp fields.2.2.1 token member
  rw [fields.1] at good
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using good

theorem Certificate.invalidated_unavailable {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {token : Token}
    {op : SysOp} {index : Nat} (actual : (op, index) ∈ trace.zipIdx)
    (afterProducer : token.producer < index) (beforeEnd : index < trace.length)
    (invalidated : overlaps token.port (invalidationKeys env op) = true) :
    token ∉ certificate.final.available := by
  intro member
  have clean := (certificate.available_valid member).2.2
  have unchanged := cleanUntil_untouched clean actual afterProducer beforeEnd
  simp [untouched, invalidated] at unchanged

theorem Certificate.claim_preuse_untouched {timing : SysParams} {env : String → Nat}
    {trace : List SysOp} {claims : List Claim}
    (certificate : Certificate timing env trace claims) {claim : Claim}
    (member : claim ∈ claims) {op : SysOp} {index : Nat}
    (actual : (op, index) ∈ trace.zipIdx) (afterProducer : claim.producer < index)
    (beforeUse : index < claim.begin) :
    overlaps claim.port (invalidationKeys env op) = false := by
  obtain ⟨item, recorded, same⟩ := certificate.claim_completed member
  have valid := useValid_fields (certificate.completed_valid recorded)
  have matching := tokenMatches_sound valid.2.1
  subst claim
  have clean := cleanUntil_untouched valid.2.2.2.1 actual
    (matching.1 ▸ afterProducer) beforeUse
  simpa only [untouched, Bool.not_eq_true', ← matching.2.2] using clean

theorem operate_reserved_refused (timing : SysParams) (env : String → Nat)
    (index : Nat) (state : State) (op : SysOp)
    (overlap : state.reserved.any
      (fun item => overlaps item.token.port (hardKeys env op)) = true) :
    operate timing env index state op = none := by
  simp [operate, overlap]

/-- These two certificate components share the exact list by construction. -/
structure ResourceCertificate (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (factories : List VerifiedResources.FactoryFootprint)
    (dataWidth : Nat) (program : SysProg) (claims : List Claim) where
  resources : VerifiedResources.Certificate timing env supply factories dataWidth program
  provenance : Certificate timing env resources.ops claims

theorem ResourceCertificate.prefix_qubits_fit {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg} {claims : List Claim}
    (certificate : ResourceCertificate timing env supply factories dataWidth program claims)
    (headOps tailOps : List SysOp) (split : certificate.resources.ops = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing env headOps
      (Lifetimes.initial (VerifiedResources.dataInputs dataWidth)) = some mid) :
    mid.live.length ≤ supply.qubits :=
  VerifiedResources.prefix_qubits_fit certificate.resources headOps tailOps split mid prefixRun

#verify_clean origin_sound
#verify_clean step_cursor
#verify_clean run_append
#verify_clean run_cursor
#verify_clean tokenMatches_sound
#verify_clean claimShape_sound
#verify_clean cleanUntil_untouched
#verify_clean reservedClean_no_hard_overlap
#verify_clean useValid_fields
#verify_clean audit_fields
#verify_clean Certificate.completed_valid
#verify_clean Certificate.claim_coverage
#verify_clean Certificate.claim_completed
#verify_clean Certificate.claim_origin_ready
#verify_clean Certificate.claim_no_hard_overlap
#verify_clean Certificate.tokens_unique
#verify_clean Certificate.claims_unique
#verify_clean Certificate.available_valid
#verify_clean Certificate.invalidated_unavailable
#verify_clean Certificate.claim_preuse_untouched
#verify_clean operate_reserved_refused
#verify_clean ResourceCertificate.prefix_qubits_fit

end FormalRV.QParamSpecSys.MagicUse
