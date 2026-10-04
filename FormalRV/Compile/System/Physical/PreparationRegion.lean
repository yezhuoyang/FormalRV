import FormalRV.Compile.System.Physical.EncoderMaintenance

/-! Automatic classification of a complete local preparation region. All source operations
receive one retained role, including early check allocations, decoder traffic and retirement.
This is an instruction reconstruction certificate, not by itself a scheduling simulation.
The local block boundary deliberately forbids interleaving its encoder and check circuit.
-/
namespace FormalRV.Compile.PreparationRegion

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamQEC.Syntax

inductive Role where
  | initial | encoder | maintenance | decoder | retirement
  deriving DecidableEq, Repr

def fallback (env : String → Nat) (op : SysOp) : Nat :=
  match op.kind with
  | .requestAncilla n | .releaseAncilla n => n.eval env
  | _ => 1

def roleKey {n : Nat} (block : SystemEncoder.Block n) (key : Lifetimes.Key) :
    Option Lifetimes.Key :=
  match SystemEncoder.wire block key with
  | some q => some (.data, q.val)
  | none => if key.1 = .anc then some key else none

theorem roleKey_sound {n : Nat} (block : SystemEncoder.Block n) (key result : Lifetimes.Key)
    (h : roleKey block key = some result) :
    (∃ q, SystemEncoder.wire block key = some q ∧ result = (.data, q.val)) ∨
      (SystemEncoder.wire block key = none ∧ key.1 = .anc ∧ result = key) := by
  cases hw : SystemEncoder.wire block key with
  | none =>
    simp only [roleKey, hw] at h
    split at h
    · exact Or.inr ⟨rfl, ‹_›, (Option.some.inj h).symm⟩
    · cases h
  | some q =>
    simp only [roleKey, hw] at h
    exact Or.inl ⟨q, rfl, (Option.some.inj h).symm⟩

/-- Canonical data/check roles never merge distinct physical keys, even in one ancilla register. -/
theorem roleKey_injective {n : Nat} (block : SystemEncoder.Block n)
    (a b result : Lifetimes.Key) (ha : roleKey block a = some result)
    (hb : roleKey block b = some result) : a = b := by
  rcases roleKey_sound block a result ha with ⟨qa, hqa, ea⟩ | ⟨hqa, ra, ea⟩
  · rcases roleKey_sound block b result hb with ⟨qb, hqb, eb⟩ | ⟨hqb, rb, eb⟩
    · have hq : qa = qb := Fin.ext (congrArg Prod.snd (ea.symm.trans eb))
      subst qb
      exact SystemEncoder.wire_injective block a b qa hqa hqb
    · have := congrArg Prod.fst (ea.symm.trans eb)
      simp [rb] at this
  · rcases roleKey_sound block b result hb with ⟨qb, hqb, eb⟩ | ⟨hqb, rb, eb⟩
    · have := congrArg Prod.fst (ea.symm.trans eb)
      simp [ra] at this
    · exact ea.symm.trans eb

/-- Expand each inclusive site before assigning roles, preserving every Pauli annotation. -/
def relocate {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (op : SysOp) : Option SysOp := do
  let groups ← op.qubits.mapM fun site ↦ do
    let keys ← (Lifetimes.siteKeys env (fallback env op) site).mapM (roleKey block)
    return keys.map fun key ↦ (⟨key.1, .lit key.2, none, site.pauli⟩ : Site)
  return {op with qubits := groups.flatten}

def classify {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (op : SysOp) : Option Role := do
  if op.adaptive || !op.work.isEmpty || !op.consumes.isEmpty ||
      !SystemSurgery.annotationsValid op ||
      !Protocol.bandsValid env op.reads || !Protocol.bandsValid env op.writes ||
      !Lifetimes.validSites env (fallback env op) op.qubits || decide (block.reg = .patch)
    then none
  else
    let keys := Lifetimes.keysOf env (fallback env op) op.qubits
    let allInside := !keys.isEmpty && keys.all (fun k ↦ (SystemEncoder.wire block k).isSome)
    let allOutside := !keys.isEmpty && keys.all (fun k ↦ (SystemEncoder.wire block k).isNone)
    let exactBlock := decide (keys = (List.range (n + 2)).map (fun i ↦ (block.reg, block.base + i)))
    let clean := op.reads.isEmpty && op.writes.isEmpty
    match op.kind with
    | .requestAncilla count =>
      if clean && decide (count.eval env = n + 2) && exactBlock then some .initial
      else if clean && allOutside then some .maintenance else none
    | .releaseAncilla count =>
      if clean && decide (count.eval env = n + 2) && exactBlock then some .retirement
      else if clean && allOutside then some .maintenance else none
    | .decodeSyndrome _ =>
      if op.qubits.isEmpty && op.writes.isEmpty then some .decoder else none
    | .gate1q _ | .gate2q _ | .route =>
      if keys.isEmpty || !decide keys.Nodup then none
      else if allInside then
        if (SystemEncoder.tokenOf env block op).isSome then some .encoder else none
      else some .maintenance
    | .measure _ => some .maintenance
    | _ => none

def tag {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) :
    List SysOp → Option (List (Role × SysOp))
  | [] => some []
  | op :: ops => do return ((← classify env block op), op) :: (← tag env block ops)

def select (role : Role) (events : List (Role × SysOp)) : List SysOp :=
  (events.filter (fun event ↦ decide (event.1 = role))).map Prod.snd

theorem tag_exact {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (events : List (Role × SysOp)) (h : tag env block ops = some events) :
    events.map Prod.snd = ops ∧
      List.Forall₂ (fun op event ↦ event.2 = op ∧ classify env block op = some event.1)
        ops events := by
  induction ops generalizing events with
  | nil => simp [tag] at h; subst events; exact ⟨rfl, .nil⟩
  | cons op ops ih =>
    obtain ⟨role, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨exactTail, checkedTail⟩ := ih tail ht
    exact ⟨by simp [exactTail], .cons ⟨rfl, hr⟩ checkedTail⟩

theorem partition_count (events : List (Role × SysOp)) :
    (select .initial events).length + (select .encoder events).length +
      (select .maintenance events).length + (select .decoder events).length +
      (select .retirement events).length = events.length := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    rcases event with ⟨role, op⟩
    cases role <;> simp [select] at ih ⊢ <;> omega

def grouped (events : List (Role × SysOp)) : List SysOp :=
  select .initial events ++ select .encoder events ++ select .maintenance events ++
    select .decoder events ++ select .retirement events

/-- Grouping retains each occurrence, including equal-looking repeated instructions. -/
theorem grouped_perm (events : List (Role × SysOp)) :
    (grouped events).Perm (events.map Prod.snd) := by
  classical
  apply List.perm_iff_count.mpr
  intro op
  induction events with
  | nil => rfl
  | cons event events ih =>
    rcases event with ⟨role, actual⟩
    cases role <;> simp [grouped, select, List.count_append, List.count_cons] at ih ⊢ <;> omega

def finish (timing : SysParams) (env : String → Nat) (op : SysOp) : Nat :=
  op.startAt.toNs env + opHoldNsAt timing env op.kind

def endTime (timing : SysParams) (env : String → Nat) (ops : List SysOp) : Nat :=
  (ops.map (finish timing env)).foldl max 0

def decoderValid (env : String → Nat) (rounds count : Nat) (maintenance decoders : List SysOp) :
    Bool :=
  if count = 0 then decoders.isEmpty
  else match decoders with
  | [op] =>
    match op.kind with
    | .decodeSyndrome r =>
      let records := maintenance.flatMap (fun o ↦ Protocol.recordKeys env o.writes)
      decide (r.eval env = rounds) && Protocol.bandsValid env op.reads &&
        decide (records.length = count) && decide records.Nodup &&
        decide (Protocol.recordKeys env op.reads = records)
    | _ => false
  | _ => false

def storageValid (env : String → Nat) (ops : List SysOp) : Bool :=
  let allocated := ops.flatMap (Lifetimes.allocationKeys env)
  let returned := ops.flatMap (Lifetimes.releasedKeys env)
  decide allocated.Nodup && decide returned.Nodup && decide (returned.Perm allocated)

theorem storageValid_sound (env : String → Nat) (ops : List SysOp)
    (h : storageValid env ops = true) :
    (ops.flatMap (Lifetimes.allocationKeys env)).Nodup ∧
      (ops.flatMap (Lifetimes.releasedKeys env)).Nodup ∧
      (ops.flatMap (Lifetimes.releasedKeys env)).Perm
        (ops.flatMap (Lifetimes.allocationKeys env)) := by
  simpa only [storageValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

def ordering (timing : SysParams) (env : String → Nat) (events : List (Role × SysOp)) : Bool :=
  let initial := endTime timing env (select .initial events)
  let encoded := endTime timing env (select .encoder events)
  let carrier := (select .initial events).flatMap (Lifetimes.allocationKeys env)
  let lastCarrierUse := endTime timing env
    ((select .maintenance events).filter (fun op ↦
      (Lifetimes.keysOf env (fallback env op) op.qubits).any (fun key ↦ decide (key ∈ carrier))))
  let measured := endTime timing env
    ((select .maintenance events).filter (fun op ↦ match op.kind with
      | .releaseAncilla _ => false | _ => true))
  (select .encoder events).all (fun op ↦ decide (initial ≤ op.startAt.toNs env)) &&
  (select .maintenance events).all (fun op ↦ match op.kind with
    | .requestAncilla _ | .releaseAncilla _ => true
    | _ => decide (encoded ≤ op.startAt.toNs env)) &&
  (select .decoder events).all (fun op ↦ decide (measured ≤ op.startAt.toNs env)) &&
  (select .retirement events).all (fun op ↦
    decide (max encoded lastCarrierUse ≤ op.startAt.toNs env))

structure View (n : Nat) where
  events : List (Role × SysOp)
  encoder : List (SystemEncoder.Token n)
  maintenance : List SysOp

def conditions {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (view : View n) : Bool :=
  decide ((select .initial view.events).length = 1) &&
  decide ((select .retirement view.events).length = if retire then 1 else 0) &&
  EncoderCodeContract.check code (view.encoder.flatMap SystemEncoder.Token.instructions) &&
  MaintenanceQuantum.check code (n + 2) 0 rounds env view.maintenance &&
  decoderValid env rounds (rounds * code.stabs.length)
    (select .maintenance view.events) (select .decoder view.events) &&
  (ordering timing env view.events && storageValid env (select .maintenance view.events))

def read {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) : Option (View n) := do
  let events ← tag env block ops
  let encoder ← SystemEncoder.tokenize env block (select .encoder events)
  let maintenance ← (select .maintenance events).mapM (relocate env block)
  let view := View.mk events encoder maintenance
  if conditions code rounds retire timing env view then some view else none

theorem read_sound {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (view : View n)
    (h : read code rounds retire timing env block ops = some view) :
    tag env block ops = some view.events ∧
      SystemEncoder.tokenize env block (select .encoder view.events) = some view.encoder ∧
      (select .maintenance view.events).mapM (relocate env block) = some view.maintenance ∧
      conditions code rounds retire timing env view = true := by
  obtain ⟨events, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨encoder, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨maintenance, hm, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases Option.some.inj h; exact ⟨ht, he, hm, ‹_›⟩
  · cases h

/-- The entire input survives the reconstruction, with one checked role for each occurrence. -/
theorem read_complete {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (view : View n)
    (h : read code rounds retire timing env block ops = some view) :
    view.events.map Prod.snd = ops :=
  (tag_exact env block ops view.events
    (read_sound code rounds retire timing env block ops view h).1).1

/-- The automatic reconstruction supplies both local quantum certificates to the composition law. -/
theorem read_maintained {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (view : View n)
    (h : read code rounds retire timing env block ops = some view)
    (outcomes : List Bool) (hlen : outcomes.length = rounds * code.stabs.length) :
    MaintenanceQuantum.run (n + 2) (rounds * code.stabs.length) env view.maintenance outcomes
        (EncoderMaintenance.density view.encoder) =
      some (if outcomes.any id then 0 else EncoderMaintenance.density view.encoder) := by
  have hc := (read_sound code rounds retire timing env block ops view h).2.2.2
  simp only [conditions, Bool.and_eq_true] at hc
  exact (EncoderMaintenance.maintained code view.encoder hc.1.1.1.2 rounds env _ hc.1.1.2
    outcomes hlen).2.2

/-- Every physical check allocation is returned exactly once; no unallocated check is released. -/
theorem read_returns {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (view : View n)
    (h : read code rounds retire timing env block ops = some view) :
    let checks := select .maintenance view.events
    (checks.flatMap (Lifetimes.allocationKeys env)).Nodup ∧
      (checks.flatMap (Lifetimes.releasedKeys env)).Nodup ∧
      (checks.flatMap (Lifetimes.releasedKeys env)).Perm
        (checks.flatMap (Lifetimes.allocationKeys env)) := by
  have hc := (read_sound code rounds retire timing env block ops view h).2.2.2
  simp only [conditions, Bool.and_eq_true] at hc
  exact storageValid_sound _ _ hc.2.2

/-- Candidate blocks come from actual allocation operands, never a guessed register/base. -/
def candidates (code : CodeBlock) (env : String → Nat) (ops : List SysOp) :
    List (SystemEncoder.Block (code.n - 2)) :=
  ops.filterMap fun op ↦ match op.kind with
  | .requestAncilla count =>
    if count.eval env = code.n then
      ((Lifetimes.keysOf env (count.eval env) op.qubits).head?).map
        (fun key ↦ ⟨key.1, key.2⟩)
    else none
  | _ => none

def tryBlocks {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    List (SystemEncoder.Block n) → Option (SystemEncoder.Block n × View n)
  | [] => none
  | block :: rest => match read code rounds retire timing env block ops with
    | some view => some (block, view)
    | none => tryBlocks code rounds retire timing env ops rest

def discover (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (ops : List SysOp) :=
  tryBlocks code rounds retire timing env ops (candidates code env ops)

theorem tryBlocks_sound {n : Nat} (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (blocks : List (SystemEncoder.Block n)) (block : SystemEncoder.Block n) (view : View n)
    (h : tryBlocks code rounds retire timing env ops blocks = some (block, view)) :
    block ∈ blocks ∧ read code rounds retire timing env block ops = some view := by
  induction blocks with
  | nil => cases h
  | cons first blocks ih =>
    cases hr : read code rounds retire timing env first ops with
    | none =>
      simp only [tryBlocks, hr] at h
      obtain ⟨member, accepted⟩ := ih h
      exact ⟨List.mem_cons_of_mem first member, accepted⟩
    | some found =>
      simp only [tryBlocks, hr] at h
      cases Option.some.inj h
      exact ⟨by simp, hr⟩

theorem discover_sound (code : CodeBlock) (rounds : Nat) (retire : Bool)
    (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (block : SystemEncoder.Block (code.n - 2)) (view : View (code.n - 2))
    (h : discover code rounds retire timing env ops = some (block, view)) :
    block ∈ candidates code env ops ∧ read code rounds retire timing env block ops = some view :=
  tryBlocks_sound code rounds retire timing env ops _ block view h

#verify_clean tag_exact
#verify_clean roleKey_sound
#verify_clean roleKey_injective
#verify_clean partition_count
#verify_clean grouped_perm
#verify_clean storageValid_sound
#verify_clean read_sound
#verify_clean read_complete
#verify_clean read_maintained
#verify_clean read_returns
#verify_clean tryBlocks_sound
#verify_clean discover_sound

end FormalRV.Compile.PreparationRegion
