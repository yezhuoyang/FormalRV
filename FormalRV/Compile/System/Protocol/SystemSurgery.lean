import FormalRV.Compile.Validation.TranslationValidation
import FormalRV.Compile.Code.PauliWordMatrix
import FormalRV.Compile.System.Protocol.SystemControlled
import FormalRV.QParamSpecSys.Execution.Protocol

/-!
# Translation validation of physical canonical-product surgery

This module validates a physical canonical-product surgery on one addressed data block. Every actual
instruction must tokenize (`tokenOf`, `tokenize`, `annotationsValid`); only named routes and
releases are quantum-neutral (`Token.neutral`), and their timing and ownership are checked by the
resource certificate on the same trace. Reset, preparation, ordered controlled gates, signs,
measurement destinations and both decoders remain. Candidate parsing (`decodeChecks`, `decode`) is
followed by an independent exact-spine check (`decodeChecks_exact`, `decodeChecks_of_tokens`,
`decode_exact_spine`). `check` compares the decoded view with the source code's `Layout`
(`sourceLayout`, `matchesSource`, `SourceMatch`) and is sound by `check_sound`.

## Scope

This boundary supports one scalar-addressed parent block with ordered CSS checks. It does not infer
a decoder's corrected values, certify noise suppression, or silently replace a physical backend's
preparation/measurement/routing contracts. The output is the final pair's XOR (`outcomePair`).
-/

namespace FormalRV.Compile.SystemSurgery

open FormalRV.System.SysProg FormalRV.QEC.Parametric
open FormalRV.Framework.PauliSem
open FormalRV.QParamSpecSys
open FormalRV.QEC.Circuit (MeasBasis)

abbrev Key := Lifetimes.Key
abbrev RecordKey := Protocol.RecordKey

inductive Token where
  | reset (sites : List Key)
  | h (site : Key)
  | z (site : Key)
  | controlled (gate : Nat) (control target : Key)
  | measure (basis : MeasBasis) (site : Key) (result : RecordKey)
  | decode (rounds : Nat) (records : List RecordKey)
  | route (sites : List Key)
  | release (sites : List Key)
  deriving DecidableEq, Repr

def Token.neutral : Token → Bool
  | .route _ | .release _ => true
  | _ => false

/-- A controlled target may repeat its gate's axis; contradictory annotations are refused. -/
def annotationsValid (op : SysOp) : Bool :=
  match op.kind, op.qubits with
  | .gate2q gate, [control, target] =>
      control.pauli.isNone && (target.pauli.isNone ||
        match gate with
        | 0 => target.pauli == some 0
        | 1 => target.pauli == some 2
        | 2 => target.pauli == some 1
        | _ => false)
  | _, _ => op.qubits.all fun site => site.pauli.isNone

/-- Unknown quantum instructions and hidden side effects cannot be erased as services. -/
def tokenOf (env : String → Nat) (op : SysOp) : Option Token := do
  if op.adaptive || !op.work.isEmpty || !op.consumes.isEmpty ||
      !annotationsValid op then none else
  let sites := Lifetimes.keysOf env
    (match op.kind with | .requestAncilla n | .releaseAncilla n => n.eval env | _ => 1)
    op.qubits
  let writes := Protocol.recordKeys env op.writes
  let reads := Protocol.recordKeys env op.reads
  match op.kind, sites, reads, writes with
  | .requestAncilla n, sites, [], [] =>
      if n.eval env = sites.length ∧ 0 < sites.length then some (.reset sites) else none
  | .releaseAncilla n, sites, [], [] =>
      if n.eval env = sites.length ∧ 0 < sites.length then some (.release sites) else none
  | .gate1q 0, [site], [], [] => some (.h site)
  | .gate1q 3, [site], [], [] => some (.z site)
  | .gate2q gate, [control, target], [], [] =>
      if gate ≤ 2 then some (.controlled gate control target) else none
  | .measure 0, [site], [], [result] => some (.measure .x site result)
  | .measure 1, [site], [], [result] => some (.measure .z site result)
  | .decodeSyndrome rounds, [], records, [] => some (.decode (rounds.eval env) records)
  | .route, sites, [], [] => some (.route sites)
  | _, _, _, _ => none

def tokenize (env : String → Nat) : List SysOp → Option (List Token)
  | [] => some []
  | op :: ops => do return (← tokenOf env op) :: (← tokenize env ops)

inductive Atom where
  | controlled (gate : Nat) (control target : Key)
  | phase (control : Key)
  deriving DecidableEq, Repr

def Atom.token : Atom → Token
  | .controlled gate control target => .controlled gate control target
  | .phase control => .z control

structure Check where
  reset : Bool
  basis : MeasBasis
  ancilla : Key
  atoms : List Atom
  result : RecordKey
  deriving DecidableEq, Repr

def Check.tokens (check : Check) : List Token :=
  (if check.reset then [.reset [check.ancilla]] else []) ++
    (match check.basis with | .x => [.h check.ancilla] | .z => []) ++
    check.atoms.map Atom.token ++ [.measure check.basis check.ancilla check.result]

private def readFan (basis : MeasBasis) (ancilla : Key) :
    List Token → Option (List Atom × RecordKey × List Token)
  | .controlled gate control target :: rest => do
      let (tail, result, rest) ← readFan basis ancilla rest
      return (.controlled gate control target :: tail, result, rest)
  | .z control :: rest => do
      let (tail, result, rest) ← readFan basis ancilla rest
      return (.phase control :: tail, result, rest)
  | .measure actualBasis actualAncilla result :: rest =>
      if actualBasis = basis ∧ actualAncilla = ancilla then some ([], result, rest) else none
  | _ => none

private def readCheck (reset : Bool) (tokens : List Token) : Option (Check × List Token) := do
  let (basis, ancilla, rest) ← match reset, tokens with
    | false, .h ancilla :: rest => some (MeasBasis.x, ancilla, rest)
    | true, .reset [ancilla] :: .h prepared :: rest =>
        if prepared = ancilla then some (MeasBasis.x, ancilla, rest) else none
    | true, .reset [ancilla] :: rest => some (MeasBasis.z, ancilla, rest)
    | _, _ => none
  let (atoms, result, rest) ← readFan basis ancilla rest
  return (⟨reset, basis, ancilla, atoms, result⟩, rest)

private def readChecks (reset : Bool) : Nat → List Token → Option (List Check × List Token)
  | 0, tokens => some ([], tokens)
  | n + 1, tokens => do
      let (head, rest) ← readCheck reset tokens
      let (tail, rest) ← readChecks reset n rest
      return (head :: tail, rest)

/-- Read standalone fresh checks using the same signed-word parser as surgery.
The exact-spine comparison retains every non-neutral token, including signs and destinations. -/
def decodeChecks (env : String → Nat) (count : Nat) (ops : List SysOp) : Option (List Check) := do
  let tokens ← tokenize env ops
  let actual := tokens.filter (fun token ↦ !token.neutral)
  let (checks, rest) ← readChecks true count actual
  if rest.isEmpty && decide (actual = checks.flatMap Check.tokens) then some checks else none

theorem decodeChecks_exact {env : String → Nat} {count : Nat} {ops : List SysOp}
    {checks : List Check} (accepted : decodeChecks env count ops = some checks) :
    ∃ tokens, tokenize env ops = some tokens ∧
      tokens.filter (fun token ↦ !token.neutral) = checks.flatMap Check.tokens := by
  obtain ⟨tokens, tokenized, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨result, parsed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  rcases result with ⟨tail, rest⟩
  dsimp only at accepted
  split at accepted
  next valid =>
    cases Option.some.inj accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    exact ⟨tokens, tokenized, valid.2⟩
  · contradiction

#verify_clean decodeChecks_exact

private theorem readFan_tokens (basis : MeasBasis) (ancilla : Key)
    (atoms : List Atom) (result : RecordKey) (rest : List Token) :
    readFan basis ancilla (atoms.map Atom.token ++ .measure basis ancilla result :: rest) =
      some (atoms, result, rest) := by
  induction atoms with
  | nil => simp [readFan]
  | cons atom atoms ih => cases atom <;> simp [Atom.token, readFan, ih]

private theorem readCheck_tokens (check : Check) (fresh : check.reset = true)
    (rest : List Token) :
    readCheck true (check.tokens ++ rest) = some (check, rest) := by
  rcases check with ⟨reset, basis, ancilla, atoms, result⟩
  dsimp at fresh
  subst reset
  cases basis with
  | x => simp [Check.tokens, readCheck, readFan_tokens, List.append_assoc]
  | z =>
      cases atoms with
      | nil => simp [Check.tokens, readCheck, readFan]
      | cons atom atoms =>
          cases atom <;>
            simp [Check.tokens, readCheck, Atom.token, readFan, readFan_tokens,
              List.append_assoc]

private theorem readChecks_tokens (checks : List Check)
    (fresh : ∀ check ∈ checks, check.reset = true) (rest : List Token) :
    readChecks true checks.length (checks.flatMap Check.tokens ++ rest) =
      some (checks, rest) := by
  induction checks with
  | nil => simp [readChecks]
  | cons check checks ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readChecks]
      rw [readCheck_tokens check (fresh check (by simp))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih (fun c hc ↦ fresh c (by simp [hc]))]
      rfl

/-- A complete canonical token spine reconstructs every fresh check, for arbitrary list length.
This is a completeness rule for the existing verifier, not an assumption about compiler output.
Every input still has to tokenize; routes/releases are the only tokens removed by this rule. -/
theorem decodeChecks_of_tokens {env : String → Nat} {ops : List SysOp}
    {tokens : List Token} (checks : List Check)
    (tokenized : tokenize env ops = some tokens)
    (spine : tokens.filter (fun token ↦ !token.neutral) = checks.flatMap Check.tokens)
    (fresh : ∀ check ∈ checks, check.reset = true) :
    decodeChecks env checks.length ops = some checks := by
  have parsed := readChecks_tokens checks fresh []
  simp only [List.append_nil] at parsed
  simp [decodeChecks, tokenized, spine, parsed, Bind.bind, Option.bind]

#verify_clean decodeChecks_of_tokens

private theorem readCheck_fresh {tokens rest : List Token} {check : Check}
    (accepted : readCheck true tokens = some (check, rest)) : check.reset = true := by
  unfold readCheck at accepted
  split at accepted <;> dsimp only at accepted
  all_goals try contradiction
  all_goals try (split at accepted <;> try contradiction)
  all_goals
    obtain ⟨⟨basis, ancilla, tail⟩, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨⟨atoms, result, remaining⟩, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    rfl

private theorem readChecks_fresh {count : Nat} {tokens rest : List Token}
    {checks : List Check} (accepted : readChecks true count tokens = some (checks, rest)) :
    ∀ check ∈ checks, check.reset = true := by
  induction count generalizing tokens checks rest with
  | zero => cases Option.some.inj accepted; simp
  | succ count ih =>
      simp only [readChecks] at accepted
      obtain ⟨⟨head, remaining⟩, first, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨⟨tail, rest⟩, next, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      intro check member
      rcases List.mem_cons.mp member with rfl | member
      · exact readCheck_fresh first
      · exact ih next check member

theorem decodeChecks_fresh {env : String → Nat} {count : Nat} {ops : List SysOp}
    {checks : List Check} (accepted : decodeChecks env count ops = some checks) :
    ∀ check ∈ checks, check.reset = true := by
  obtain ⟨tokens, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨tail, rest⟩, parsed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  split at accepted
  · cases Option.some.inj accepted
    exact readChecks_fresh parsed
  · contradiction

theorem tokenize_append (env : String → Nat) (left right : List SysOp) :
    tokenize env (left ++ right) = do
      return (← tokenize env left) ++ (← tokenize env right) := by
  induction left with
  | nil => simp [tokenize]
  | cons op left ih =>
      simp only [List.cons_append, tokenize, ih]
      cases tokenOf env op <;> cases tokenize env left <;> cases tokenize env right <;> rfl

/-- Local recognition certificates compose without parsing the whole concatenated circuit again.
The caller must separately establish execution order and the resource/protocol invariants. -/
theorem decodeChecks_append {env : String → Nat} {left right : List SysOp}
    {a b : List Check}
    (ha : decodeChecks env a.length left = some a)
    (hb : decodeChecks env b.length right = some b) :
    decodeChecks env (a ++ b).length (left ++ right) = some (a ++ b) := by
  obtain ⟨ta, hta, ea⟩ := decodeChecks_exact ha
  obtain ⟨tb, htb, eb⟩ := decodeChecks_exact hb
  apply decodeChecks_of_tokens (a ++ b)
    (tokens := ta ++ tb)
  · simp [tokenize_append, hta, htb]
  · simp [List.filter_append, ea, eb]
  · intro check member
    rcases List.mem_append.mp member with member | member
    · exact decodeChecks_fresh ha check member
    · exact decodeChecks_fresh hb check member

/-- Arbitrarily many locally certified regions compose, including varying loop instances. -/
theorem decodeChecks_flatten {env : String → Nat} {chunks : List (List SysOp)}
    {checks : List (List Check)}
    (locals : List.Forall₂ (fun ops cs ↦ decodeChecks env cs.length ops = some cs) chunks checks) :
    decodeChecks env checks.flatten.length chunks.flatten = some checks.flatten := by
  induction locals with
  | nil => rfl
  | cons first rest ih => exact decodeChecks_append first ih

#verify_clean decodeChecks_fresh
#verify_clean tokenize_append
#verify_clean decodeChecks_append
#verify_clean decodeChecks_flatten

structure View where
  surgery : Key
  allocatedChecks : List Key
  mergeChecks : List Check
  parentChecks : List Check
  parentDecodeRounds : Nat
  parentDecodeRecords : List RecordKey
  outcomeDecodeRounds : Nat
  outcomeDecodeRecords : List RecordKey
  splitResult : RecordKey
  deriving DecidableEq, Repr

def View.tokens (view : View) : List Token :=
  [.reset [view.surgery], .h view.surgery, .reset view.allocatedChecks] ++
    view.mergeChecks.flatMap Check.tokens ++ view.parentChecks.flatMap Check.tokens ++
    [.decode view.parentDecodeRounds view.parentDecodeRecords,
      .decode view.outcomeDecodeRounds view.outcomeDecodeRecords,
      .measure .z view.surgery view.splitResult]

private def readView (rounds checks : Nat) : List Token → Option View
  | .reset [surgery] :: .h prepared :: .reset allocated :: rest => do
      if prepared ≠ surgery then none else
      let (merge, rest) ← readChecks false (2 * rounds) rest
      let (parents, rest) ← readChecks true (rounds * checks) rest
      match rest with
      | [.decode pr ps, .decode cr cs, .measure .z split result] =>
          if split = surgery then some ⟨surgery, allocated, merge, parents, pr, ps, cr, cs, result⟩
          else none
      | _ => none
  | _ => none

/-- The parser's candidate must independently reproduce the entire retained token spine. -/
def decode (env : String → Nat) (rounds checks : Nat) (ops : List SysOp) : Option View := do
  let tokens ← tokenize env ops
  let retained := tokens.filter fun token => !token.neutral
  let view ← readView rounds checks retained
  if retained = view.tokens then some view else none

structure Layout where
  dataBase : Nat
  surgeryAncilla : Nat
  checkAncillaBase : Nat
  parentAncillaBase : Nat
  outcomeBase : Nat
  syndromeBase : Nat
  deriving DecidableEq, Repr

/-- The surgery carrier is the final target-system coordinate, distinct from all data sites. -/
def targetIndex (n : Nat) (layout : Layout) (withSurgery : Bool) : Key → Option Nat
  | (.data, i) =>
      if layout.dataBase ≤ i ∧ i < layout.dataBase + n then some (i - layout.dataBase) else none
  | (.anc, i) => if withSurgery ∧ i = layout.surgeryAncilla then some n else none
  | _ => none

def singlePauli (width index : Nat) (kind : Pauli) : PauliString :=
  ⟨.plus, (List.replicate width .I).set index kind⟩

def atomPauli (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check) :
    Atom → Option PauliString
  | .phase control =>
      if check.basis = .x ∧ control = check.ancilla then
        some ⟨.minus, List.replicate (n + if withSurgery then 1 else 0) .I⟩ else none
  | .controlled gate control target => do
      let width := n + if withSurgery then 1 else 0
      match check.basis with
      | .x =>
          if control ≠ check.ancilla then none else
          let index ← targetIndex n layout withSurgery target
          let pauli ← match gate with | 0 => some Pauli.X | 1 => some .Z | 2 => some .Y | _ => none
          return singlePauli width index pauli
      | .z =>
          if gate ≠ 0 ∨ target ≠ check.ancilla then none else
          let index ← targetIndex n layout withSurgery control
          return singlePauli width index .Z

def Check.word (check : Check) (n : Nat) (layout : Layout) (withSurgery : Bool) :
    Option (List PauliString) := check.atoms.mapM (atomPauli n layout withSurgery check)

def Check.observable (check : Check) (n : Nat) (layout : Layout) (withSurgery : Bool) :
    Option PauliString :=
  (check.word n layout withSurgery).map fun word =>
    word.foldl (fun acc next => next.mul acc)
      (PauliString.identity (n + if withSurgery then 1 else 0))

def connection (p : PauliString) : PauliString := ⟨p.phase, p.ops ++ [.X]⟩
def bare (n : Nat) : PauliString := ⟨.plus, List.replicate n .I ++ [.X]⟩

def recordRange (reg : CReg) (base count : Nat) : List RecordKey :=
  (List.range count).map fun i => (reg, base + i)

def ancillaRange (base count : Nat) : List Key :=
  (List.range count).map fun i => (.anc, base + i)

/-- This local boundary checks one addressed source block and its precise resource layout. -/
def sourceLayout (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (e : TranslationValidation.Environment) (source : TranslationValidation.Protocol)
    (layout : Layout) : Bool :=
  match source.target, source.extraction.eanc with
  | [factor], some parentAnc =>
      factor.lfam == "LogicData" && layout.dataBase == e.eval factor.patch * code.n &&
      layout.surgeryAncilla == e.eval source.allocatedData.lo &&
      layout.checkAncillaBase == e.eval source.allocatedChecks.lo &&
      layout.parentAncillaBase == e.eval parentAnc.lo &&
      layout.outcomeBase == e.eval source.merged.mout.lo &&
      layout.syndromeBase == e.eval source.extraction.edst.lo
  | _, _ => false

def matchesSource (code : FormalRV.QParamQEC.Syntax.CodeBlock) (layout : Layout)
    (logical : PauliString) (view : View) : Bool :=
  decide (view.surgery = (.anc, layout.surgeryAncilla)) &&
  decide (view.allocatedChecks = ancillaRange layout.checkAncillaBase (2 * code.d)) &&
  decide (view.mergeChecks.length = 2 * code.d) &&
  view.mergeChecks.zipIdx.all (fun (check, i) =>
    !check.reset && decide (check.basis = .x) &&
    decide (check.ancilla = (.anc, layout.checkAncillaBase + i)) &&
    decide (check.result = (.c, layout.outcomeBase + i)) &&
    decide (check.observable code.n layout true =
      some (if i % 2 = 0 then connection logical else bare code.n))) &&
  decide (view.parentChecks.length = code.d * code.stabs.length) &&
  view.parentChecks.zipIdx.all (fun (check, i) =>
    match code.stabs[i % code.stabs.length]? with
    | none => false
    | some row => check.reset &&
      decide ((row.uniformKind = some .x ∧ check.basis = .x) ∨
      (row.uniformKind = some .z ∧ check.basis = .z)) &&
      decide (check.ancilla = (.anc, layout.parentAncillaBase + i)) &&
      decide (check.result = (.syndrome, layout.syndromeBase + i)) &&
      decide (check.observable code.n layout false =
        some (CodeInterpretation.denseOper code.n row))) &&
  decide (view.parentDecodeRounds = code.d ∧ view.outcomeDecodeRounds = code.d) &&
  decide (view.parentDecodeRecords =
    recordRange .syndrome layout.syndromeBase (code.d * code.stabs.length)) &&
  decide (view.outcomeDecodeRecords = recordRange .c layout.outcomeBase (2 * code.d)) &&
  decide (view.splitResult.1 = .c)

def check (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) (e : TranslationValidation.Environment)
    (source : TranslationValidation.Protocol) (layout : Layout)
    (env : String → Nat) (ops : List SysOp) : Bool :=
  source.check code decls e && CodeInterpretation.checkCode code &&
  sourceLayout code e source layout &&
  match source.target with
  | [factor] => match CodeInterpretation.selectedLogical code factor.lkind (e.eval factor.logical),
      decode env code.d code.stabs.length ops with
    | some logical, some view => matchesSource code layout logical view
    | _, _ => false
  | _ => false

/-- The decoder's public logical result uses exactly the final connection/bare pair. -/
def outcomePair (rounds : Nat) (layout : Layout) : List RecordKey :=
  recordRange .c (layout.outcomeBase + 2 * (rounds - 1)) 2

/-- A readable proposition exposing precisely what the independent source comparison checks. -/
def SourceMatch (code : FormalRV.QParamQEC.Syntax.CodeBlock) (layout : Layout)
    (logical : PauliString) (view : View) : Prop :=
  view.surgery = (.anc, layout.surgeryAncilla) ∧
  view.allocatedChecks = ancillaRange layout.checkAncillaBase (2 * code.d) ∧
  view.mergeChecks.length = 2 * code.d ∧
  (∀ pair ∈ view.mergeChecks.zipIdx,
    pair.1.reset = false ∧ pair.1.basis = .x ∧
    pair.1.ancilla = (.anc, layout.checkAncillaBase + pair.2) ∧
    pair.1.result = (.c, layout.outcomeBase + pair.2) ∧
    pair.1.observable code.n layout true =
      some (if pair.2 % 2 = 0 then connection logical else bare code.n)) ∧
  view.parentChecks.length = code.d * code.stabs.length ∧
  (∀ pair ∈ view.parentChecks.zipIdx,
    ∃ row, code.stabs[pair.2 % code.stabs.length]? = some row ∧
      pair.1.reset = true ∧
      ((row.uniformKind = some .x ∧ pair.1.basis = .x) ∨
        (row.uniformKind = some .z ∧ pair.1.basis = .z)) ∧
      pair.1.ancilla = (.anc, layout.parentAncillaBase + pair.2) ∧
      pair.1.result = (.syndrome, layout.syndromeBase + pair.2) ∧
      pair.1.observable code.n layout false = some (CodeInterpretation.denseOper code.n row)) ∧
  (view.parentDecodeRounds = code.d ∧ view.outcomeDecodeRounds = code.d) ∧
  view.parentDecodeRecords =
    recordRange .syndrome layout.syndromeBase (code.d * code.stabs.length) ∧
  view.outcomeDecodeRecords = recordRange .c layout.outcomeBase (2 * code.d) ∧
  view.splitResult.1 = .c

theorem matchesSource_sound {code : FormalRV.QParamQEC.Syntax.CodeBlock} {layout : Layout}
    {logical : PauliString} {view : View}
    (accepted : matchesSource code layout logical view = true) :
    SourceMatch code layout logical view := by
  simp only [matchesSource, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at accepted
  rcases accepted with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hm⟩, hc⟩, hp⟩, hpc⟩, hr⟩, hd⟩, ho⟩, hz⟩
  refine ⟨hs, ha, hm, ?_, hp, ?_, hr, hd, ho, hz⟩
  · intro pair hpair
    cases hr : pair.1.reset <;> simpa [hr, and_assoc] using hc pair hpair
  · intro pair hpair
    have h := hpc pair hpair
    cases row : code.stabs[pair.2 % code.stabs.length]? with
    | none => simp [row] at h
    | some value =>
        refine ⟨value, rfl, ?_⟩
        simpa only [row, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- Acceptance binds the actual source protocol, selected signed logical, and entire target. -/
theorem check_sound {code : FormalRV.QParamQEC.Syntax.CodeBlock}
    {decls : List (String × String × Nat)} {e : TranslationValidation.Environment}
    {source : TranslationValidation.Protocol} {layout : Layout}
    {env : String → Nat} {ops : List SysOp}
    (accepted : check code decls e source layout env ops = true) :
    source.Valid code decls e ∧ CodeInterpretation.checkCode code = true ∧
      sourceLayout code e source layout = true ∧
      ∃ factor logical view, source.target = [factor] ∧
        CodeInterpretation.selectedLogical code factor.lkind (e.eval factor.logical) =
          some logical ∧
        decode env code.d code.stabs.length ops = some view ∧
        SourceMatch code layout logical view := by
  simp only [check, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨hs, hc⟩, hl⟩, hm⟩ := accepted
  refine ⟨(source.check_iff code decls e).mp hs, hc, hl, ?_⟩
  split at hm
  next factor ht =>
    cases hp : CodeInterpretation.selectedLogical code factor.lkind (e.eval factor.logical) with
    | none => simp [hp] at hm
    | some logical =>
        cases hv : decode env code.d code.stabs.length ops with
        | none => simp [hp, hv] at hm
        | some view =>
            exact ⟨factor, logical, view, ht, hp, rfl,
              matchesSource_sound (by simpa only [hp, hv] using hm)⟩
  · contradiction

theorem tokenize_forall₂ {env : String → Nat} {ops : List SysOp} {tokens : List Token}
    (accepted : tokenize env ops = some tokens) :
    List.Forall₂ (fun op token => tokenOf env op = some token) ops tokens := by
  induction ops generalizing tokens with
  | nil => cases Option.some.inj accepted; exact .nil
  | cons op ops ih =>
      simp only [tokenize] at accepted
      obtain ⟨token, head, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨tail, rest, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      exact .cons head (ih rest)

theorem decode_exact_spine {env : String → Nat} {rounds checks : Nat}
    {ops : List SysOp} {view : View} (accepted : decode env rounds checks ops = some view) :
    ∃ tokens, List.Forall₂ (fun op token => tokenOf env op = some token) ops tokens ∧
      tokens.filter (fun token => !token.neutral) = view.tokens := by
  unfold decode at accepted
  obtain ⟨tokens, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨candidate, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  next spine =>
    cases Option.some.inj accepted
    exact ⟨tokens, tokenize_forall₂ ht, spine⟩
  · contradiction

#verify_clean tokenize_forall₂
#verify_clean decode_exact_spine
#verify_clean matchesSource_sound
#verify_clean check_sound

end FormalRV.Compile.SystemSurgery
