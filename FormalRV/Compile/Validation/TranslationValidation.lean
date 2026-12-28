import FormalRV.QParamQEC.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Translation validation of canonical measurement blocks

This module validates the canonical measurement blocks emitted by OCaml Rules1. The input is the
exported executable AST, not a reconstruction of the compilation rule. The recognizer `readPrefix` and
`read` retains all eight instructions of a `Protocol` (`readPrefix_sound`, `read_sound`,
`Protocol.read_program`), and `Protocol.Valid`, `Protocol.check` and `checkMeasurement` (sound by
`checkMeasurement_sound`) check their cross references. Arithmetic checks are at an explicit parameter
`Environment`; a parametric certificate quantifies over it. No successful check is a claim about
decoding noisy syndromes or magic-state fidelity.
-/

namespace FormalRV.Compile.TranslationValidation

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM (PFactorS PReg)
open FormalRV.PPM.Prog (PKind)

structure Environment where
  vars : List (String × Nat) := []
  arrays : FormalRV.Core.Symbolic.ArrEnv := []
  dataFamily : String := "LogicData"
  dataOffset : Nat := 0
  /-- A prepared logical resource port: family, block, logical index. -/
  ancilla : Nat → Option (String × Nat × Nat) := fun _ => none
  /-- Earlier live physical qubits and written records, in their distinct namespaces. -/
  usedAncilla : List (Nat × Nat) := []
  usedRecord : List (Nat × Nat) := []
  usedSyndrome : List (Nat × Nat) := []

def Environment.eval (e : Environment) (i : IdxExpr) : Nat :=
  i.eval (fun name => (e.vars.lookup name).getD 0) e.arrays

def _root_.FormalRV.QParamQEC.Syntax.Band.at (b : Band) (e : Environment) : Nat × Nat :=
  (e.eval b.lo, e.eval b.hi)

def disjoint (a b : Nat × Nat) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

instance (a b : Nat × Nat) : Decidable (disjoint a b) := inferInstanceAs
  (Decidable (a.2 ≤ b.1 ∨ b.2 ≤ a.1))

abbrev GroundFactor := String × Nat × Nat × PKind

def groundFactor (e : Environment) (f : LFactor) : GroundFactor :=
  (f.lfam, e.eval f.patch, e.eval f.logical, f.lkind)

def groundTarget (e : Environment) (t : LTarget) : List GroundFactor :=
  t.map (groundFactor e)

def sourceFactor (code : CodeBlock) (e : Environment) (f : PFactorS) :
    Option GroundFactor :=
  let i := f.qubit.eval e.vars e.arrays
  match f.reg with
  | .q => some (e.dataFamily, (e.dataOffset + i) / code.k,
      (e.dataOffset + i) % code.k, f.kind)
  | .anc => (e.ancilla i).map fun (fam, block, logical) => (fam, block, logical, f.kind)

def sourceTarget (code : CodeBlock) (e : Environment) (fs : List PFactorS) :
    Option (List GroundFactor) := fs.mapM (sourceFactor code e)

/-- Different Pauli axes must refer to different logical wires. Equal-axis duplicates are legal. -/
def factorsCommute (a b : GroundFactor) : Prop :=
  a.2.2.2 = b.2.2.2 ∨ (a.1, a.2.1, a.2.2.1) ≠ (b.1, b.2.1, b.2.2.1)

instance (a b : GroundFactor) : Decidable (factorsCommute a b) := inferInstanceAs
  (Decidable (a.2.2.2 = b.2.2.2 ∨ (a.1, a.2.1, a.2.2.1) ≠ (b.1, b.2.1, b.2.2.1)))

def parents (e : Environment) (t : LTarget) : List (String × Nat) :=
  (t.map fun f => (f.lfam, e.eval f.patch)).eraseDups

/-- The actual fields of the eight recognized instructions, before validation. -/
structure Protocol where
  allocatedData : Band
  preparedData : Band
  allocatedChecks : Band
  target : LTarget
  merged : MergedBlock
  rounds : IdxExpr
  extraction : ExtractSite
  parentDecodeRounds : IdxExpr
  parentDecodeReg : CReg
  parentDecodeBand : Band
  outcomeDecodeRounds : IdxExpr
  outcomeDecodeReg : CReg
  outcomeDecodeBand : Band
  split : SplitSite
  deriving DecidableEq, Repr

def Protocol.instructions (p : Protocol) : List Prog :=
  [.stmt (.alloc .phys p.allocatedData), .stmt (.prepPlus p.preparedData),
    .stmt (.alloc .phys p.allocatedChecks), .stmt (.mergeOp p.target (some p.merged)),
    .stmt (.extract p.rounds (some p.extraction)),
    .stmt (.decode p.parentDecodeRounds (some (p.parentDecodeReg, p.parentDecodeBand))),
    .stmt (.decode p.outcomeDecodeRounds (some (p.outcomeDecodeReg, p.outcomeDecodeBand))),
    .stmt (.split (some p.split))]

/-- Recognize a prefix, preserving the remaining program. No instruction is skipped. -/
def readPrefix : List Prog → Option (Protocol × List Prog)
  | .stmt (.alloc .phys a) :: .stmt (.prepPlus prep) :: .stmt (.alloc .phys ca) ::
      .stmt (.mergeOp t (some m)) :: .stmt (.extract r (some ex)) ::
      .stmt (.decode pr (some (preg, pb))) :: .stmt (.decode cr (some (creg, cb))) ::
      .stmt (.split (some sp)) :: rest =>
    some (⟨a, prep, ca, t, m, r, ex, pr, preg, pb, cr, creg, cb, sp⟩, rest)
  | _ => none

/-- Read a whole local block. Appending an unaccounted instruction makes this fail. -/
def read (program : Prog) : Option Protocol := do
  let (p, rest) ← readPrefix program.spine
  if rest.isEmpty then some p else none

/-- Reassemble the instructions recovered from a target prefix, without changing their fields. -/
def Protocol.program (p : Protocol) : Prog := p.instructions.foldr Prog.seq .skip

theorem Protocol.read_program (p : Protocol) : read p.program = some p := by
  cases p
  rfl

theorem readPrefix_instructions (p : Protocol) (rest : List Prog) :
    readPrefix (p.instructions ++ rest) = some (p, rest) := by
  cases p
  rfl

/-- Recognition accounts for the actual input prefix, including the explicit plus preparation. -/
theorem readPrefix_sound (xs : List Prog) (p : Protocol) (rest : List Prog)
    (h : readPrefix xs = some (p, rest)) : xs = p.instructions ++ rest := by
  unfold readPrefix at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · contradiction

theorem read_sound (program : Prog) (p : Protocol) (h : read program = some p) :
    program.spine = p.instructions := by
  unfold read at h
  cases hr : readPrefix program.spine with
  | none => simp [hr] at h
  | some pair =>
    rcases pair with ⟨q, rest⟩
    cases rest with
    | nil =>
      simp [hr] at h
      subst q
      simpa using! readPrefix_sound program.spine p [] hr
    | cons x xs => simp [hr] at h

/-- All syntactic and addressing obligations, separately from quantum operator premises.
Freshness is relative to the caller-supplied history. A whole-program validator must thread it.
`mcommuting` is not trusted: the factor check is performed even when OCaml labels it proved. -/
def Protocol.Valid (p : Protocol) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) : Prop :=
  0 < code.k ∧ 0 < code.d ∧ p.target ≠ [] ∧
  (p.merged.mty, code.name, p.target.length) ∈ decls ∧
  p.allocatedData = p.preparedData ∧ p.allocatedData = p.merged.manc ∧
  p.allocatedChecks = p.merged.mcheckAnc ∧
  e.eval p.rounds = code.d ∧
  p.extraction.eblk = ⟨p.merged.mname, .lit 0, .lit 0⟩ ∧
  p.extraction.eparents = some p.target ∧ p.extraction.eblocks = p.target.length ∧
  p.parentDecodeReg = .cSyn ∧ p.parentDecodeBand = p.extraction.edst ∧
  e.eval p.parentDecodeRounds = code.d ∧
  p.outcomeDecodeReg = .cRec ∧ p.outcomeDecodeBand = p.merged.mout ∧
  e.eval p.outcomeDecodeRounds = code.d ∧
  p.split.sblk = p.merged.mname ∧ p.split.yields = p.target ∧
  (groundTarget e p.target).Pairwise factorsCommute ∧
  (∀ f ∈ p.target, e.eval f.logical < code.k) ∧
  e.eval p.allocatedData.hi = e.eval p.allocatedData.lo + 1 ∧
  e.eval p.allocatedChecks.hi = e.eval p.allocatedChecks.lo + 2 * code.d ∧
  e.eval p.merged.mout.hi = e.eval p.merged.mout.lo + 2 * code.d ∧
  e.eval p.extraction.edst.hi = e.eval p.extraction.edst.lo +
    (parents e p.target).length * code.d * code.stabs.length ∧
  (∃ pa ∈ p.extraction.eanc,
    e.eval pa.hi = e.eval pa.lo + (parents e p.target).length * code.d * code.stabs.length ∧
    disjoint (p.allocatedData.at e) (p.allocatedChecks.at e) ∧
    disjoint (p.allocatedData.at e) (pa.at e) ∧
    disjoint (p.allocatedChecks.at e) (pa.at e) ∧
    (∀ old ∈ e.usedAncilla, disjoint (p.allocatedData.at e) old ∧
      disjoint (p.allocatedChecks.at e) old ∧ disjoint (pa.at e) old)) ∧
  (∀ old ∈ e.usedRecord, disjoint (p.merged.mout.at e) old) ∧
  (∀ old ∈ e.usedSyndrome, disjoint (p.extraction.edst.at e) old)

instance (p : Protocol) (code : CodeBlock) (ds : List (String × String × Nat))
    (e : Environment) : Decidable (p.Valid code ds e) := by
  unfold Protocol.Valid
  infer_instance

def Protocol.check (p : Protocol) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) : Bool :=
  decide (p.Valid code decls e)

theorem Protocol.check_iff (p : Protocol) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) :
    p.check code decls e = true ↔ p.Valid code decls e := by
  exact decide_eq_true_iff

def Protocol.matchesSource (p : Protocol) (code : CodeBlock) (e : Environment)
    (fs : List PFactorS) : Bool :=
  decide (sourceTarget code e fs = some (groundTarget e p.target))

/-- The source outcome is the XOR of exactly the final pair, in the algorithm record register. -/
def Protocol.checkSelector (p : Protocol) (e : Environment) : CSel → Bool
  | .bits .cRec band _ => decide (band.at e =
      (e.eval p.merged.mout.hi - 2, e.eval p.merged.mout.hi))
  | _ => false

theorem Protocol.checkSelector_iff (p : Protocol) (e : Environment) (selector : CSel) :
    p.checkSelector e selector = true ↔
      ∃ band depth, selector = .bits .cRec band depth ∧ band.at e =
        (e.eval p.merged.mout.hi - 2, e.eval p.merged.mout.hi) := by
  cases selector with
  | seam => simp [Protocol.checkSelector]
  | bits reg band depth => cases reg <;> simp [Protocol.checkSelector]
  | src _ _ => simp [Protocol.checkSelector]
  | not _ => simp [Protocol.checkSelector]

def checkMeasurement (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (fs : List PFactorS) (program : Prog) : Bool :=
  match read program with
  | none => false
  | some p => p.check code decls e && p.matchesSource code e fs

theorem checkMeasurement_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (e : Environment) (fs : List PFactorS) (program : Prog)
    (h : checkMeasurement code decls e fs program = true) :
    ∃ p, read program = some p ∧ p.Valid code decls e ∧
      sourceTarget code e fs = some (groundTarget e p.target) := by
  cases hr : read program with
  | none => simp [checkMeasurement, hr] at h
  | some p =>
    simp only [checkMeasurement, hr, Bool.and_eq_true, Protocol.matchesSource,
      decide_eq_true_eq] at h
    exact ⟨p, rfl, (p.check_iff code decls e).mp h.1, h.2⟩

theorem Protocol.checked_rounds_positive (p : Protocol) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment)
    (h : p.Valid code decls e) : 0 < e.eval p.rounds := by
  rw [h.2.2.2.2.2.2.2.1]
  exact h.2.1

#verify_clean readPrefix_instructions
#verify_clean Protocol.read_program
#verify_clean readPrefix_sound
#verify_clean read_sound
#verify_clean Protocol.check_iff
#verify_clean Protocol.checkSelector_iff
#verify_clean checkMeasurement_sound

end FormalRV.Compile.TranslationValidation
