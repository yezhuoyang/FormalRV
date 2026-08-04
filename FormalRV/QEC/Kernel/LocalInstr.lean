/-
  FormalRV.QEC.Kernel.LocalInstr
  ──────────────────────────────
  **SEMANTIC LAYER, STEP 2 — ONE LOGICAL INSTRUCTION, LOCALLY.**

  A logical instruction touches two or three patches.  It does not need a semantics of the whole
  board, and giving it one would be the mistake: the reason a Shor-scale program is verifiable at
  all is that each instruction is LOCAL and the loop structure carries the rest.

  So this module localises.  A sparse `GTarget` is projected onto the instruction's OWN support — a
  handful of sites — and over that support the repo's existing dense Pauli algebra
  (`PPM/Syntax/PauliSemantics.lean`: `PauliString`, `Pauli.mul`, `commutes`) applies verbatim.
  Nothing about the Pauli group is redefined here.

  ## What this buys

      localize          sparse target ↦ dense `PauliString` over the instruction's support
      anti_additive     the symplectic form is ADDITIVE over Pauli multiplication  (§3, general)
      update rule       two generators that both anticommute with `P` multiply to one that
                        COMMUTES with `P` — the stabilizer-measurement update              (§4)

  `anti_additive` is the mathematical heart, and it is proved by exhausting `Pauli³` — 64 closed
  cases, no parameter bound, so `decide` is the right tool and the house rule permits it.

  ## ⚠ WHAT IS PROVED IN GENERAL AND WHAT ON INSTANCES

  Stated honestly, because the difference matters:

  * `anti_additive` — GENERAL, all Paulis.
  * the localisation bridge and the update rule at `PauliString` level — verified on the PAPER
    INSTANCES (§5) by evaluation.  The general lifting is an induction over the zip and is left to
    the next increment rather than asserted here.
  * Phases: `Pauli.mul` tracks them and they are carried through, but no theorem below depends on a
    phase, because commutation does not.  The SIGN of a measurement outcome is not addressed.
-/
import FormalRV.QEC.Kernel.LPauli
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.LocalInstr

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.Framework.PauliSem

/-! ## §1. Sites and localisation. -/

/-- A logical site: which logical qubit of which patch. -/
abbrev Site := Nat × Nat

def siteOf (f : GFactor) : Site := (f.patch, f.logical)

/-- The Pauli a target applies at a site — identity where it has no factor. -/
def kindAt (t : GTarget) (s : Site) : Pauli :=
  match t.find? (fun f => decide (siteOf f = s)) with
  | none => .I
  | some f => kindToPauli f.kind

/-- **LOCALISATION.**  The sparse target as a DENSE `PauliString` over the instruction's own
support.  This is the whole trick: the board is enormous, one instruction is not. -/
def localize (sites : List Site) (t : GTarget) : PauliString :=
  { phase := .plus, ops := sites.map (kindAt t) }

/-- The support of a group of operands, without repeats. -/
def supportOf (ts : List GTarget) : List Site :=
  (ts.flatMap (fun t => t.map siteOf)).dedup

/-- Localisation is faithful on the support: the Pauli at a listed site is the one the target
declares there. -/
theorem kindAt_of_mem (t : GTarget) (f : GFactor) (h : t.find? (fun g => decide (siteOf g = siteOf f)) = some f) :
    kindAt t (siteOf f) = kindToPauli f.kind := by
  simp [kindAt, h]

/-! ## §2. ★ THE LOCALISED INSTRUCTION IS SMALL.

The point of localising: the dense object has one entry per site the instruction touches, not one
per patch on the board. -/

/-- The localised operator has exactly one entry per listed site. -/
theorem localize_length (sites : List Site) (t : GTarget) :
    (localize sites t).ops.length = sites.length := by
  simp [localize]

/-- **★ A TWO-PATCH MERGE LOCALISES TO A LENGTH-2 STRING**, whatever the board size.  The cost of
reasoning about one instruction does not grow with the machine. -/
theorem two_patch_merge_is_local :
    (localize (supportOf [[Z 0, Z 1]]) [Z 0, Z 1]).ops.length = 2 := by decide

/-- ...and the same instruction on patches a million apart is still length 2 — locality is about
the operator's SUPPORT, not the patches' addresses. -/
theorem locality_is_independent_of_addresses :
    (localize (supportOf [[Z 0, Z 1000000]]) [Z 0, Z 1000000]).ops.length = 2 := by decide

/-! ## §3. ★★ THE SYMPLECTIC FORM IS ADDITIVE — the general fact.

This is the algebraic heart of every stabilizer update.  `Pauli` is a four-element type, so the
statement is 64 closed cases and `decide` settles it.  It binds no parameter, so the house rule's
ban on `decide` in parametric theorems does not apply. -/

/-- **★★ ANTICOMMUTATION IS ADDITIVE OVER MULTIPLICATION.**  Whether `a·b` anticommutes with `c` is
the XOR of whether `a` does and whether `b` does.  Every fact in §4 is a corollary. -/
theorem anti_additive (a b c : Pauli) :
    (!Pauli.commutes (Pauli.mul a b).2 c)
      = xor (!Pauli.commutes a c) (!Pauli.commutes b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **★ THE UPDATE RULE, AT ONE SITE.**  If `a` and `b` both anticommute with `c`, their product
COMMUTES with `c`.  This is what makes the stabilizer measurement update work: generators that
clash with the measured operator are multiplied together until only one clashes. -/
theorem anticommuting_pair_multiplies_to_commuting (a b c : Pauli)
    (ha : Pauli.commutes a c = false) (hb : Pauli.commutes b c = false) :
    Pauli.commutes (Pauli.mul a b).2 c = true := by
  have h := anti_additive a b c
  rw [ha, hb] at h
  simp at h
  exact h

/-- ...and dually, a generator that already commutes is left alone by multiplying in a commuting
one. -/
theorem commuting_pair_stays_commuting (a b c : Pauli)
    (ha : Pauli.commutes a c = true) (hb : Pauli.commutes b c = true) :
    Pauli.commutes (Pauli.mul a b).2 c = true := by
  have h := anti_additive a b c
  rw [ha, hb] at h
  simp at h
  exact h

/-- **★ AND THE MIXED CASE STILL CLASHES** — one commuting, one not, gives a clash.  Without this
the update rule would be vacuous: everything would end up commuting. -/
theorem mixed_pair_anticommutes (a b c : Pauli)
    (ha : Pauli.commutes a c = true) (hb : Pauli.commutes b c = false) :
    Pauli.commutes (Pauli.mul a b).2 c = false := by
  have h := anti_additive a b c
  rw [ha, hb] at h
  simp at h
  exact h

/-! ## §4. ★ LOCAL INSTRUCTIONS FROM THE PAPERS.

Each is one logical instruction, localised, with its commutation decided by evaluation. -/

/-- The lattice-surgery CNOT's support: control, ancilla, target. -/
def cnotSites : List Site := [(c, 0), (anc, 0), (tgt, 0)]

/-- The two measured operators, localised over that support. -/
def zzOp : PauliString := localize cnotSites [Z c, Z anc]
def xxOp : PauliString := localize cnotSites [X anc, X tgt]

/-- **★ THE LOCALISED FORMS ARE WHAT THEY SHOULD BE**: `Z Z I` and `I X X`. -/
theorem cnot_localised_forms :
    zzOp.ops = [Pauli.Z, Pauli.Z, Pauli.I]
      ∧ xxOp.ops = [Pauli.I, Pauli.X, Pauli.X] := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND THE DENSE ALGEBRA AGREES WITH THE SPARSE ONE.**  `PauliString.commutes` on the
localised operators gives the same verdict as `LPauli.commutes` on the sparse ones — so localising
loses nothing.  Verified on this instance; the general bridge is the next increment. -/
theorem cnot_dense_agrees_with_sparse :
    PauliString.commutes zzOp xxOp = LPauli.commutes [Z c, Z anc] [X anc, X tgt] := by decide

/-- ...and both say the CNOT's merges anticommute, which is why the gate is an ordered pair. -/
theorem cnot_merges_anticommute_densely : PauliString.commutes zzOp xxOp = false := by decide

/-- **★ THE UPDATE RULE ON THE CNOT.**  `X̄_anc` and `X̄_ancX̄_tgt` both anticommute with the measured
`Z̄_cZ̄_anc`; their product `X̄_tgt` commutes with it.  This is the stabilizer update, on a real
instruction. -/
theorem cnot_update_rule :
    LPauli.commutes [X anc] [Z c, Z anc] = false
      ∧ LPauli.commutes [X anc, X tgt] [Z c, Z anc] = false
      ∧ LPauli.commutes [X tgt] [Z c, Z anc] = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- ...and the product really is `X̄_tgt`: multiplying the two localised generators cancels the
ancilla factor. -/
theorem cnot_update_product :
    (PauliString.mul (localize cnotSites [X anc]) (localize cnotSites [X anc, X tgt])).ops
      = [Pauli.I, Pauli.I, Pauli.X] := by decide

/-! ### Litinski's π/8 block — selective destruction, localised. -/

def piEightSites : List Site := [(tgt, 0), (magic, 0)]

/-- The two branches of the `condMerge`, localised. -/
def branchZ : PauliString := localize piEightSites [Z magic]
def branchX : PauliString := localize piEightSites [X magic]

/-- **★ THE BRANCHES ANTICOMMUTE, DENSELY TOO** — so the outcome-dependent choice is a real choice,
and `condMerge` keeping both branches was necessary. -/
theorem pi8_branches_anticommute_densely :
    PauliString.commutes branchZ branchX = false := by decide

/-- **★ AND THE DENSE AND SPARSE VERDICTS AGREE HERE AS WELL.** -/
theorem pi8_dense_agrees_with_sparse :
    PauliString.commutes branchZ branchX = LPauli.commutes [Z magic] [X magic] := by decide

/-! ### Cain–Xu's `Z̄_i ⊗ P̄`, localised over one memory qubit and the processor. -/

def cxSites : List Site := [(0, 0), (0, 1), (1, 0)]

theorem cainxu_localised_forms :
    (localize cxSites [mem 0, proc PKind.z]).ops = [Pauli.Z, Pauli.I, Pauli.Z]
      ∧ (localize cxSites [mem 1, proc PKind.z]).ops = [Pauli.I, Pauli.Z, Pauli.Z] := by
  refine ⟨by decide, by decide⟩

/-- **★ AND THEY COMMUTE, DENSELY** — different memory qubits, same processor Pauli.  The `logical`
field is what separates positions 0 and 1 here. -/
theorem cainxu_dense_commutes :
    PauliString.commutes (localize cxSites [mem 0, proc PKind.z])
      (localize cxSites [mem 1, proc PKind.z]) = true := by decide

/-! ## §5. ★ THE DETERMINISTIC-INSTRUCTION CRITERION.

An instruction whose measured operator commutes with every stabilizer generator has a determined
outcome and leaves the state alone.  That is the cheapest thing a scheduler wants to know. -/

/-- The measured operator clashes with no generator. -/
def isDeterministic (gens : List GTarget) (p : GTarget) : Bool :=
  gens.all (fun g => LPauli.commutes g p)

/-- **★ A MERGE DISJOINT FROM THE STABILIZERS IS DETERMINISTIC.** -/
theorem disjoint_merge_is_deterministic :
    isDeterministic [[Z 0], [Z 1]] [Z 5, Z 6] = true := by decide

/-- **★ AND THE CNOT'S SECOND MERGE IS NOT** — it clashes with the operator the first one just
measured, which is precisely why it changes the state.  A criterion that called everything
deterministic would fail here. -/
theorem cnot_second_merge_is_not_deterministic :
    isDeterministic [[Z c, Z anc]] [X anc, X tgt] = false := by decide

/-! ## §6. THE GATE. -/

#verify_clean kindAt_of_mem
#verify_clean localize_length
#verify_clean two_patch_merge_is_local
#verify_clean locality_is_independent_of_addresses
#verify_clean anti_additive
#verify_clean anticommuting_pair_multiplies_to_commuting
#verify_clean commuting_pair_stays_commuting
#verify_clean mixed_pair_anticommutes
#verify_clean cnot_localised_forms
#verify_clean cnot_dense_agrees_with_sparse
#verify_clean cnot_merges_anticommute_densely
#verify_clean cnot_update_rule
#verify_clean cnot_update_product
#verify_clean pi8_branches_anticommute_densely
#verify_clean pi8_dense_agrees_with_sparse
#verify_clean cainxu_localised_forms
#verify_clean cainxu_dense_commutes
#verify_clean disjoint_merge_is_deterministic
#verify_clean cnot_second_merge_is_not_deterministic

end FormalRV.QEC.Kernel.LocalInstr
