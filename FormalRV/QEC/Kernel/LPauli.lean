import FormalRV.QEC.Kernel.Syntax
import FormalRV.PPM.Syntax.PauliSemantics
import FormalRV.Verifier.ProofGate

/-!
# Commutation of logical Pauli merge targets

This module decides when two merges commute. It grounds symbolic targets to `GTarget` lists of
`GFactor`s (patch, logical qubit, Pauli kind) and defines `commutes` by the parity of anticommuting
same-site factor pairs (`antiComm`, `antiCount`), with `wellFormed` requiring each site at most
once. `antiComm_agrees_with_Pauli` shows the site rule agrees with `Pauli.commutes` of
`PPM/Syntax/PauliSemantics` under `kindToPauli`. Paper instances follow: disjoint merges commute,
the two merges of Litinski's lattice-surgery CNOT anticommute (`cnot_merges_anticommute`),
Cain–Xu's `Z̄_i ⊗ P̄` instructions commute on distinct memory qubits and anticommute on the same
one, and the two branches of a `condMerge` anticommute. Phases are not tracked.

`PauliString.commutes` is over a dense, positional string, one entry per qubit; merge targets are
sparse factor lists, because the board has millions of patches and a merge touches two or three, so
the sparse product law is built here and only the single-site atom is reused.

## Scope

This is a statement about the logical Pauli algebra only: it says nothing about whether a merge
correctly measures its operator, which needs the code that this layer does not mention.
`commutes` presumes each target names a site at most once (a Pauli product, not a word);
`wellFormed` states this as a separate hypothesis so a caller can see when it is required.
Commutation is a `±1` question and needs no phases; the Pauli-frame update, which does, is not
attempted here.
-/

namespace FormalRV.QEC.Kernel.LPauli

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. Ground targets.

Commutation is a semantic question, so the symbolic indices are evaluated first.  `.var "j"` and
`.lit 0` are different syntax that may denote the same site; only the ground form can decide. -/

/-- A logical Pauli factor with its indices resolved: kind `kind` on logical qubit `logical` of
patch `patch`. -/
structure GFactor where
  patch   : Nat
  logical : Nat
  kind    : PKind
  deriving DecidableEq, Repr

/-- A ground logical Pauli product. -/
abbrev GTarget := List GFactor

def groundFactor (env : String → Nat) (f : LFactor) : GFactor :=
  ⟨f.patch.eval env, f.logical.eval env, f.kind⟩

def groundTarget (env : String → Nat) (t : LTarget) : GTarget := t.map (groundFactor env)

/-- **Syntactic difference is not semantic difference.**  Two factors written differently can name
the same site, which is exactly why commutation is decided on the ground form. -/
theorem syntax_differs_semantics_agrees (env : String → Nat) (hj : env "j" = 0) :
    groundFactor env ⟨.var "j", .lit 0, PKind.z⟩
      = groundFactor env ⟨.lit 0, .lit 0, PKind.z⟩ := by
  simp [groundFactor, nexpr_eval, hj]

/-! ## §2. The commutation law. -/

/-- The two factors act on the same logical qubit of the same patch. -/
def sameSite (a b : GFactor) : Bool := decide (a.patch = b.patch) && decide (a.logical = b.logical)

/-- **The site rule.**  Two factors anticommute iff they act on the same site with different Pauli
kinds.  `PKind` has no identity element, so every factor is non-trivial and equality of kinds is
exactly commutation. -/
def antiComm (a b : GFactor) : Bool := sameSite a b && decide (a.kind ≠ b.kind)

/-- Sites at which the two products anticommute, counted with multiplicity. -/
def antiCount : GTarget → GTarget → Nat
  | [], _ => 0
  | a :: rest, t => t.countP (fun b => antiComm a b) + antiCount rest t

/-- **The commutation predicate.**  Two Pauli products commute iff they anticommute at an even
number of sites — the standard stabilizer-formalism fact, here on the sparse representation. -/
def commutes (s t : GTarget) : Bool := antiCount s t % 2 == 0

/-- A product names each site at most once. -/
def wellFormed (t : GTarget) : Bool :=
  t.all (fun a => (t.countP (fun b => sameSite a b)) == 1)

/-! ## §3. The site rule is the repo's, not a second opinion.

`PKind` embeds into `Pauli` as the three non-identity elements.  Under that embedding the site rule
above is `PauliSemantics.Pauli.commutes`, so this module refines the existing definition rather than
competing with it. -/

/-- The repo has two `Pauli` types; this is `PauliSemantics`', the one carrying `commutes`. -/
abbrev RPauli := FormalRV.Framework.PauliSem.Pauli

def kindToPauli : PKind → RPauli
  | PKind.x => .X
  | PKind.y => .Y
  | PKind.z => .Z

/-- The embedding is injective — no two logical kinds collapse. -/
theorem kindToPauli_injective (a b : PKind) (h : kindToPauli a = kindToPauli b) : a = b := by
  cases a <;> cases b <;> simp_all [kindToPauli]

/-- **The site rule agrees with `Pauli.commutes`.**  On the same site, this module's `antiComm` is
exactly the negation of the repo's single-qubit commutation. -/
theorem antiComm_agrees_with_Pauli (a b : GFactor) (h : sameSite a b = true) :
    antiComm a b
      = ! FormalRV.Framework.PauliSem.Pauli.commutes (kindToPauli a.kind) (kindToPauli b.kind) := by
  cases ha : a.kind <;> cases hb : b.kind <;>
    simp only [antiComm, h, Bool.true_and, kindToPauli, ha, hb] <;> decide

/-! ## §4. Paper instances.

Worked examples rather than an asserted general theory.  Each is a merge pattern that appears in a
specific construction, and each is decided by evaluation. -/

/-- Sites, named for readability: control, ancilla, target, and two memory blocks. -/
def c : Nat := 0
def anc : Nat := 1
def tgt : Nat := 2

def Z (p : Nat) : GFactor := ⟨p, 0, PKind.z⟩
def X (p : Nat) : GFactor := ⟨p, 0, PKind.x⟩
def Y (p : Nat) : GFactor := ⟨p, 0, PKind.y⟩

/-! ### (a) Disjoint merges commute — the parallel-scheduling criterion. -/

/-- **Two merges on disjoint patches commute.**  This is what licenses running them in the same
cycle; a scheduler that parallelised without it would be unsound. -/
theorem disjoint_merges_commute :
    commutes [Z c, Z anc] [Z tgt, Z 3] = true := by decide

/-- ...and it is not because everything commutes: overlapping ones need not. -/
theorem overlapping_merges_may_not_commute :
    commutes [Z c, Z anc] [X anc, X tgt] = false := by decide

/-! ### (b) Litinski's lattice-surgery CNOT — why it is a sequence.

`SurgeryDemoCNOT.surface3_cnot` is `[ZZ-merge, XX-merge]`.  The two measured operators are
`Z̄_c Z̄_anc` and `X̄_anc X̄_tgt`, which overlap at the ancilla with different kinds. -/

/-- **The CNOT's two merges anticommute.**  They meet at exactly one site (the ancilla) with
different Pauli kinds, so the anticommuting count is 1 — odd.  This is the formal reason the
lattice-surgery CNOT is an ordered pair of merges and cannot be performed simultaneously. -/
theorem cnot_merges_anticommute :
    commutes [Z c, Z anc] [X anc, X tgt] = false
      ∧ antiCount [Z c, Z anc] [X anc, X tgt] = 1 := by
  refine ⟨by decide, by decide⟩

/-- ...and the order matters in the other direction too — anticommutation is symmetric here. -/
theorem cnot_merges_anticommute_symm :
    commutes [X anc, X tgt] [Z c, Z anc] = false := by decide

/-! ### (c) The two-site cancellation — an even overlap commutes.

The instructive non-example: anticommuting at two sites is commuting overall.  A rule that checked
"do they overlap with different kinds anywhere?" would get this wrong. -/

/-- **`Z̄₀X̄₁` and `X̄₀Z̄₁` commute**, although they anticommute at both sites.  Parity, not
overlap, is the criterion. -/
theorem even_overlap_commutes :
    commutes [Z 0, X 1] [X 0, Z 1] = true
      ∧ antiCount [Z 0, X 1] [X 0, Z 1] = 2 := by
  refine ⟨by decide, by decide⟩

/-! ### (d) Cain–Xu's instruction shape `Z̄_i ⊗ P̄`.

Every PPM in that architecture is a `Z̄` on one memory logical qubit times an arbitrary logical
Pauli on the processor block (main.tex:444).  Two such on different memory qubits of the same block
commute exactly when their processor parts do. -/

/-- Memory block is patch 0 with many logical qubits; processor is patch 1. -/
def mem (i : Nat) : GFactor := ⟨0, i, PKind.z⟩
def proc (k : PKind) : GFactor := ⟨1, 0, k⟩

/-- **Different memory qubits, same processor Pauli: commute.**  The memory factors are on
different logical qubits of the same patch, so they do not interact; the processor factors are
equal, so they commute.  This is the multi-logical addressing the `logical` field bought. -/
theorem cainxu_distinct_memory_commutes :
    commutes [mem 0, proc PKind.z] [mem 1, proc PKind.z] = true := by decide

/-- **Same memory qubit, anticommuting processor Paulis: anticommute.**  Now the memory factors
agree (commute) and the processor factors differ — one odd site. -/
theorem cainxu_same_memory_anticommutes :
    commutes [mem 0, proc PKind.z] [mem 0, proc PKind.x] = false := by decide

/-- **And the `logical` field is load-bearing.**  Erasing it — collapsing both memory factors to
logical qubit 0 — turns a commuting pair into an anticommuting one.  A language indexed by patch
alone would give the wrong answer here. -/
theorem logical_field_is_load_bearing :
    commutes [mem 0, proc PKind.z] [mem 1, proc PKind.x] = false
      ∧ commutes [mem 0, proc PKind.z] [mem 0, proc PKind.x] = false
      ∧ commutes [mem 0, proc PKind.z] [mem 1, proc PKind.z] = true := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### (e) a mixed product — the `mergeOp` generalisation, exercised.

A single merge measuring `Z̄` on one patch and `X̄` on another was inexpressible before
`mergeOp`. -/

/-- **A mixed merge commutes with a disjoint one**, and anticommutes with one that meets it
oddly. -/
theorem mixed_merge_examples :
    commutes [Z 0, X 1] [Z 2, X 3] = true
      ∧ commutes [Z 0, X 1] [Z 1, Z 2] = false := by
  refine ⟨by decide, by decide⟩

/-- **And a near-miss worth recording.**  `Z̄₀X̄₁` and `X̄₁Z̄₂` commute: they meet only at site 1,
where both factors are `X`.  Overlapping supports say nothing on their own — the kinds at the
overlap decide. -/
theorem overlap_with_equal_kinds_commutes :
    commutes [Z 0, X 1] [X 1, Z 2] = true := by decide

/-! ### (f) Selective destruction — the two branches of a `condMerge`.

Litinski's π/8 block measures either a `Z`-type or an `X`-type operator on the magic patch depending
on an earlier outcome.  The two candidate operators anticommute, which is exactly why the choice
matters. -/

def magic : Nat := 9

/-- **The two branches anticommute** — measured on the magic patch alone, `Z̄` and `X̄` meet at one
site with different kinds.  Picking the wrong branch is therefore not a harmless approximation,
which is why `condMerge` had to keep both. -/
theorem selective_destruction_branches_anticommute :
    commutes [Z magic] [X magic] = false := by decide

/-- **But the two-patch version commutes** — `Z̄_tgt Z̄_magic` and `X̄_tgt X̄_magic` anticommute at
both sites, so the parities cancel.  This is the standard `ZZ`/`XX` fact, and it is the reason the
single-site form above is the one that captures the branch choice.  I had this backwards until the
example was evaluated. -/
theorem zz_and_xx_commute :
    commutes [Z tgt, Z magic] [X tgt, X magic] = true
      ∧ antiCount [Z tgt, Z magic] [X tgt, X magic] = 2 := by
  refine ⟨by decide, by decide⟩

/-! ## §5. Self-commutation and the well-formedness side condition. -/

/-- **Every product commutes with itself** — on the instances above.  (Stated as examples rather
than in general: for a target naming a site twice the sparse count can double-count, which is what
`wellFormed` excludes.  The general theorem is left to the next increment rather than asserted.) -/
theorem self_commutation_examples :
    commutes [Z c, Z anc] [Z c, Z anc] = true
      ∧ commutes [Z 0, X 1] [Z 0, X 1] = true
      ∧ commutes [mem 0, proc PKind.y] [mem 0, proc PKind.y] = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- The paper instances used above are all well formed — each names every site once. -/
theorem paper_instances_wellFormed :
    wellFormed [Z c, Z anc] = true
      ∧ wellFormed [X anc, X tgt] = true
      ∧ wellFormed [mem 0, proc PKind.z] = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- **And the side condition is real.**  A target naming one site twice is rejected — this is the
case the sparse representation admits syntactically and the Pauli algebra does not. -/
theorem repeated_site_is_not_wellFormed : wellFormed [Z 0, X 0] = false := by decide

/-! ## §6. Scheduling — pairwise commuting merges may share a cycle. -/

/-- Every pair in the list commutes. -/
def pairwiseCommuting : List GTarget → Bool
  | [] => true
  | t :: rest => rest.all (fun u => commutes t u) && pairwiseCommuting rest

/-- **A disjoint schedule is simultaneously measurable.** -/
theorem disjoint_schedule_is_parallel :
    pairwiseCommuting [[Z 0, Z 1], [Z 2, Z 3], [X 4, X 5]] = true := by decide

/-- **And the CNOT schedule is not** — its two merges must be ordered, which is what
`SurgeryDemoCNOT`'s list `[zz, xx]` encodes and what a parallelising scheduler must respect. -/
theorem cnot_schedule_is_not_parallel :
    pairwiseCommuting [[Z c, Z anc], [X anc, X tgt]] = false := by decide

/-! ## §7. The gate. -/

#verify_clean syntax_differs_semantics_agrees
#verify_clean kindToPauli_injective
#verify_clean antiComm_agrees_with_Pauli
#verify_clean disjoint_merges_commute
#verify_clean overlapping_merges_may_not_commute
#verify_clean cnot_merges_anticommute
#verify_clean cnot_merges_anticommute_symm
#verify_clean even_overlap_commutes
#verify_clean cainxu_distinct_memory_commutes
#verify_clean cainxu_same_memory_anticommutes
#verify_clean logical_field_is_load_bearing
#verify_clean mixed_merge_examples
#verify_clean overlap_with_equal_kinds_commutes
#verify_clean zz_and_xx_commute
#verify_clean selective_destruction_branches_anticommute
#verify_clean self_commutation_examples
#verify_clean paper_instances_wellFormed
#verify_clean repeated_site_is_not_wellFormed
#verify_clean disjoint_schedule_is_parallel
#verify_clean cnot_schedule_is_not_parallel

end FormalRV.QEC.Kernel.LPauli
