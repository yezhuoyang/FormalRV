/-
  FormalRV.Contract.Obligation
  ────────────────────────────
  THE proof obligations, as data — paper-agnostic, IR-agnostic, proof-free.

  This module is the ABSTRACTION BOUNDARY of
  `REFACTOR_PLAN_SPEC_DRIVEN.md` §B2 / §B2.1 / §B2.2, generalised so that it is
  reusable by every audited paper and every circuit IR in the repo, not by one
  arithmetic gadget.

  ## What is generalised, and away from what

  The Phase-1B pilot (`FormalRV/Arithmetic/ControlledModAdd/Contracts.lean`)
  established the right *vocabulary* — `FunctionalCorrect`, the three separate
  workspace notions, layout-as-typing, cost as a separate model-parameterised
  relation, refinement — but stated all seven predicates over one concrete
  gadget: its `Spec` was `(bits, modulus, addend)`, its IR was
  `FormalRV.Framework.Gate`, its state was `Nat → Bool`, its call site was the
  triple `(x, controlIdx, control)`, and its cost target was `Nat`.  None of
  that is reusable by, say, a QROM lookup in `Gate`, a semi-classical QFT stage
  in `Circ`, or a measured uncompute in `EGate`.

  Here every one of those is a parameter:

  | pilot                          | here                                     |
  |--------------------------------|------------------------------------------|
  | `Spec` = bits/modulus/addend   | `Cfg` — an arbitrary call-site type      |
  | IR = `Gate`                    | `C` — an arbitrary circuit type          |
  | state = `Nat → Bool`           | `S` — an arbitrary state type            |
  | `Gate.applyNat`                | `Interp.run`                             |
  | `CallSite` (5 fixed fields)    | `Pre : Cfg → Prop`                       |
  | `targetDecode`/`Spec.eval`     | `decode` / `eval`, into an arbitrary `V` |
  | `CostModel : Gate → Nat`       | `CostModel C P`, any ordered `P`         |
  | `Finset Nat` wire roles        | `S → Nat` OBSERVATIONS (wires ⊆ registers)|

  ## The boundary is structural, not editorial

  **This file contains no `theorem`, no `example` and no tactic proof — only
  `structure` and `def`.**  A downstream module may therefore import the
  obligation it must discharge while provably importing no proof of it, which
  is the property `REFACTOR_PLAN_SPEC_DRIVEN.md` B2 asks for and a comment
  cannot deliver.  Every lemma about these predicates — refinement transfer,
  cross-IR transport, sequential composition — lives in
  `FormalRV.Contract.Transfer`.

  Imports: `Mathlib.Order.Basic` (for `Preorder` on cost profiles) and nothing
  from `FormalRV`.  The obligations are meaningful before any circuit,
  semantics, gadget or paper exists.
-/
import Mathlib.Order.Basic

namespace FormalRV.Contract

universe u u₂ v w x

/-! ## §1. The interpretation

A certificate is never about a circuit alone: it is about a circuit *acting on
a state*.  `Interp` is the ambient interpretation the obligations are stated
in — the IR's action, plus the entry state a call-site configuration denotes.

Splitting this out is what makes the vocabulary IR-agnostic: the same
`FunctionalCorrect` is used for `Gate`/`applyNat`, for `Circ`/`Circ.applyNat`
and (in principle) for a measured IR acting on a distribution, by supplying a
different `Interp`. -/

/-- **`Interp Cfg C S`** — how circuits of IR `C` act on states `S`, and which
entry state a configuration `Cfg` denotes.

* `run` — the IR's semantics, as a state transformer.
* `inState` — the call site's input state (encoded arguments, caller-owned
  wires, borrowed workspace, …). -/
structure Interp (Cfg : Type u) (C : Type v) (S : Type w) where
  /-- The IR's action on states. -/
  run : C → S → S
  /-- The entry state a configuration denotes. -/
  inState : Cfg → S

variable {Cfg : Type u} {C : Type v} {S : Type w} {V : Type x}

/-- The exit state of `impl` at configuration `c`.  Every semantic certificate
is stated about this one expression. -/
def Interp.out (φ : Interp Cfg C S) (impl : Cfg → C) (c : Cfg) : S :=
  φ.run (impl c) (φ.inState c)

/-- **`Interp.comap r φ`** — the same IR action, re-indexed along a map between
call-site types: a configuration of `Cfg₂` denotes whatever entry state its
image under `r` denoted.

This is the missing third dimension of the vocabulary.  §1 of
`Contract.Transfer` weakens the PRECONDITION and §2 transports across the
INTERPRETATION; neither moves a certificate between two different *configuration
types*.  Real seams do exactly that: a gadget is certified at its own natural
parameter record (`SegCfg`, a `Spec`, a width) and consumed at a caller's
configuration, with a function from the latter to the former.  Without this,
every consumer re-derives the certificate by hand at its own `Cfg` — which is
precisely what four GE2021 transports and their Gidney2025 counterparts were
each doing separately.

`run` is untouched: reindexing changes *which* call sites are being talked
about, never what the circuit does. -/
def Interp.comap {Cfg₂ : Type u₂} (r : Cfg₂ → Cfg) (φ : Interp Cfg C S) :
    Interp Cfg₂ C S where
  run := φ.run
  inState := fun c => φ.inState (r c)

/-! ## §2. Functional correctness

The ONLY certificate that mentions what the gadget is supposed to compute.  It
says nothing about workspace, nothing about typing, nothing about cost. -/

/-- **`FunctionalCorrect φ Pre decode eval impl`** — on every configuration
satisfying the precondition, the declared output decoder reads the specified
value off the exit state.

`eval` is the specification; `decode` is the layout's promise about *where* the
answer is.  Keeping them separate is deliberate: a re-layout changes `decode`
and not `eval`, and a spec change changes `eval` and not `decode`. -/
def FunctionalCorrect (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (decode : Cfg → S → V) (eval : Cfg → V) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → decode c (φ.out impl c) = eval c

/-! ## §3. Workspace roles and the three cleanliness obligations (B2.1)

`AncillaClean` is not one notion.  A clean ancilla returning to `|0⟩`, a
borrowed wire being handed back unchanged, and a measured wire being safely
discardable are three different obligations, with three different proof
burdens and three different downstream consumers.  A single predicate is
either too weak for composition or too strong to hold.

**Observations, not wire sets.**  The pilot carried `Finset Nat` wire sets
*and* a separate list of register decoders, because a multi-wire register
obligation is strictly stronger than any enumeration of its wires.  Generically
both are the same thing: a reading `S → Nat` taken off the state.  A single
wire is the reading `fun s => if s q then 1 else 0`; a register is its decoder.
This also makes the roles meaningful for states that are not `Nat → Bool`.

**Sets of observations, not lists.**  A role is a PREDICATE on readings, not an
enumeration.  The reason is the frame condition — "every wire outside the
declared footprint is untouched" — which every gadget proof in this repo
restates by hand (`Adder.frame`, the `..._oob` lemmas, the per-paper
`preserves_outside` families) and which is simply `RestoresBorrowed` over an
INFINITE borrowed set.  A `List`-valued role cannot express it; a predicate
can, and then the frame condition needs no separate vocabulary.
`WorkspaceRoles.ofLists` recovers the finite presentation. -/

/-- **`WorkspaceRoles Cfg S`** — the shared vocabulary that lets the three
cleanliness obligations, the layout obligation and the composition rules refer
to the *same* workspace without being fused into one predicate.

Roles are indexed by the configuration because a controlled gadget's borrowed
wire is supplied by the caller, at an index that is not a function of the
gadget's own parameters. -/
structure WorkspaceRoles (Cfg : Type u) (S : Type w) where
  /-- Clean workspace: readings that must come back `0`. -/
  clean : Cfg → (S → Nat) → Prop
  /-- Borrowed workspace: readings that must come back to their ENTRY value.
  A borrowed wire may be dirty, so `0` is the wrong obligation for it.  The
  gadget's FRAME — everything outside its footprint — is this role at an
  infinite index set. -/
  borrowed : Cfg → (S → Nat) → Prop
  /-- Measured / reset workspace: readings that are not reversibly restored but
  end in a DECLARED value, so the wire is safely discardable.  Relates each
  reading to the value it is declared to end at. -/
  reset : Cfg → (S → Nat) → Nat → Prop

/-- The empty role assignment — every workspace obligation vacuous.  The honest
witness that a role *slot* is unused by a particular gadget (a purely
reversible gadget has no `reset` role) rather than silently absent. -/
def WorkspaceRoles.empty : WorkspaceRoles Cfg S where
  clean _ _ := False
  borrowed _ _ := False
  reset _ _ _ := False

/-- The finite presentation, for gadgets whose workspace really is an
enumeration.  `ofLists` is a convenience over the predicate form, never a
second notion. -/
def WorkspaceRoles.ofLists (clean borrowed : Cfg → List (S → Nat))
    (reset : Cfg → List ((S → Nat) × Nat)) : WorkspaceRoles Cfg S where
  clean c o := o ∈ clean c
  borrowed c o := o ∈ borrowed c
  reset c o v := (o, v) ∈ reset c

/-- **`WorkspaceRoles.pull π roles`** — a role assignment on a COARSE state,
pulled back along a projection to the FINE state it is a view of.

Every reading of the coarse state is a reading of the fine one, by composing
with `π`; `pull` is that image, as a role assignment.  This is what lets a
workspace certificate proved in a coarser interpretation be *stated* in a finer
one without restating the roles — the transport itself is
`SimulatesVia.returnsZero` and friends in `Contract.Transfer`.

Note the roles it can carry are exactly those that factor through `π`: a role
that reads part of the fine state `π` forgets is, by construction, not in the
image.  That is the honest scope of a projection-based rail, expressed as a
definition rather than as a comment. -/
def WorkspaceRoles.pull {S₁ : Type w} {S₂ : Type w} (π : S₁ → S₂)
    (roles : WorkspaceRoles Cfg S₂) : WorkspaceRoles Cfg S₁ where
  clean c o := ∃ o₂, roles.clean c o₂ ∧ o = fun s => o₂ (π s)
  borrowed c o := ∃ o₂, roles.borrowed c o₂ ∧ o = fun s => o₂ (π s)
  reset c o v := ∃ o₂, roles.reset c o₂ v ∧ o = fun s => o₂ (π s)

/-- **`WorkspaceRoles.comap r roles`** — roles re-indexed along a map between
call-site types, the `WorkspaceRoles` companion of `Interp.comap`.

`pull` and `comap` move in orthogonal directions and compose: `pull` changes the
STATE a reading observes, `comap` changes the CONFIGURATION the role is declared
at.  A program-side workspace certificate needs both — the state projection to
get from the fine `(qubits, classical)` state to the coarse qubit state, and the
reindexing to get from the gadget's own parameter record to the caller's. -/
def WorkspaceRoles.comap {Cfg₂ : Type u₂} (r : Cfg₂ → Cfg)
    (roles : WorkspaceRoles Cfg S) : WorkspaceRoles Cfg₂ S where
  clean c := roles.clean (r c)
  borrowed c := roles.borrowed (r c)
  reset c := roles.reset (r c)

/-- **`ReturnsZero`** — every clean reading is `0` on exit. -/
def ReturnsZero (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (roles : WorkspaceRoles Cfg S) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → ∀ o, roles.clean c o → o (φ.out impl c) = 0

/-- **`RestoresBorrowed`** — every borrowed reading is returned to its ENTRY
value.  Stated against `φ.inState`, not against `0`.  At an infinite borrowed
set this IS the frame condition. -/
def RestoresBorrowed (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (roles : WorkspaceRoles Cfg S) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → ∀ o, roles.borrowed c o → o (φ.out impl c) = o (φ.inState c)

/-- **`ResetSafe`** — every reset reading ends at its declared value, so the
wire may be discarded or recycled without entangling the live registers.  Empty
(hence vacuous) for a reversible gadget; load-bearing for its measured twin. -/
def ResetSafe (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (roles : WorkspaceRoles Cfg S) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → ∀ o v, roles.reset c o v → o (φ.out impl c) = v

/-- **`PreservesInvariant φ Pre inv impl`** — a DECLARED workspace invariant
holds again on exit.

The three obligations above are stated through readings, which is right for
"this wire is 0" and wrong for a workspace whose cleanliness is an abstract
state predicate — `Adder.ancClean`, a footprint-disjointness condition, a
stabiliser invariant.  Those gadgets state re-usability as "the invariant is
re-established", and that is what makes repeated calls legal.  `ReturnsZero` is
the special case whose invariant is "every clean reading is 0"
(`returnsZero_iff_preservesInvariant`, `Contract.Transfer`). -/
def PreservesInvariant (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (inv : Cfg → S → Prop) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → inv c (φ.out impl c)

/-- **`AncillaRestored`** — the *collection* of the three workspace
certificates.  A convenience only: a consumer needing one should require that
one.  See the consumer table in `Contract/README.md`. -/
def AncillaRestored (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (roles : WorkspaceRoles Cfg S) (impl : Cfg → C) : Prop :=
  ReturnsZero φ Pre roles impl ∧ RestoresBorrowed φ Pre roles impl ∧
    ResetSafe φ Pre roles impl

/-! ## §4. Layout and space

Static obligations.  `LayoutSafe` never mentions `Interp.run`, `decode` or
`eval` — only what the emitted term looks like.  This is what lets a lowering
consumer import layout without importing semantics. -/

/-- **`LayoutSafe wt Pre impl`** — the emitted circuit satisfies the declared
STATIC well-formedness predicate at every admissible configuration.

`wt` is a parameter rather than a fixed notion because well-formedness is
IR-specific: `Gate.WellTyped dim` for the reversible IR, `Circ.wellScoped` /
`Circ.comReady` for the program language, a footprint-disjointness condition
for a scheduled IR. -/
def LayoutSafe (wt : Cfg → C → Prop) (Pre : Cfg → Prop) (impl : Cfg → C) : Prop :=
  ∀ c, Pre c → wt c (impl c)

/-- **`SpaceBound width Pre impl q`** — the emitted circuit fits in `q` wires.

Deliberately a layout fact with no typing and no semantics attached, so a space
estimate does not drag in well-typedness or correctness.  Unlike the three
workspace obligations, this one does NOT descend along a refinement: a cheaper
circuit may legitimately use a different number of wires. -/
def SpaceBound (width : Cfg → C → Nat) (Pre : Cfg → Prop) (impl : Cfg → C)
    (q : Nat) : Prop :=
  ∀ c, Pre c → width c (impl c) ≤ q

/-! ## §5. Cost (B2.2)

Cost is a separate, cost-model-parameterised relation — never a field of a
correctness bundle.  There are many valid cost theorems per implementation
(T-count, gate count, depth, measured resource, a whole vector), and a semantic
change must not recompile any of them.

The profile type `P` is a parameter, so this subsumes scalar counts (`P = Nat`)
and resource vectors (`P = ` a record with a componentwise order) in one
vocabulary — the repo currently carries four unrelated cost abstractions. -/

/-- **`CostModel C P`** — a counter on IR `C` valued in profile type `P`.

The `name` field is not decoration: an implementation legitimately satisfies
many cost theorems at once, and the model is what distinguishes them in a
claims ledger. -/
structure CostModel (C : Type v) (P : Type x) where
  /-- Which cost this is (`"tcount"`, `"gcount"`, `"depth"`, `"vector"`, …). -/
  name : String
  /-- The counter. -/
  eval : C → P

/-- **`CostBound model Pre impl budget`** — under `model`, every admissible
instance costs at most `budget`.  Quantified over the configuration, because a
legitimate implementation's cost must not depend on where the caller placed its
wires. -/
def CostBound {P : Type x} [LE P] (model : CostModel C P) (Pre : Cfg → Prop)
    (impl : Cfg → C) (budget : P) : Prop :=
  ∀ c, Pre c → model.eval (impl c) ≤ budget

/-- **`ExactCost`** — the same, with equality.  What a resource *claim* needs;
`CostBound` is what a resource *consumer* needs. -/
def ExactCost {P : Type x} (model : CostModel C P) (Pre : Cfg → Prop)
    (impl : Cfg → C) (profile : P) : Prop :=
  ∀ c, Pre c → model.eval (impl c) = profile

/-! ## §6. Refinement and cross-IR agreement

`SameAction` is the general form and `Refines` its same-IR special case.  The
general form is the load-bearing one: the repo's real refinements cross IRs
(a program-language term compiled into `Gate`, a `Gate` term lowered into
`BaseCom`), and a vocabulary that could only relate two circuits of the *same*
type would not express them. -/

/-- **`SameAction φ₁ φ₂ Pre i₁ i₂`** — two implementations, possibly in
DIFFERENT IRs under DIFFERENT interpretations, have the same action on the
whole state space at every admissible configuration.

This is the contract-level form of the "pointwise agreement lifts everything"
workhorse: it is what a compiler-correctness or weld theorem produces, and
every obligation below transports along it. -/
def SameAction {C₁ : Type v} {C₂ : Type v} (φ₁ : Interp Cfg C₁ S)
    (φ₂ : Interp Cfg C₂ S) (Pre : Cfg → Prop) (i₁ : Cfg → C₁) (i₂ : Cfg → C₂) :
    Prop :=
  ∀ c, Pre c → φ₂.run (i₂ c) = φ₁.run (i₁ c)

/-- **`SimulatesVia π φ₁ φ₂ Pre i₁ i₂`** — `i₁`'s action, VIEWED THROUGH the
state projection `π`, is `i₂`'s action.  `SameAction` is the case `π = id`
(`sameAction_iff_simulatesVia_id`, `Contract.Transfer`), so this is one
vocabulary generalised, not a second one.

`SameAction` demands that the two interpretations share ONE state type, because
it equates the two `run` FUNCTIONS.  Real seams do not: a program-language
semantics carrying `(qubits, classical bits)` is related to a measured IR
carrying qubits alone, and a Boolean IR is related to a density lowering.  In
every such case the coarse IR is faithful on a PROJECTION of the fine state and
on nothing more, and stating that with `SameAction` would require either a
state coercion that does not exist or a precondition that excludes the gadget.

The simulation is required at EVERY state `s`, not merely at the entry state:
that is what makes it compose, and it is what the underlying bridge theorems
actually prove. -/
def SimulatesVia {C₁ : Type v} {C₂ : Type v} {S₁ : Type w} {S₂ : Type w}
    (π : S₁ → S₂) (φ₁ : Interp Cfg C₁ S₁) (φ₂ : Interp Cfg C₂ S₂)
    (Pre : Cfg → Prop) (i₁ : Cfg → C₁) (i₂ : Cfg → C₂) : Prop :=
  ∀ c, Pre c → ∀ s, π (φ₁.run (i₁ c) s) = φ₂.run (i₂ c) (π s)

/-- **`Refines φ Pre high low`** — `low` implements `high` in one IR: same
action, everywhere, on every admissible configuration.

Cost is deliberately NOT preserved — refining to a cheaper circuit is the whole
point.  Neither is `LayoutSafe` or `SpaceBound`: they are properties of the
term, not of its action. -/
def Refines (φ : Interp Cfg C S) (Pre : Cfg → Prop) (high low : Cfg → C) : Prop :=
  SameAction φ φ Pre high low

/-! ## §7. Sequential structure

Composition is where a shared contract vocabulary earns its keep, and it is
IR-specific data: `Gate.seq`, `Circ.seq`, `Com.useq` are different
constructors obeying the same law.  `SeqOp` names the CONSTRUCTOR; `Sequential`
adds the law relating it to an interpretation.

**Why the split.**  `Additive` used to be stated over `Sequential φ`, so cost
additivity — a property of the emitted TERM and of nothing else — could not be
mentioned without first fixing an `Interp`, and therefore a `Cfg` and a state
space `S`.  The consequence was visible in both instance modules: every
`…Additive` theorem carried an `inState : Cfg → (Nat → Bool)` parameter that its
proof (`⟨fun _ _ => rfl⟩`) never used, and `costBound_seq` inherited it.  That is
the same asymmetry §4/§5 already record — `CostBound`, `LayoutSafe` and
`SpaceBound` are term properties, not action properties — appearing here as an
incidental coupling rather than as a design choice.  Splitting `SeqOp` out lets
the resource column be composed for a whole program with no semantics
instantiated at all. -/

/-- **`SeqOp C`** — the IR's sequencing constructor, as data, with NO
interpretation attached.  Note the absence of `Cfg`, `S` and `φ`: this is the
syntactic half of composition, and it is all the cost column needs. -/
structure SeqOp (C : Type v) where
  /-- The IR's sequencing constructor. -/
  seq : C → C → C

/-- **`Sequential φ`** — a sequencing constructor whose action is the
composition of the actions, in diagrammatic order. -/
structure Sequential (φ : Interp Cfg C S) extends SeqOp C where
  /-- Its defining law: run `a`, then `b`. -/
  run_seq : ∀ a b s, φ.run (seq a b) s = φ.run b (φ.run a s)

/-- **`Additive Sq model`** — the cost model is additive over sequencing.
Required to compose cost bounds; false for some real models (depth under
parallel scheduling), which is exactly why it is a separate obligation rather
than an assumption.

Stated over `SeqOp`, not `Sequential`: additivity is a fact about the counter
and the constructor, and demanding an interpretation to state it would make the
resource column wait on the semantics column for nothing. -/
structure Additive {P : Type x} [Add P] (Sq : SeqOp C) (model : CostModel C P) where
  /-- Sequencing adds cost. -/
  eval_seq : ∀ a b, model.eval (Sq.seq a b) = model.eval a + model.eval b

/-! ### §7b. Loop structure

`Sequential` is BINARY, and a binary law does not compose a loop.  Every real
program in this repo is a `forRange` over windows, bits or primes, and until now
each paper carried its own hand-rolled induction over the unrolled fold —
GE2021's `Fold/Functional.mulAddFold_accumulates` and `Fold/Workspace`'s
invariant rule are two instances of the same three-line `List.foldl` induction,
and Gidney2025 needs the same shape.  A note in this repo's own audit records
"no ancilla LOOP rule anywhere = the real blocker".

`foldRun` is the loop's action, as data.  It is deliberately NOT an `Interp`
notion: a loop body is indexed by the loop variable, so what iterates is a
family `Nat → S → S`, and every IR produces one — `fun k s => φ.run (body k) s`.
Keeping the index type `Nat` rather than an arbitrary `ι` is a decision, not an
oversight: both audited papers loop over `List.range n`, and the rules in
`Contract.Transfer` §4b are stated over an arbitrary index LIST, which is where
the generality that gets used actually lives. -/

/-- **`foldRun step ks s`** — the state after running the indexed body once per
index in `ks`, left to right.  This is what a `forRange` denotes once its loop
is unrolled, in every IR. -/
def foldRun {S : Type w} (step : Nat → S → S) (ks : List Nat) (s : S) : S :=
  ks.foldl (fun acc k => step k acc) s

/-! ## §8. The optional aggregate

`CertifiedGadget` merely COLLECTS certificates that already exist.  It is a
convenience, never the API — a consumer that needs only cost must be able to
require only cost, or the separation bought above is given straight back. -/

/-- **`CertifiedGadget`** — the optional aggregate of the four certificate
families at one specification. -/
structure CertifiedGadget {P : Type x} [LE P] (φ : Interp Cfg C S)
    (Pre : Cfg → Prop) (decode : Cfg → S → V) (eval : Cfg → V)
    (roles : WorkspaceRoles Cfg S) (wt : Cfg → C → Prop)
    (model : CostModel C P) (budget : P) (impl : Cfg → C) : Prop where
  /-- The output decodes to the specified value. -/
  functional : FunctionalCorrect φ Pre decode eval impl
  /-- The workspace is restored, in all three roles. -/
  clean : AncillaRestored φ Pre roles impl
  /-- The emitted term is statically well-formed. -/
  layout : LayoutSafe wt Pre impl
  /-- The emitted term fits the cost budget. -/
  cost : CostBound model Pre impl budget

/-! ## §9. COMPILER CERTIFICATES

Everything above certifies ONE artifact — a gadget, at a call site, against a
specification.  A COMPILER is a different object: a *function* from source
programs to target programs, and what must be certified is a property of that
function, uniformly in the source.  The four obligations below are the
vocabulary for it, abstracted from a concrete `Circ → Rot → PPM` descent
(`FormalRV/Descent/`) so that a second compiler can instantiate them unchanged.

| what the descent proved by hand              | the obligation here |
|----------------------------------------------|---------------------|
| `SoundAt` + one lemma per source constructor  | `CompilesTo` + `SrcGrammar`/`CompilerRules` |
| `toPPMSym_elab` (parametric ⟶ ground)         | `ParametricSquare`  |
| `toPPM?_magicT` (target magic-`T` = source `T`-count) | `Anchored`  |
| `prod_dist_le` (telescoping error budget)     | `ApproxCompiles`    |

Two design decisions are load-bearing and are recorded here rather than in a
commit message.

**The obligation is an equation between `Option`s.**  A compiler is PARTIAL —
it refuses the constructors outside its fragment — and where the fragment ends
is the most audit-relevant fact about it.  Stating soundness as
`f s = (g s).map φ` puts the refusals (`none = none`) INSIDE the theorem;
stating it as `f s = some t → …` pushes them into side conditions nobody reads.

**But the biconditional is FALSE, so a one-directional variant is also needed.**
The two routes need not have the same domain of definition: in the descent, an
EMPTY loop whose body does not compile has `rots? = some []` (the fold never
runs) while the parametric compiler returns `none`.  `CompilesSoundly` is the
honest obligation there, `CompilesTo` implies it
(`CompilesTo.compilesSoundly`), and the converse is refuted by an explicit
witness (`compilesSoundly_not_compilesTo`) rather than by a caveat. -/

section Compiler

variable {Ctx : Type u} {Src : Type v} {Tgt : Type v} {Ref : Type v} {Par : Type v}

/-- **`CompilesTo Pre f g φ`** — the compiler `f` agrees, on every admissible
source program, with a REFERENCE route `g` read through the target-side
translation `φ`.

`g` is the source's own semantics-carrying image (in the descent: `toGate?`,
the `Gate`-IR meaning of a `Circ` program) and `φ` the already-certified
dictionary out of it (`gateRots ∘ gateShift off`).  Splitting the compiler's
soundness this way is what lets the target's semantics be INHERITED instead of
re-proved: every theorem about `g` and `φ` is a theorem about `f`.

`Pre` is the fragment condition (`ctrlFree`, well-scopedness, …).  It is a
parameter and not a fixed notion because it is exactly the part of a compiler
claim an auditor must read. -/
def CompilesTo (Pre : Src → Prop) (f : Src → Option Tgt) (g : Src → Option Ref)
    (φ : Ref → Tgt) : Prop :=
  ∀ s, Pre s → f s = (g s).map φ

/-- **`CompilesSoundly Pre f g φ`** — the one-directional obligation: *when* the
compiler produces output, that output is the reference route's.  Refusing to
compile is not a soundness violation.

This is the primitive whenever the two routes' domains differ, which is the
normal case for a two-stage pipeline: see the module docstring above and
`Transfer.compilesSoundly_not_compilesTo`. -/
def CompilesSoundly (Pre : Src → Prop) (f : Src → Option Tgt) (g : Src → Option Ref)
    (φ : Ref → Tgt) : Prop :=
  ∀ s t, Pre s → f s = some t → ∃ r, g s = some r ∧ t = φ r

/-- **`CompilesSeq SqS SqT f`** — `[C-Seq]` as an obligation on the COMPILER
itself: sequencing on the source is sequencing on the target, and the compiler
fails on a composite exactly when it fails on a part.

Stated over `SeqOp` on BOTH sides (§7), so it needs no interpretation on either
— the rule is about the constructors, and the semantics rides along afterwards
via `CompilesTo.seq`. -/
def CompilesSeq (SqS : SeqOp Src) (SqT : SeqOp Tgt) (f : Src → Option Tgt) : Prop :=
  ∀ a b, f (SqS.seq a b) = (f a).bind (fun x => (f b).map (fun y => SqT.seq x y))

/-! ### §9a. The rule-by-rule shape, as data

"One lemma per source constructor, each assuming the obligation for its
subprograms" is a discipline, and a discipline is a convention until it is a
type.  `SrcGrammar` is the shape of a structured source language — the FIVE
rule forms every constructor of the descent's `Circ` falls into — and
`CompilerRules` is the per-compiler obligation over it.

The split matters: `SrcGrammar` and `Generated` are facts about the SOURCE
LANGUAGE and mention no compiler at all, so they are proved ONCE per IR and
reused by every compiler out of it.  `CompilerRules` is the only per-compiler
part, and it has exactly five fields no matter how many constructors the IR
has. -/

/-- **`SrcGrammar Ctx Src`** — a structured source language, presented by the
five rule forms its constructors fall into, with a COMPILATION CONTEXT `Ctx`
(variable environment, qubit offset, …) that the structural forms may move.

* `leaf` — constructors carrying no sub-obligation.  Note this includes the
  constructors the compiler REFUSES: a rule whose two sides are both `none` has
  no sub-obligation either, so the fragment boundary is a leaf, not a special
  case.
* `seqOp` — sequencing, whose rule has two sub-obligations at the SAME context.
* `wrapSrc`/`move` — a context-changing unary wrapper (`embed o b` shifts the
  offset), whose rule's sub-obligation is at the MOVED context.
* `branch` — a parameter-level conditional, whose rule needs BOTH arms (which
  arm survives is decided at instantiation, not at compile time).
* `loop`/`enter` — an iteration, whose rule needs the body at EVERY index. -/
structure SrcGrammar (Ctx : Type u) (Src : Type v) where
  /-- The sequencing constructor. -/
  seqOp : SeqOp Src
  /-- Constructors with no sub-obligation, INCLUDING the refused ones. -/
  leaf : Src → Prop
  /-- Data of a context-changing unary wrapper. -/
  Wrap : Type v
  /-- The wrapper itself. -/
  wrapSrc : Wrap → Src → Src
  /-- How the wrapper moves the compilation context. -/
  move : Wrap → Ctx → Ctx
  /-- Data of a parameter-level branch. -/
  Br : Type v
  /-- The branch constructor. -/
  branch : Br → Src → Src → Src
  /-- Data of an iteration. -/
  Loop : Type v
  /-- The iteration constructor. -/
  loop : Loop → Src → Src
  /-- The context the body is compiled in at iteration `k`. -/
  enter : Loop → Nat → Ctx → Ctx

/-- **`Closed G Q`** — the predicate `Q` is closed under the grammar's five rule
forms.  This is the content of a rule-by-rule soundness proof, as data. -/
def Closed (G : SrcGrammar Ctx Src) (Q : Ctx → Src → Prop) : Prop :=
  (∀ ctx s, G.leaf s → Q ctx s)
    ∧ (∀ ctx a b, Q ctx a → Q ctx b → Q ctx (G.seqOp.seq a b))
    ∧ (∀ w ctx b, Q (G.move w ctx) b → Q ctx (G.wrapSrc w b))
    ∧ (∀ br ctx a b, Q ctx a → Q ctx b → Q ctx (G.branch br a b))
    ∧ (∀ l ctx b, (∀ k : Nat, Q (G.enter l k ctx) b) → Q ctx (G.loop l b))

/-- **`Generated G ctx s`** — `s` is reachable from the grammar's rule forms:
every closed predicate holds of it.

This is the COVERAGE obligation, and it is the only place the source language's
constructor list appears.  It mentions no compiler, so it is discharged once per
IR (by that IR's own induction principle) and then every compiler out of that IR
gets its assembly step for free — `CompilerRules.sound` below. -/
def Generated (G : SrcGrammar Ctx Src) (ctx : Ctx) (s : Src) : Prop :=
  ∀ Q : Ctx → Src → Prop, Closed G Q → Q ctx s

/-- **`CompilerRules G Ob`** — the per-compiler half: one field per RULE FORM,
each assuming the obligation for its subprograms.

Five fields, whatever the constructor count.  A compiler out of an 18-constructor
IR still discharges five obligations here; the 18 rule applications are the
grammar's `Generated` proof, which is compiler-independent. -/
structure CompilerRules (G : SrcGrammar Ctx Src) (Ob : Ctx → Src → Prop) : Prop where
  /-- `[C-Leaf]` — the leaves, including the refusals. -/
  R_leaf : ∀ ctx s, G.leaf s → Ob ctx s
  /-- `[C-Seq]` — both subprograms, same context. -/
  R_seq : ∀ ctx a b, Ob ctx a → Ob ctx b → Ob ctx (G.seqOp.seq a b)
  /-- `[C-Wrap]` — the body AT THE MOVED CONTEXT. -/
  R_wrap : ∀ w ctx b, Ob (G.move w ctx) b → Ob ctx (G.wrapSrc w b)
  /-- `[C-Branch]` — both arms. -/
  R_branch : ∀ br ctx a b, Ob ctx a → Ob ctx b → Ob ctx (G.branch br a b)
  /-- `[C-Loop]` — the body at EVERY index. -/
  R_loop : ∀ l ctx b, (∀ k : Nat, Ob (G.enter l k ctx) b) → Ob ctx (G.loop l b)

/-! ### §9b. The resource anchor

The obligation that makes a compiler's resource column mean anything.  Every
well-formedness law, every count-composition law and every layout law is
satisfied by the ERASING compiler that emits nothing; `Anchored` is not,
because its right-hand side is computed from the SOURCE.  `Transfer` carries the
explicit witness (`erasing_compiler_is_not_anchored`). -/

/-- A total cost model, presented as a partial one.  Compiler anchors compare a
PARTIAL source-side prediction (the source may have no `Gate` meaning at all)
against a TOTAL target-side count, so the two sides do not have the same type;
this is the coercion, and it is a `def` so that no anchor has to restate it. -/
def CostModel.asPartial {C : Type v} {P : Type x} (m : CostModel C P) :
    CostModel C (Option P) where
  name := m.name
  eval := fun c => some (m.eval c)

/-- **`Anchored srcCost tgtCost Pre f`** — whenever the compiler produces a
target program, the target's cost is EXACTLY what the source predicts.

The source model is partial (`Option P`) because a source program outside the
fragment predicts nothing; the target model is total, because a program that
exists has a count. -/
def Anchored {P : Type x} (srcCost : CostModel Src (Option P))
    (tgtCost : CostModel Tgt P) (Pre : Src → Prop) (f : Src → Option Tgt) : Prop :=
  ∀ s t, Pre s → f s = some t → srcCost.eval s = some (tgtCost.eval t)

/-- **`AnchoredBy`** — the `≤` companion, for an OPTIMISING compiler: the target
costs no more than the source predicts.  Still anchored (the bound is computed
from the source, so erasure is still excluded only if the predicted cost is a
lower bound the compiler cannot beat), but it is the weaker claim and is named
as such rather than being conflated with `Anchored`. -/
def AnchoredBy {P : Type x} [LE P] (srcCost : CostModel Src (Option P))
    (tgtCost : CostModel Tgt P) (Pre : Src → Prop) (f : Src → Option Tgt) : Prop :=
  ∀ s t, Pre s → f s = some t → ∃ p, srcCost.eval s = some p ∧ tgtCost.eval t ≤ p

/-! ### §9c. Approximate compilation

A compiler that replaces gates by approximations is correct only up to a carried
error budget.  The deviation is an ABSTRACT parameter `dev : T → T → P` into a
preordered `P`, not a norm: this module imports no analysis (invariant 2 of
`Contract/README.md`), and the abstraction is genuinely more general — the same
obligation serves an operator norm, a diamond distance, a total-variation
distance, and the discrete `0/1` deviation under which an EXACT compiler is the
`eps = 0` case. -/

/-- **`ApproxCompiles dev f g Pre eps`** — on every admissible source, the
compiled artifact deviates from the reference by at most the declared budget.

`dev` is a parameter.  Neither symmetry nor the triangle inequality is assumed:
they are false for some real deviations, and where a composition law needs the
triangle inequality it takes it as an EXPLICIT hypothesis
(`ApproxCompiles.trans`) rather than as a typeclass nobody checks. -/
def ApproxCompiles {T : Type v} {P : Type x} [Preorder P] (dev : T → T → P)
    (f g : Src → T) (Pre : Src → Prop) (eps : Src → P) : Prop :=
  ∀ s, Pre s → dev (f s) (g s) ≤ eps s

/-! ### §9d. The parametric / ground commuting square

A compiler whose output is a GROUND artifact produces one object per parameter
tuple, which is the wrong shape for a program whose whole point is that its
width is a parameter.  A PARAMETRIC compiler maps a parametric source to a
parametric target; `ParametricSquare` is the obligation that instantiating the
parametric result reproduces the ground one — and hence that every semantic fact
already proved about the ground route transfers to the parametric route with no
new semantics. -/

/-- **`ParametricSquare Pre fp elaborate fg`** — if the parametric compiler
succeeds, elaborating its output is exactly what the ground compiler produces.

One-directional, and necessarily so: the ground route can succeed where the
parametric route refuses (an empty loop never runs its body, so the ground fold
returns a result the parametric compiler could not have built).  That asymmetry
is the reason `CompilesSoundly` exists as a separate obligation. -/
def ParametricSquare (Pre : Src → Prop) (fp : Src → Option Par) (elaborate : Par → Tgt)
    (fg : Src → Option Tgt) : Prop :=
  ∀ s p, Pre s → fp s = some p → fg s = some (elaborate p)

/-- **`CertifiedCompiler`** — the optional aggregate, exactly as
`CertifiedGadget` is for a gadget: it COLLECTS a soundness certificate and a
resource anchor and creates nothing (`certifiedCompiler_iff`, `Transfer`).  A
consumer needing only the anchor must require only the anchor. -/
structure CertifiedCompiler {P : Type x} (Pre : Src → Prop) (f : Src → Option Tgt)
    (g : Src → Option Ref) (φ : Ref → Tgt) (srcCost : CostModel Src (Option P))
    (tgtCost : CostModel Tgt P) : Prop where
  /-- The compiler agrees with the reference route. -/
  sound : CompilesTo Pre f g φ
  /-- The target's cost is the source's own prediction. -/
  anchor : Anchored srcCost tgtCost Pre f

end Compiler

end FormalRV.Contract
