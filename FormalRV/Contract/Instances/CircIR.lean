/-
  FormalRV.Contract.Instances.CircIR
  ──────────────────────────────────
  The **SEMANTICS tier** of the `Circ` instance: the interpretations of
  `FormalRV.Shor.Program.GateLang.Circ`, and the transports that need them.

  This is the module that makes the contract vocabulary's IR-parameterisation
  pay: `GateIR.lean` shows the obligations serve a second *gadget*, and this
  shows they serve a second *IR*, with a genuinely different shape:

  | | `Gate` | `Circ` |
  |---|---|---|
  | circuits | 5 constructors, reversible-classical | 18 constructors, incl. `H`/`Rz`/`measure`/`cif` |
  | cost | a scalar `Nat` | a **vector** (`t`, `cliff`, `rot`, `meas`) … |
  | cost domain | total | … that is **partial** — `prim`/`call`/`inv` have no cost |

  Both are `CostModel C P` for the ONE `P`-polymorphic `CostBound`.  The repo
  currently carries four unrelated cost abstractions (`Framework.CostModel`,
  `Resource.HasResourceCount`, the pilot's own `CostModel`, and
  `GateLang.Cost`); this instance is the demonstration that the generic one
  subsumes at least the scalar and the vector case in a single relation.

  ## Partiality is carried in the ORDER, not swallowed

  `Circ.cost?` returns `Option Cost`: a `prim`, an un-inlined `call` or an
  unresolved `inv` costs `none`, because an opaque named unitary must never
  read as a silent zero (GateLang.lean §9).  Rather than discard that with
  `.getD {}`, the cost model is valued in `Option Cost` under an order in which
  **`none` is below nothing and above nothing**.  Consequently

      CostBound (costModel …) Pre impl (some budget)

  is UNSATISFIABLE for any program whose cost is undefined — the resource claim
  simply cannot be stated about a circuit nobody can emit.  That is the
  `#guard c.costDefined` discipline, promoted from a build-time check on one
  program to a property of the obligation itself.  The order, the model and the
  composition lemmas all live in `CircSyntax.lean`, since none of them mentions
  a state space.

  ## Where this module sits

  The syntactic half of this instance — the layout predicates, the width
  function, the cost model, and every composition lemma for them — is
  `Contract/Instances/CircSyntax.lean`, one tier BELOW, because none of it
  mentions an `Interp`.  It used to live here, which meant a layout certificate
  had to import the `Circ` semantics to reach `confinedTo`;
  `scripts/checks/check_layering.py` R10 flagged that as an upward edge and the split
  is the repair.  Both files share the namespace `FormalRV.Contract.CircIR`, so
  the split is invisible to consumers and importing `CircIR` still yields the
  whole instance.

  Like `GateIR`, this is an INSTANCE module and therefore sits above the IR it
  instantiates.  `Contract.Obligation` and `Contract.Transfer` import nothing
  from `FormalRV`; only the instance modules name `Circ`.
-/
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Contract.Instances.GateIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Contract.CircIR

open FormalRV.Shor.Program.GateLang

universe u

variable {Cfg : Type u}

/-! ## §1. The interpretation

`Circ.applyNat` is the basis-state semantics of the reversible fragment.  Its
`seq` arm is composition of actions definitionally, so the sequential law is
`rfl` here exactly as it is for `Gate`. -/

/-- **The `Circ` interpretation** at a fixed parameter environment.  `impl`
produces an already-instantiated circuit, which is the language's own
parametric-to-concrete boundary (`Circ.instantiate`). -/
def interp (env : VarEnv) (inState : Cfg → (Nat → Bool)) :
    Interp Cfg Circ (Nat → Bool) where
  run := Circ.applyNat env
  inState := inState

@[simp] theorem interp_run (env : VarEnv) (inState : Cfg → (Nat → Bool)) :
    (interp env inState).run = Circ.applyNat env := rfl

@[simp] theorem interp_inState (env : VarEnv) (inState : Cfg → (Nat → Bool)) :
    (interp env inState).inState = inState := rfl

theorem out_eq (env : VarEnv) (inState : Cfg → (Nat → Bool)) (impl : Cfg → Circ)
    (c : Cfg) : (interp env inState).out impl c = Circ.applyNat env (impl c) (inState c) :=
  rfl

/-- The sequential law for `Circ`.  The constructor it attaches an action to is
`CircSyntax`'s `seqOp`, which the layout and cost columns already compose over
without ever naming this interpretation. -/
def sequential (env : VarEnv) (inState : Cfg → (Nat → Bool)) :
    Sequential (interp env inState) where
  toSeqOp := seqOp
  run_seq _ _ _ := rfl

/-! ## §2. THE SECOND INTERPRETATION — `Circ.denote`

★ `Circ.applyNat` is not enough for a real program, and the gap is not marginal.

`applyNat` takes NO `ArrEnv` and has NO classical register, so `applyNatDefined` is false for every
gadget that reads a lookup table (`GExpr.idx "T"`) or performs a measured uncompute (`Circ.mz` =
`measure ; cif`).  In the GE2021 program that is `unaryQROMSeg`, `mzDescending`,
`powerProductRelease`, `maskedPhaseFlips`, and therefore `phaseupPP`, `gLaAt`, `gLaRunwayAt` and
everything above them — i.e. all of the modular arithmetic except the adders.  A `FunctionalCorrect`
stated in `interp` about any of those would be a statement about a silent identity, which is worse
than no statement at all.

`Circ.denote` is the language's own richer semantics, over `(qubits, classical bits)` pairs and WITH
the `ArrEnv`.  It is the honest home for those gadgets, and it is an `Interp` like any other — this
is an added instance, not a second vocabulary.  §3 makes that machine-checked. -/

/-- The state of the richer semantics: qubit register and classical-bit register. -/
abbrev DState : Type := (Nat → Bool) × (Nat → Bool)

/-- **The `Circ.denote` interpretation.** -/
def denoteInterp (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → DState) :
    Interp Cfg Circ DState where
  run := Circ.denote env aenv
  inState := inState

@[simp] theorem denoteInterp_run (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → DState) :
    (denoteInterp env aenv inState).run = Circ.denote env aenv := rfl

/-- Sequencing is composition of actions here too, by `rfl` — so all of `Transfer` §4 is available
in this interpretation at zero proof cost. -/
def denoteSequential (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → DState) :
    Sequential (denoteInterp env aenv inState) where
  toSeqOp := seqOp
  run_seq _ _ _ := rfl

/-- The honest static guard for this interpretation: `basisDefined` ALONE — `measure`, `cif` and
array reads are inside this semantics' domain, unlike `applyNat`'s.  ⚠ `basisDefined` is NOT a
complete guard: its catch-all arm accepts `.Rz`, which `Circ.denote` erases (`.Rz _ _, s => s`).
The guarded wrapper `Circ.denote?` that used to advertise this was deleted 2026-08-13 as dead
code; the guard belongs at the call site, where the caller can also rule out `Rz`. -/
def denoteWellFormed : Cfg → Circ → Prop := fun _ c => c.basisDefined = true

/-! ### §2b. ★ THE LOOP RULE for the workspace column

`Contract.Sequential` is BINARY (`Obligation.lean:363`), and until now there was no loop or fold
rule for ANY ancilla obligation, in any IR — while every GE2021 gadget is a loop.  So the binary
composition rules bought two-gadget composites and nothing more.

⚠ UPDATED 2026-07-29.  The paragraph here used to say the gap closes in this module "rather than in
`Transfer.lean`, because it is not a fact about the obligations: it is a fact about `Circ.denote`'s
own `List.foldl`".  Half of that was right and half was wrong, and the wrong half cost a duplicate.
What is `Circ`-specific is that all three loop constructors DENOTE as a left fold of the body's
action over the trip range (`GateLang.lean:938–946`) — that part genuinely belongs here.  The
induction over the fold is not `Circ`-specific at all, and GE2021 proved it a second time for the
VALUE column, where an invariant is not the right shape.  Both inductions now live once in
`Contract.Transfer` §4b (`invariant_foldRun`, `accumulates_foldRun`); this module supplies the
`Circ`-side spelling and the three constructor arms.

⚠ Note what the step hypothesis demands: preservation **from an arbitrary state satisfying the
invariant**, not merely from the loop's own entry state.  That is the price of a loop rule and it
is real — a frame-shaped lemma (∀-state) satisfies it, a register-shaped one stated only at its own
`inState` does not.  Triaging each gadget's frame lemma for ∀-state-ness is the work; this rule is
not. -/

/-- The engine: an invariant preserved by each step survives a left fold.  Stated over an arbitrary
state type so both interpretations and both loop directions reuse it.

★ The induction itself is NOT here any more.  It is `Contract.Transfer` §4b's `invariant_foldRun`,
the paper-agnostic loop rule, and this is its `Circ`-side spelling — the two differ only in the
argument order of the step function (`S → Nat → S` here, `Nat → S → S` there, which is the form the
accumulation rule needs).  Keeping this name is deliberate: five theorems below and both papers
cite it, and re-pointing them all at the generic rule would churn call sites to no benefit. -/
theorem foldl_invariant {S : Type} (inv : S → Prop) (f : S → Nat → S)
    (hf : ∀ s k, inv s → inv (f s k)) :
    ∀ (ks : List Nat) (s : S), inv s → inv (ks.foldl f s) :=
  FormalRV.Contract.invariant_foldRun (step := fun k s => f s k) (fun k s hs => hf s k hs)

/-- **★ `Circ.denote` of a `forRange` preserves any per-iteration invariant.** -/
theorem denote_forRange_invariant (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv ((List.range _).foldl
    (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s)
  exact foldl_invariant inv _ hstep _ s hs

/-- The same for `forRangeH` — its `denote` arm is the SAME left fold (`GateLang.lean:941–943`),
so the two constructors differ only in the `Gate`/`EGate` association they emit, never in action. -/
theorem denote_forRangeH_invariant (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRangeH v lo hi b) s) :=
  denote_forRange_invariant env aenv v lo hi b inv hstep

/-- …and for `forRangeDown`, which folds over the REVERSED range and binds `k` directly. -/
theorem denote_forRangeDown_invariant (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.denote ((v, k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRangeDown v hi b) s) := by
  intro s hs
  show inv (((List.range _).reverse).foldl
    (fun acc k => Circ.denote ((v, k) :: env) aenv b acc) s)
  exact foldl_invariant inv _ hstep _ s hs

/-! ### ★★★ THE GENERIC FRAME — from a footprint fact to a semantic one

`CircSyntax`'s `confinedTo` / `confinedIn` are containment facts about the emitted TERM: they say
which wires a circuit *touches*, and — as that module's own header records — carry "no `Interp`, no
state space, no `applyNat`/`denote`".  So a footprint certificate could not, on its own, license the
one thing a composite proof actually needs: **that every other wire is left alone.**

`denote_frame` is that missing half, proved once by structural induction over all eighteen
constructors instead of per gadget.  §2's note above says "triaging each gadget's frame lemma for
∀-state-ness is the work"; this discharges that work generically, since the statement is ∀-state by
construction and therefore feeds the loop rules directly.

Two details make it come out cleanly:

* **Both components.** `Circ.wires` lists a `measure`'s classical slot (`.measure q c ⇒ [q, c]`) and
  a `cif`'s guard, so the classical register is covered by the same hypothesis as the qubit one.
* **`ite` picks the same branch twice.** `Circ.wires`'s `.ite` arm EVALUATES the predicate, exactly
  as `denote` does, so the frame needs the untouched-branch's wires nowhere.

The `.H`, `.Rz`, `.prim`, `.call` and `.inv` arms are free: `denote` sends all five to the identity.
That is also why this lemma is safe on an un-expanded `call` — the `.call` trap makes `wires` empty,
but it makes `denote` the identity too, so the two degenerate together rather than into unsoundness.

## ⚠ `embedFree` is REQUIRED, and the reason is a genuine asymmetry — not defensive noise

`Circ.embed o b` shifts the QUBIT indices by `o` but passes the CLASSICAL register through
**unshifted** (`GateLang.lean`: `.embed o b, s => (fun i => …inner.1 (i - d)…, inner.2)`), whereas
`Circ.wires`'s `.embed` arm shifts EVERYTHING it finds, classical slots included. So for a `b`
containing `measure q c`, the frame hypothesis is about the shifted slot `o + c` while `denote`
writes the unshifted slot `c`, and the classical half is simply FALSE.
`denote_frame_classical_needs_embedFree` below exhibits that failure concretely.

The QUBIT half alone needs no such hypothesis — under `embed` it goes through, because the shift
applies to both sides there. It is stated separately as `denote_frame_qubit_of_embedFree` only
because it is extracted from this induction; nothing here depends on the stronger form. -/

/-- The engine, with the trip range respected.  `foldl_invariant` above demands preservation at
EVERY `k`; a frame only has it for the `k` the loop actually visits, which is what
`mem_wires_forRange` supplies. -/
theorem foldl_invariant_mem {S : Type} (inv : S → Prop) (f : S → Nat → S) :
    ∀ (ks : List Nat), (∀ s k, k ∈ ks → inv s → inv (f s k)) →
      ∀ (s : S), inv s → inv (ks.foldl f s) := by
  intro ks
  induction ks with
  | nil => intro _ s hs; exact hs
  | cons k ks ih =>
      intro hf s hs
      exact ih (fun t j hj ht => hf t j (List.mem_cons_of_mem k hj) ht) (f s k)
        (hf s k (List.mem_cons_self ..) hs)

/-! ### ★★ THE BOUNDED LOOP RULES — `hstep` only where the loop goes

`denote_forRange_invariant` above demands the step at EVERY `k : Nat`. A loop visits only
`k < hi − lo`, so that hypothesis is strictly stronger than the conclusion needs — and the difference
is not academic. A per-iteration step whose proof rests on a LAYOUT bound (window `k`'s workspace
below some fixed wire) holds for small `k` and fails for large `k`; with the ∀-`k` rule such a step
cannot be fed to the loop at all, even though the loop never reaches the failing indices.

★ The engine for this already existed — `foldl_invariant_mem` below, added for the frame column. These
two theorems are only its `forRange` spelling, which is why they are five lines rather than an
induction. Recorded because the gap was in the SPELLING, not the mathematics: the bounded fold rule
was present and the bounded loop rule was missing, so a caller with a bounded step had nothing to
call. -/

/-- **★★ `Circ.denote` of a `forRange`, with the step required only at the indices visited.** -/
theorem denote_forRange_invariant_lt (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, k < hi.eval env aenv - lo.eval env aenv → inv s →
      inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv ((List.range _).foldl
    (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s)
  exact foldl_invariant_mem inv _ _
    (fun t k hk ht => hstep t k (List.mem_range.mp hk) ht) s hs

/-- The `forRangeH` twin — the same left fold, so the same proof. -/
theorem denote_forRangeH_invariant_lt (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, k < hi.eval env aenv - lo.eval env aenv → inv s →
      inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRangeH v lo hi b) s) :=
  denote_forRange_invariant_lt env aenv v lo hi b inv hstep

/-- ⚠★ **The bounded rule is STRICTLY weaker in its hypothesis, and that is the whole point.**  The
unbounded rule is recovered by ignoring the bound, so nothing is lost by preferring the bounded one —
but a step available only below a bound cannot be fed to the unbounded rule at all. -/
theorem denote_forRange_invariant_of_forall (env : VarEnv) (aenv : ArrEnv) (v : String)
    (lo hi : GExpr) (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRange v lo hi b) s) :=
  denote_forRange_invariant_lt env aenv v lo hi b inv (fun s k _ hs => hstep s k hs)

/-! ### ★★★★ THE INDEXED LOOP RULES — an invariant that may depend on HOW FAR the loop has run

Every rule above carries an invariant of type `S → Prop`, i.e. one that must hold identically at
every point of the loop.  That is the right shape for a frame ("this wire is never touched") and the
wrong shape for arithmetic.  A long division's invariant is *"after `m` steps the accumulator is
`v % (modulus * 2^(D-m-cl))`"*; a lookup's is *"after `m` steps the entries below `2^(1+m)` are
correct and the rest are still clean"*.  Neither can be stated as an `S → Prop`, so neither loop
could be closed with the rules above — not because the mathematics was missing but because the
SPELLING was, exactly as the note above records for the bounded rules.

★ The engine is the same three-line induction; only the invariant's type changes, from `S → Prop` to
`Nat → S → Prop`.  The unindexed rules are recovered by ignoring the index. -/

/-- **★★★★ THE INDEXED FOLD RULE.**  The invariant is allowed to depend on the number of iterations
completed, and the step only has to advance it by one. -/
theorem foldl_invariant_idx {S : Type} (inv : Nat → S → Prop) (f : S → Nat → S) :
    ∀ n, (∀ s k, k < n → inv k s → inv (k + 1) (f s k)) →
      ∀ s, inv 0 s → inv n ((List.range n).foldl f s) := by
  intro n
  induction n with
  | zero => intro _ s hs; exact hs
  | succ m ih =>
      intro hf s hs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hf _ m (Nat.lt_succ_self m)
        (ih (fun t k hk ht => hf t k (Nat.lt_succ_of_lt hk) ht) s hs)

/-- **★★★★ …and its `Circ.denote` spelling.**  The step is required only at the indices the loop
visits, and may assume the invariant at exactly the index it is advancing.

★ The index is the ITERATION COUNT `k`, not the loop variable's value `lo.eval env aenv + k`.  State
the invariant in `k` — the `forRange` arm binds the sum, so an invariant phrased in the bound value
will not line up with the step case. -/
theorem denote_forRange_invariant_idx (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : Nat → DState → Prop)
    (hstep : ∀ s k, k < hi.eval env aenv - lo.eval env aenv → inv k s →
      inv (k + 1) (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv 0 s →
      inv (hi.eval env aenv - lo.eval env aenv)
        (Circ.denote env aenv (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv _ ((List.range _).foldl
    (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s)
  exact foldl_invariant_idx inv _ _ hstep s hs

/-- The `forRangeH` twin — the same left fold, so the same proof. -/
theorem denote_forRangeH_invariant_idx (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (inv : Nat → DState → Prop)
    (hstep : ∀ s k, k < hi.eval env aenv - lo.eval env aenv → inv k s →
      inv (k + 1) (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv 0 s →
      inv (hi.eval env aenv - lo.eval env aenv)
        (Circ.denote env aenv (Circ.forRangeH v lo hi b) s) :=
  denote_forRange_invariant_idx env aenv v lo hi b inv hstep

/-- ⚠★★ **The indexed rule SUBSUMES the unindexed one**, so nothing is lost by preferring it — a
constant invariant is an indexed one that ignores its index.  Stated to keep the two families from
drifting apart. -/
theorem denote_forRange_invariant_lt_of_idx (env : VarEnv) (aenv : ArrEnv) (v : String)
    (lo hi : GExpr) (b : Circ) (inv : DState → Prop)
    (hstep : ∀ s k, k < hi.eval env aenv - lo.eval env aenv → inv s →
      inv (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (Circ.forRange v lo hi b) s) :=
  fun s hs => denote_forRange_invariant_idx env aenv v lo hi b (fun _ t => inv t) hstep s hs

/-- No `Circ.embed` anywhere.  Required by the classical half of the frame — see the note above. -/
def embedFree : Circ → Bool
  | .embed _ _ => false
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => embedFree b
  | .ite _ a b | .seq a b => embedFree a && embedFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedFree b
  | _ => true

/-- **★★★ THE FRAME.**  A wire the circuit does not touch is unchanged by `Circ.denote`, on the
qubit register AND on the classical register, at every state and every environment. -/
theorem denote_frame : ∀ (c : Circ), embedFree c = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (s : DState) (p : Nat), p ∉ c.wires env aenv →
      (Circ.denote env aenv c s).1 p = s.1 p ∧ (Circ.denote env aenv c s).2 p = s.2 p := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | H q => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | Rz q k => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | prim n args => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | call n args => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | embed o b _ => intro he; exact absurd he (by simp [embedFree])
  | X q =>
      intro _ env aenv s p hp
      simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
      refine ⟨?_, rfl⟩
      show (if p = q.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp]
  | CX a b =>
      intro _ env aenv s p hp
      simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
      refine ⟨?_, rfl⟩
      show (if p = b.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp.2]
  | CCX a b c =>
      intro _ env aenv s p hp
      simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
      refine ⟨?_, rfl⟩
      show (if p = c.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp.2.2]
  | measure q c =>
      intro _ env aenv s p hp
      simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
      refine ⟨rfl, ?_⟩
      show (if p = c.eval env aenv then _ else s.2 p) = s.2 p
      rw [if_neg hp.2]
  | cif c b ih =>
      intro he env aenv s p hp
      simp only [Circ.wires, List.mem_cons, not_or] at hp
      show ((if s.2 (c.eval env aenv) then Circ.denote env aenv b s else s).1 p = s.1 p
        ∧ (if s.2 (c.eval env aenv) then Circ.denote env aenv b s else s).2 p = s.2 p)
      split
      · exact ih he env aenv s p hp.2
      · exact ⟨rfl, rfl⟩
  | ctrl q b ih =>
      intro he env aenv s p hp
      simp only [Circ.wires, List.mem_cons, not_or] at hp
      show ((if s.1 (q.eval env aenv) then Circ.denote env aenv b s else s).1 p = s.1 p
        ∧ (if s.1 (q.eval env aenv) then Circ.denote env aenv b s else s).2 p = s.2 p)
      split
      · exact ih he env aenv s p hp.2
      · exact ⟨rfl, rfl⟩
  | ite pr a b iha ihb =>
      intro he env aenv s p hp
      simp only [embedFree, Bool.and_eq_true] at he
      show ((if pr.eval env aenv then Circ.denote env aenv a s else Circ.denote env aenv b s).1 p
          = s.1 p
        ∧ (if pr.eval env aenv then Circ.denote env aenv a s else Circ.denote env aenv b s).2 p
          = s.2 p)
      have hw : (Circ.ite pr a b).wires env aenv
          = if pr.eval env aenv then a.wires env aenv else b.wires env aenv := rfl
      rw [hw] at hp
      split at hp
      · next h => rw [if_pos h]; exact iha he.1 env aenv s p hp
      · next h => rw [if_neg h]; exact ihb he.2 env aenv s p hp
  | seq a b iha ihb =>
      intro he env aenv s p hp
      simp only [embedFree, Bool.and_eq_true] at he
      rw [wires_seq] at hp
      have hpa : p ∉ a.wires env aenv := fun h => hp (List.mem_append_left _ h)
      have hpb : p ∉ b.wires env aenv := fun h => hp (List.mem_append_right _ h)
      obtain ⟨h1, h2⟩ := iha he.1 env aenv s p hpa
      obtain ⟨h3, h4⟩ := ihb he.2 env aenv (Circ.denote env aenv a s) p hpb
      show ((Circ.denote env aenv b (Circ.denote env aenv a s)).1 p = s.1 p
        ∧ (Circ.denote env aenv b (Circ.denote env aenv a s)).2 p = s.2 p)
      exact ⟨h3.trans h1, h4.trans h2⟩
  | forRange v lo hi b ih =>
      intro he env aenv s p hp
      refine foldl_invariant_mem (fun t => t.1 p = s.1 p ∧ t.2 p = s.2 p) _ _ ?_ s ⟨rfl, rfl⟩
      intro t k hk ht
      have hkr : k < hi.eval env aenv - lo.eval env aenv := by
        simpa using List.mem_range.mp hk
      have hpb : p ∉ b.wires ((v, lo.eval env aenv + k) :: env) aenv := fun h =>
        hp ((mem_wires_forRange env aenv v lo hi b p).mpr ⟨k, hkr, h⟩)
      obtain ⟨h1, h2⟩ := ih he ((v, lo.eval env aenv + k) :: env) aenv t p hpb
      exact ⟨h1.trans ht.1, h2.trans ht.2⟩
  | forRangeH v lo hi b ih =>
      intro he env aenv s p hp
      refine foldl_invariant_mem (fun t => t.1 p = s.1 p ∧ t.2 p = s.2 p) _ _ ?_ s ⟨rfl, rfl⟩
      intro t k hk ht
      have hkr : k < hi.eval env aenv - lo.eval env aenv := by
        simpa using List.mem_range.mp hk
      have hpb : p ∉ b.wires ((v, lo.eval env aenv + k) :: env) aenv := fun h =>
        hp ((mem_wires_forRangeH env aenv v lo hi b p).mpr ⟨k, hkr, h⟩)
      obtain ⟨h1, h2⟩ := ih he ((v, lo.eval env aenv + k) :: env) aenv t p hpb
      exact ⟨h1.trans ht.1, h2.trans ht.2⟩
  | forRangeDown v hi b ih =>
      intro he env aenv s p hp
      refine foldl_invariant_mem (fun t => t.1 p = s.1 p ∧ t.2 p = s.2 p) _ _ ?_ s ⟨rfl, rfl⟩
      intro t k hk ht
      have hkr : k < hi.eval env aenv := by
        have := List.mem_reverse.mp hk
        simpa using List.mem_range.mp this
      have hpb : p ∉ b.wires ((v, k) :: env) aenv := fun h =>
        hp ((mem_wires_forRangeDown env aenv v hi b p).mpr ⟨k, hkr, h⟩)
      obtain ⟨h1, h2⟩ := ih he ((v, k) :: env) aenv t p hpb
      exact ⟨h1.trans ht.1, h2.trans ht.2⟩
  | cifPar v n c q b ih =>
      intro he env aenv s p hp
      refine foldl_invariant_mem (fun t => t.1 p = s.1 p ∧ t.2 p = s.2 p) _ _ ?_ s ⟨rfl, rfl⟩
      intro t k hk ht
      have hkr : k < n.eval env aenv := by simpa using List.mem_range.mp hk
      by_cases hq : q.eval ((v, k) :: env) aenv = true
      · have hpb : p ∉ b.wires ((v, k) :: env) aenv := fun h =>
          hp ((mem_wires_cifPar env aenv v n c q b p).mpr (Or.inr ⟨k, hkr, hq, Or.inr h⟩))
        rw [if_pos hq]
        split
        · obtain ⟨h1, h2⟩ := ih he ((v, k) :: env) aenv t p hpb
          exact ⟨h1.trans ht.1, h2.trans ht.2⟩
        · exact ht
      · rw [if_neg hq]; exact ht

/-- The qubit half, as a standalone rewrite. -/
theorem denote_frame_qubit (env : VarEnv) (aenv : ArrEnv) (c : Circ) (he : embedFree c = true)
    (s : DState) (p : Nat) (hp : p ∉ c.wires env aenv) :
    (Circ.denote env aenv c s).1 p = s.1 p :=
  (denote_frame c he env aenv s p hp).1

/-- The classical half, as a standalone rewrite. -/
theorem denote_frame_classical (env : VarEnv) (aenv : ArrEnv) (c : Circ) (he : embedFree c = true)
    (s : DState) (p : Nat) (hp : p ∉ c.wires env aenv) :
    (Circ.denote env aenv c s).2 p = s.2 p :=
  (denote_frame c he env aenv s p hp).2

/-- **★ The frame, from a footprint certificate.**  This is the intended entry point: any
`confinedIn` result — of which the repo already has several, all proved with no semantics in
sight — becomes a semantic frame for every wire outside the set. -/
theorem denote_frame_of_confinedIn (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (prog : Circ) (he : embedFree prog = true) (h : confinedIn env aenv S c prog) (s : DState)
    (p : Nat) (hp : ¬ S c p) :
    (Circ.denote env aenv prog s).1 p = s.1 p ∧ (Circ.denote env aenv prog s).2 p = s.2 p :=
  denote_frame prog he env aenv s p (fun hmem => hp (h p hmem))

/-- **★★ THE `embedFree` HYPOTHESIS IS LOAD-BEARING — the failure, exhibited.**

`embed 100 (measure 0 5)` has `wires = [100, 105]`, so slot `5` is OUTSIDE the footprint; but
`denote` writes the classical register at the UNSHIFTED slot `5`, because `embed`'s `.2` component
is `inner.2` with no shift applied. On the state that has qubit `100` set, slot `5` flips from
`false` to `true` while the frame would have claimed it unchanged.

So the classical frame is not merely unproved without `embedFree` — it is false. -/
theorem denote_frame_classical_needs_embedFree :
    ∃ (c : Circ) (s : DState) (p : Nat),
      p ∉ c.wires [] [] ∧ (Circ.denote [] [] c s).2 p ≠ s.2 p := by
  refine ⟨Circ.embed (.lit 100) (Circ.measure (.lit 0) (.lit 5)),
    (fun w => decide (w = 100), fun _ => false), 5, ?_, ?_⟩
  · show (5 : Nat) ∉ [(100 : Nat), 105]
    simp
  · show (if (5 : Nat) = 5 then decide (0 + 100 = 100) else false) ≠ false
    simp

/-! ### ★★★ THE TARGET-ONLY FRAME — a register a circuit READS but never WRITES

`denote_frame` is keyed on `Circ.wires`, which lists every wire a circuit MENTIONS — controls
included.  So it cannot express the commonest frame in a lookup-based circuit: *the address register
is consulted as a CCX control and never driven, therefore it survives*.

`Circ.writeWires` is exactly that notion (`.CX _ b => [b]`, `.CCX _ _ c => [c]`, controls dropped),
and it is a SOUND OVER-APPROXIMATION of the qubit writes:

* `.measure q _ => [q]` names the QUBIT, while `Circ.denote`'s measure arm writes only the classical
  slot.  That is a known unsoundness of `writeWires` as a footprint key — and it points the SAFE
  way here: `writeWires` claims MORE qubit writes than occur, so `p ∉ writeWires` still implies `p`
  is undriven.  (It is exactly why the CLASSICAL half is false; `denote_frame_classical_needs_writeWires`
  below exhibits that.)
* `.ctrl _ b => b.writeWires` over-approximates too: `denote` runs `b` only when the control is set.
* `.H`, `.Rz`, `.prim`, `.call`, `.inv` are `[]` on both sides — `denote` sends all five to the
  identity.

No `embedFree` guard is needed: the qubit component and `writeWires` shift together under `.embed`.
That was only ever the classical half's problem. -/

/-! ### ★★★ A FRAME THROUGH A LOAD/ACT/UNLOAD PALINDROME

GE2021's shipped per-window body is `c₁ ⨾ c₂ ⨾ inner ⨾ c₂ ⨾ c₁` — two `copyWindowTo` calls that load an
address zone, the lookup-add, then the same two calls unloading it
(`GE2021/Fold/TwoPass.gLaRwAtLoaded_is_loadUnload`).  Every frame theorem about the middle factor was
therefore about only part of the shipped term.

★ This lemma lifts them.  A wire framed by each of the three factors individually is framed by the
whole five-factor body — so a frame proved for `inner` plus two cheap wrapper frames gives a frame for
the shipped body, with no new footprint reasoning.

The hypotheses are ∀-STATE on purpose: the wrapper runs at four different intermediate states, and a
frame keyed to one entry state could not be applied at all four. -/

/-- **★★★ A frame survives a load/act/unload wrapper.**

Generic in all three circuits; nothing here knows that `c₁`/`c₂` are copies or that `inner` is a
lookup-add.  Note the wrapper factors appear twice each and the hypotheses are used at both
occurrences, which is why they must be ∀-state. -/
theorem denote_frame_loadUnload (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ)
    (p : Nat)
    (h₁ : ∀ x : DState, (Circ.denote env aenv c₁ x).1 p = x.1 p)
    (h₂ : ∀ x : DState, (Circ.denote env aenv c₂ x).1 p = x.1 p)
    (hi : ∀ x : DState, (Circ.denote env aenv inner x).1 p = x.1 p)
    (s : DState) :
    (Circ.denote env aenv
      (Circ.seq c₁ (Circ.seq c₂ (Circ.seq inner (Circ.seq c₂ c₁)))) s).1 p = s.1 p := by
  show (Circ.denote env aenv c₁
      (Circ.denote env aenv c₂
        (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ s))))).1 p = s.1 p
  rw [h₁, h₂, hi, h₂, h₁]

/-- ★ **And the wrapper is INVISIBLE to a framed wire even when `inner` moves it.**  The conclusion is
`inner`'s action at the state the loads produce — so a VALUE theorem about `inner` transports through the
wrapper too, once the caller knows what the loads did. -/
theorem denote_loadUnload_reduces_to_inner (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ)
    (p : Nat)
    (h₁ : ∀ x : DState, (Circ.denote env aenv c₁ x).1 p = x.1 p)
    (h₂ : ∀ x : DState, (Circ.denote env aenv c₂ x).1 p = x.1 p)
    (s : DState) :
    (Circ.denote env aenv
      (Circ.seq c₁ (Circ.seq c₂ (Circ.seq inner (Circ.seq c₂ c₁)))) s).1 p
      = (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ s))).1 p := by
  show (Circ.denote env aenv c₁
      (Circ.denote env aenv c₂
        (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ s))))).1 p = _
  rw [h₁, h₂]

/-! ### ★★★ TWO-PASS ACCUMULATION — a register TRADE, composed generically

`gMultiplicationRwLoaded` is `gMultiplyAddRwLoaded[pass=0] ⨾ gMultiplyAddRwLoaded[pass=1]`
(`GE2021Paper.lean:366-379`), and the two passes **trade registers** — the paper's `swap(w,p)`
compiled to a static circuit, so `pass` flips which register is read and which is written.

★ **The consequence, and it is the whole difficulty:** pass 1's target holds `p`, which is NOT zero.
A statement of the form "the target ends holding the product" — i.e. anything with a
zero-accumulator hypothesis — is **UNINSTANTIABLE at pass 1**, and inserting a zeroing stage would
edit the frozen program.  So the composition has to be stated on the INCREMENT, never on the value.

That is the same correction `Fold/Functional.mulAddFold_accumulates_inv` made for the window fold
after the ∀-state version was found degenerate: an accumulation rule must say `decode after =
decode before + x`, from an arbitrary state satisfying an invariant.  This lemma is that shape for a
two-pass trade, and it never mentions zero.

The boundary, as elsewhere in this section: the four per-pass facts are the work (each pass writes
its own register and FRAMES the other's); the composition below is free. -/

/-- **★★★ Two passes that trade registers each accumulate into their own.**

`decX`/`decY` are the two registers' decodes; `a`/`b` the two increments.  Four per-pass obligations:
each pass accumulates into its target and frames the other register, and the invariant survives the
first pass.

⚠ No hypothesis says either register starts at `0`, and none can: at pass 1 the target holds the
running product.  `decX s + a` rather than `a` is the load-bearing shape. -/
theorem denote_two_pass_accumulates (env : VarEnv) (aenv : ArrEnv) (A B : Circ)
    (inv : DState → Prop) (decX decY : DState → Nat) (a b : Nat)
    (hAinv : ∀ s, inv s → inv (Circ.denote env aenv A s))
    (hAx : ∀ s, inv s → decX (Circ.denote env aenv A s) = decX s + a)
    (hBx : ∀ s, inv s → decX (Circ.denote env aenv B s) = decX s)
    (hAy : ∀ s, inv s → decY (Circ.denote env aenv A s) = decY s)
    (hBy : ∀ s, inv s → decY (Circ.denote env aenv B s) = decY s + b)
    (s : DState) (hs : inv s) :
    decX (Circ.denote env aenv (Circ.seq A B) s) = decX s + a
    ∧ decY (Circ.denote env aenv (Circ.seq A B) s) = decY s + b := by
  have hseq : Circ.denote env aenv (Circ.seq A B) s
      = Circ.denote env aenv B (Circ.denote env aenv A s) := rfl
  rw [hseq]
  exact ⟨(hBx _ (hAinv s hs)).trans (hAx s hs),
    (hBy _ (hAinv s hs)).trans (by rw [hAy s hs])⟩

/-- ⚠★★ **The zero-accumulator form is UNINSTANTIABLE for a trade** — recorded so nobody reaches for
it.  If both passes were required to start from a zero target, the second pass would need
`decX s = 0` at a state produced by the first pass, which has just set `decX s = 0 + a`.  At `a ≠ 0`
the two demands are contradictory.

This is the `mulAddFold_accumulates` lesson in a second place: a ∀-state accumulation hypothesis that
mentions an absolute value rather than an increment is satisfiable only where the value happens to
hold, and a fold visits states where it does not. -/
theorem two_pass_zero_accumulator_is_contradictory (a : Nat) (ha : a ≠ 0) :
    ¬ ∃ d : Nat, d = 0 ∧ d = 0 + a := by
  rintro ⟨d, h0, ha'⟩
  omega

/-! ### ★★★ FRAME ⇒ PRESERVATION — the transfer, once and for all

Every "gadget `c` preserves invariant field `X`" theorem in this repo has the same two-step shape: a
FRAME says the gadget does not move the field's wires, and the field's hypothesis says what those
wires held.  The transfer between them carries no information at all — it is `Eq.trans`.

Stating it once collapses a whole family.  `GE2021/Fold/Preservation.lean` carried NINE near-identical
per-factor field theorems (three gadgets × three fields) before this lemma existed; each was fifteen
lines of restated quantifiers around a single `.trans`.  The CONTENT of that file is its frames and
its value theorems; the field-shaped wrappers were noise.

The abstraction boundary this fixes:

* **per-gadget, and irreducible:** the FRAME — which wires the gadget drives, on which observable
  (`Circ.wires` vs `Circ.writeWires`), and why.  That is where all the work is.
* **generic, and free:** the transfer below.  It knows nothing about the gadget, the field, the index
  family, or the values.

⚠ It does NOT apply to a field the gadget genuinely acts on.  `word_clean` is destroyed and
re-established inside a window; `high_clean` is restored by an adder that drives its addend.  Those
need value theorems, and no amount of framing produces them — which is exactly why keeping the two
kinds textually distinct is worth something. -/

/-- **★★★ A framed wire family keeps its values.**

`F` is the wire family, `dom` its index domain, `val` the values the field asserts.  Generic in the
index type, so it covers single wires (`ι = Unit`), one-parameter families (`ι = Nat`), and the
two-parameter per-window families (`ι = Nat × Nat`) without restatement. -/
theorem denote_preserves_family {ι : Sort*} (c : Circ) (env : VarEnv) (aenv : ArrEnv) (s : DState)
    (F : ι → Nat) (dom : ι → Prop) (val : ι → Bool)
    (hframe : ∀ i, dom i → (Circ.denote env aenv c s).1 (F i) = s.1 (F i))
    (h : ∀ i, dom i → s.1 (F i) = val i) :
    ∀ i, dom i → (Circ.denote env aenv c s).1 (F i) = val i :=
  fun i hi => (hframe i hi).trans (h i hi)

/-- **★★★ THE TARGET-ONLY FRAME.**  A wire the circuit never DRIVES keeps its value, even if the
circuit reads it — which `denote_frame` cannot say, since a control is in `Circ.wires`. -/
theorem denote_frame_qubit_of_writeWires : ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv)
    (s : DState) (p : Nat), p ∉ c.writeWires env aenv →
      (Circ.denote env aenv c s).1 p = s.1 p := by
  intro c
  induction c with
  | skip | H _ | Rz _ _ | prim _ _ | call _ _ => intro _ _ _ _ _; rfl
  | measure q c => intro _ _ _ _ _; rfl
  | X q =>
      intro env aenv s p hp
      simp only [Circ.writeWires, List.mem_cons, List.not_mem_nil, or_false] at hp
      show (if p = q.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp]
  | CX a b =>
      intro env aenv s p hp
      simp only [Circ.writeWires, List.mem_cons, List.not_mem_nil, or_false] at hp
      show (if p = b.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp]
  | CCX a b c =>
      intro env aenv s p hp
      simp only [Circ.writeWires, List.mem_cons, List.not_mem_nil, or_false] at hp
      show (if p = c.eval env aenv then _ else s.1 p) = s.1 p
      rw [if_neg hp]
  | cif c b ih =>
      intro env aenv s p hp
      show (if s.2 (c.eval env aenv) then Circ.denote env aenv b s else s).1 p = s.1 p
      split
      · exact ih env aenv s p hp
      · rfl
  | ctrl q b ih =>
      intro env aenv s p hp
      show (if s.1 (q.eval env aenv) then Circ.denote env aenv b s else s).1 p = s.1 p
      split
      · exact ih env aenv s p hp
      · rfl
  | ite pr a b iha ihb =>
      intro env aenv s p hp
      show (if pr.eval env aenv then Circ.denote env aenv a s else Circ.denote env aenv b s).1 p
        = s.1 p
      have hw : (Circ.ite pr a b).writeWires env aenv
          = if pr.eval env aenv then a.writeWires env aenv else b.writeWires env aenv := rfl
      rw [hw] at hp
      split at hp
      · next h => rw [if_pos h]; exact iha env aenv s p hp
      · next h => rw [if_neg h]; exact ihb env aenv s p hp
  | seq a b iha ihb =>
      intro env aenv s p hp
      rw [writeWires_seq] at hp
      have hpa : p ∉ a.writeWires env aenv := fun h => hp (List.mem_append_left _ h)
      have hpb : p ∉ b.writeWires env aenv := fun h => hp (List.mem_append_right _ h)
      show (Circ.denote env aenv b (Circ.denote env aenv a s)).1 p = s.1 p
      rw [ihb env aenv (Circ.denote env aenv a s) p hpb, iha env aenv s p hpa]
  | embed o b ih =>
      intro env aenv s p hp
      simp only [Circ.writeWires, List.mem_map, not_exists, not_and] at hp
      show (if o.eval env aenv ≤ p
              then (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).1
                    (p - o.eval env aenv)
              else s.1 p) = s.1 p
      by_cases hle : o.eval env aenv ≤ p
      · have hpb : p - o.eval env aenv ∉ b.writeWires env aenv :=
          fun h => hp (p - o.eval env aenv) h (by omega)
        rw [if_pos hle,
          ih env aenv (fun j => s.1 (j + o.eval env aenv), s.2) (p - o.eval env aenv) hpb]
        show s.1 (p - o.eval env aenv + o.eval env aenv) = s.1 p
        rw [Nat.sub_add_cancel hle]
      · rw [if_neg hle]
  | forRange v lo hi b ih =>
      intro env aenv s p hp
      refine foldl_invariant_mem (fun t : DState => t.1 p = s.1 p) _ _ ?_ s rfl
      intro t k hk ht
      have hkr : k < hi.eval env aenv - lo.eval env aenv := by simpa using List.mem_range.mp hk
      have hpb : p ∉ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv := fun h =>
        hp ((mem_writeWires_forRange env aenv v lo hi b p).mpr ⟨k, hkr, h⟩)
      rw [ih ((v, lo.eval env aenv + k) :: env) aenv t p hpb]; exact ht
  | forRangeH v lo hi b ih =>
      intro env aenv s p hp
      refine foldl_invariant_mem (fun t : DState => t.1 p = s.1 p) _ _ ?_ s rfl
      intro t k hk ht
      have hkr : k < hi.eval env aenv - lo.eval env aenv := by simpa using List.mem_range.mp hk
      have hpb : p ∉ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv := fun h =>
        hp ((mem_writeWires_forRangeH env aenv v lo hi b p).mpr ⟨k, hkr, h⟩)
      rw [ih ((v, lo.eval env aenv + k) :: env) aenv t p hpb]; exact ht
  | forRangeDown v hi b ih =>
      intro env aenv s p hp
      refine foldl_invariant_mem (fun t : DState => t.1 p = s.1 p) _ _ ?_ s rfl
      intro t k hk ht
      have hkr : k < hi.eval env aenv := by
        have := List.mem_reverse.mp hk
        simpa using List.mem_range.mp this
      have hpb : p ∉ b.writeWires ((v, k) :: env) aenv := fun h =>
        hp ((mem_writeWires_forRangeDown env aenv v hi b p).mpr ⟨k, hkr, h⟩)
      rw [ih ((v, k) :: env) aenv t p hpb]; exact ht
  | cifPar v n c q b ih =>
      intro env aenv s p hp
      refine foldl_invariant_mem (fun t : DState => t.1 p = s.1 p) _ _ ?_ s rfl
      intro t k hk ht
      have hkr : k < n.eval env aenv := by simpa using List.mem_range.mp hk
      by_cases hq : q.eval ((v, k) :: env) aenv = true
      · have hpb : p ∉ b.writeWires ((v, k) :: env) aenv := fun h =>
          hp ((mem_writeWires_cifPar env aenv v n c q b p).mpr ⟨k, hkr, hq, h⟩)
        rw [if_pos hq]
        split
        · rw [ih ((v, k) :: env) aenv t p hpb]; exact ht
        · exact ht
      · rw [if_neg hq]; exact ht

/-- **★ The target-only frame is STRICTLY STRONGER than the `wires` one** on the qubit component:
`writeWires ⊆ wires`, so anything `denote_frame_qubit` proves this proves too, and it additionally
covers every wire the circuit only READS.  A bare `CX` is the witness: wire `0` is its control, so
it is in `wires` and not in `writeWires`. -/
theorem writeWires_sees_controls :
    (0 : Nat) ∈ (Circ.CX (.lit 0) (.lit 1)).wires [] []
    ∧ (0 : Nat) ∉ (Circ.CX (.lit 0) (.lit 1)).writeWires [] [] := by
  constructor <;> decide

/-- **⚠ …and the CLASSICAL half is FALSE with this key**, which is why only the qubit component is
stated.  `writeWires`'s `.measure q _ => [q]` arm names the measured QUBIT, so the classical slot
`5` of `measure 0 5` is outside the write set while `denote` writes it. -/
theorem denote_frame_classical_needs_writeWires :
    ∃ (c : Circ) (s : DState) (p : Nat),
      p ∉ c.writeWires [] [] ∧ (Circ.denote [] [] c s).2 p ≠ s.2 p := by
  refine ⟨Circ.measure (.lit 0) (.lit 5), (fun w => decide (w = 0), fun _ => false), 5, ?_, ?_⟩
  · show (5 : Nat) ∉ [(0 : Nat)]
    simp
  · show (if (5 : Nat) = 5 then decide ((0 : Nat) = 0) else false) ≠ false
    simp

/-- **★★ THE OBLIGATION FORM.**  `PreservesInvariant` for a loop, from an establishment fact and a
per-iteration step.  This is the rule that makes every GE2021 fold's ancilla column reachable —
`Contract.Sequential` is binary and cannot express a `numWin`-fold. -/
theorem preservesInvariant_forRange (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → DState)
    (Pre : Cfg → Prop) (inv : Cfg → DState → Prop) (v : String) (lo hi : GExpr)
    (body : Cfg → Circ)
    (hinit : ∀ c, Pre c → inv c (inState c))
    (hstep : ∀ c s k, Pre c → inv c s →
      inv c (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv (body c) s)) :
    PreservesInvariant (denoteInterp env aenv inState) Pre inv
      (fun c => Circ.forRange v lo hi (body c)) := by
  intro c hc
  exact denote_forRange_invariant env aenv v lo hi (body c) (inv c)
    (fun s k hs => hstep c s k hc hs) (inState c) (hinit c hc)

/-- The `forRangeDown` counterpart. -/
theorem preservesInvariant_forRangeDown (env : VarEnv) (aenv : ArrEnv) (inState : Cfg → DState)
    (Pre : Cfg → Prop) (inv : Cfg → DState → Prop) (v : String) (hi : GExpr) (body : Cfg → Circ)
    (hinit : ∀ c, Pre c → inv c (inState c))
    (hstep : ∀ c s k, Pre c → inv c s →
      inv c (Circ.denote ((v, k) :: env) aenv (body c) s)) :
    PreservesInvariant (denoteInterp env aenv inState) Pre inv
      (fun c => Circ.forRangeDown v hi (body c)) := by
  intro c hc
  exact denote_forRangeDown_invariant env aenv v hi (body c) (inv c)
    (fun s k hs => hstep c s k hc hs) (inState c) (hinit c hc)

/-- **The reversible rail's counterpart**, for a gadget certified in `interp` rather than
`denoteInterp`.  `Circ.applyNat`'s `forRange` arm is the same fold shape. -/
theorem applyNat_forRange_invariant (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (inv : (Nat → Bool) → Prop)
    (hstep : ∀ s k, inv s → inv (Circ.applyNat ((v, lo.eval env [] + k) :: env) b s)) :
    ∀ s, inv s → inv (Circ.applyNat env (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv ((List.range _).foldl
    (fun acc k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) s)
  exact foldl_invariant inv _ hstep _ s hs

/-! ### ★★ THE REVERSIBLE RAIL WAS MISSING ITS BOUNDED AND INDEXED SPELLINGS

The `denote` rail has nine loop rules; the `applyNat` rail had exactly one — unbounded AND
unindexed.  So a reversible gadget with an arithmetic invariant (one that says how far the loop has
got) or a step available only below the trip count had NOTHING to call, and had to hand-roll the
fold.  The engines were already there; only these three lines were missing, for the third time in
this file. -/

/-- **★★ Bounded**: the step is required only at the indices the loop visits. -/
theorem applyNat_forRange_invariant_lt (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (inv : (Nat → Bool) → Prop)
    (hstep : ∀ s k, k < hi.eval env [] - lo.eval env [] → inv s →
      inv (Circ.applyNat ((v, lo.eval env [] + k) :: env) b s)) :
    ∀ s, inv s → inv (Circ.applyNat env (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv ((List.range _).foldl
    (fun acc k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) s)
  exact foldl_invariant_mem inv _ _ (fun t k hk ht => hstep t k (List.mem_range.mp hk) ht) s hs

/-- **★★★★ Indexed**: the invariant may depend on how many iterations have run.

★ This is what an arithmetic loop needs — "after `k` steps the entries below `2^(1+k)` are correct"
cannot be phrased as a `(Nat → Bool) → Prop`.  ⚠ The index is the ITERATION COUNT `k`, not the
binder value `lo.eval env [] + k`. -/
theorem applyNat_forRange_invariant_idx (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (inv : Nat → (Nat → Bool) → Prop)
    (hstep : ∀ s k, k < hi.eval env [] - lo.eval env [] → inv k s →
      inv (k + 1) (Circ.applyNat ((v, lo.eval env [] + k) :: env) b s)) :
    ∀ s, inv 0 s →
      inv (hi.eval env [] - lo.eval env [])
        (Circ.applyNat env (Circ.forRange v lo hi b) s) := by
  intro s hs
  show inv _ ((List.range _).foldl
    (fun acc k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) s)
  exact foldl_invariant_idx inv _ _ hstep s hs

/-- The `forRangeH` twin — the same left fold, so the same proof. -/
theorem applyNat_forRangeH_invariant_idx (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (inv : Nat → (Nat → Bool) → Prop)
    (hstep : ∀ s k, k < hi.eval env [] - lo.eval env [] → inv k s →
      inv (k + 1) (Circ.applyNat ((v, lo.eval env [] + k) :: env) b s)) :
    ∀ s, inv 0 s →
      inv (hi.eval env [] - lo.eval env [])
        (Circ.applyNat env (Circ.forRangeH v lo hi b) s) :=
  applyNat_forRange_invariant_idx env v lo hi b inv hstep

/-! ### §3. The two interpretations are ONE vocabulary

Adding a second `Interp` risks exactly what this layer exists to prevent: a parallel set of
predicates that happen to look alike.  The lemma below rules that out by relating the two
semantics directly, so a certificate proved about a reversible leaf in `interp` is USABLE inside a
measured gadget's proof rather than merely analogous to one. -/

/-- **`denote` refines `applyNat`** on the classical-register-free fragment: it does exactly what
the bit-value semantics does to the qubits, and leaves the classical bits untouched.

Stated at `aenv = []` because that is precisely where the two agree — `applyNat` evaluates index
expressions at an empty `ArrEnv`, so for a table-reading gadget the two semantics genuinely differ
and no such lemma is available (nor should be).  That gadget's certificate is stated in
`denoteInterp` directly, with no `applyNat` counterpart. -/
theorem denote_eq_applyNat :
    ∀ (c : Circ), c.classicalFree = true →
      ∀ (env : VarEnv) (s : DState), Circ.denote env [] c s = (Circ.applyNat env c s.1, s.2) := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | X q => intro _ _ _; rfl
  | CX a b => intro _ _ _; rfl
  | CCX a b c => intro _ _ _; rfl
  | H q => intro _ _ _; rfl
  | Rz q k => intro _ _ _; rfl
  | measure q c => intro hc _ _; simp [Circ.classicalFree] at hc
  | cif c b _ => intro hc _ _; simp [Circ.classicalFree] at hc
  | cifPar _ _ _ _ _ _ => intro hc _ _; simp [Circ.classicalFree] at hc
  | prim n args => intro _ _ _; rfl
  | call n args => intro _ _ _; rfl
  | ctrl q b ih =>
      intro hc env s
      simp only [Circ.classicalFree] at hc
      show (if s.1 _ then Circ.denote env [] b s else s) = _
      by_cases h : s.1 (q.eval env []) = true
      · rw [if_pos h, ih hc env s]
        show _ = (if s.1 (q.eval env []) then Circ.applyNat env b s.1 else s.1, s.2)
        rw [if_pos h]
      · rw [if_neg h]
        show _ = (if s.1 (q.eval env []) then Circ.applyNat env b s.1 else s.1, s.2)
        rw [if_neg h]
  | embed o b ih =>
      intro hc env s
      simp only [Circ.classicalFree] at hc
      show (fun i => if o.eval env [] ≤ i then (Circ.denote env [] b _).1 (i - o.eval env [])
              else s.1 i, (Circ.denote env [] b _).2) = _
      rw [ih hc env (fun j => s.1 (j + o.eval env []), s.2)]
      rfl
  | ite p a b iha ihb =>
      intro hc env s
      simp only [Circ.classicalFree, Bool.and_eq_true] at hc
      by_cases h : p.eval env [] = true
      · show (if p.eval env [] then _ else _) = _
        rw [if_pos h, iha hc.1 env s]
        show _ = (if p.eval env [] then _ else _, s.2)
        rw [if_pos h]
      · show (if p.eval env [] then _ else _) = _
        rw [if_neg h, ihb hc.2 env s]
        show _ = (if p.eval env [] then _ else _, s.2)
        rw [if_neg h]
  | seq a b iha ihb =>
      intro hc env s
      simp only [Circ.classicalFree, Bool.and_eq_true] at hc
      show Circ.denote env [] b (Circ.denote env [] a s) = _
      rw [iha hc.1 env s, ihb hc.2 env _]
      rfl
  | forRange v lo hi b ih =>
      intro hc env s
      simp only [Circ.classicalFree] at hc
      show (List.range _).foldl
        (fun acc k => Circ.denote ((v, lo.eval env [] + k) :: env) [] b acc) s = _
      have key : ∀ (ks : List Nat) (t : DState),
          ks.foldl (fun acc k => Circ.denote ((v, lo.eval env [] + k) :: env) [] b acc) t
            = (ks.foldl (fun acc k =>
                Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) t.1, t.2) := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons, ih hc ((v, lo.eval env [] + k) :: env) t, ihk]
      exact key _ s
  | forRangeH v lo hi b ih =>
      intro hc env s
      simp only [Circ.classicalFree] at hc
      show (List.range _).foldl
        (fun acc k => Circ.denote ((v, lo.eval env [] + k) :: env) [] b acc) s = _
      have key : ∀ (ks : List Nat) (t : DState),
          ks.foldl (fun acc k => Circ.denote ((v, lo.eval env [] + k) :: env) [] b acc) t
            = (ks.foldl (fun acc k =>
                Circ.applyNat ((v, lo.eval env [] + k) :: env) b acc) t.1, t.2) := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons, ih hc ((v, lo.eval env [] + k) :: env) t, ihk]
      exact key _ s
  | forRangeDown v hi b ih =>
      intro hc env s
      simp only [Circ.classicalFree] at hc
      show ((List.range _).reverse).foldl
        (fun acc k => Circ.denote ((v, k) :: env) [] b acc) s = _
      have key : ∀ (ks : List Nat) (t : DState),
          ks.foldl (fun acc k => Circ.denote ((v, k) :: env) [] b acc) t
            = (ks.foldl (fun acc k => Circ.applyNat ((v, k) :: env) b acc) t.1, t.2) := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons, ih hc ((v, k) :: env) t, ihk]
      exact key _ s

/-- **An `applyNat` certificate is a `denote` certificate.**  The reversible leaves proved in the
bit-value interpretation are directly reusable inside a measured gadget's proof — which is what
makes the second `Interp` an extension rather than a fork.

Note the decoder composes with `.1`: the answer still lives in the qubit register, and the classical
register is where a measured gadget's outcomes go. -/
theorem functionalCorrect_denote_of_applyNat {V : Type} {env : VarEnv}
    {inState : Cfg → DState} {Pre : Cfg → Prop}
    {decode : Cfg → (Nat → Bool) → V} {eval : Cfg → V} {impl : Cfg → Circ}
    (hcf : ∀ c, Pre c → (impl c).classicalFree = true)
    (h : FunctionalCorrect (interp env (fun c => (inState c).1)) Pre decode eval impl) :
    FunctionalCorrect (denoteInterp env [] inState) Pre (fun c s => decode c s.1) eval impl := by
  intro c hc
  show decode c (Circ.denote env [] (impl c) (inState c)).1 = eval c
  rw [denote_eq_applyNat (impl c) (hcf c hc) env (inState c)]
  exact h c hc

/-! ## §4. Where the two IR instances meet

The generic `SameAction` relates implementations in DIFFERENT IRs.  Specialised
to `Circ` and `Gate`, it says: a lowering that preserves the action carries
every semantic certificate from the program to the circuit and back.  This is
the contract-level statement of what `Shor/Program/Equiv.lean`'s `Represents`
and the weld theorems establish — proved here once, generically, so no future
paper's weld has to restate it. -/

/-- **Transport a `Gate`-level certificate onto the PROGRAM** it compiles from
(or the reverse), given only that the two act the same. -/
theorem functionalCorrect_transport {V : Type} {env : VarEnv}
    {inState : Cfg → (Nat → Bool)} {Pre : Cfg → Prop}
    {decode : Cfg → (Nat → Bool) → V} {eval : Cfg → V}
    {prog : Cfg → Circ} {gate : Cfg → FormalRV.Framework.Gate}
    (hact : ∀ c, Pre c →
      FormalRV.BQAlgo.Gate.applyNat (gate c) = Circ.applyNat env (prog c))
    (hp : FunctionalCorrect (interp env inState) Pre decode eval prog) :
    FunctionalCorrect (GateIR.interp inState) Pre decode eval gate :=
  SameAction.functionalCorrect (φ₁ := interp env inState)
    (φ₂ := GateIR.interp inState) (i₁ := prog) (i₂ := gate) hact (fun _ => rfl) hp

/-- The same transport for clean-workspace restoration. -/
theorem returnsZero_transport {env : VarEnv} {inState : Cfg → (Nat → Bool)}
    {Pre : Cfg → Prop} {roles : WorkspaceRoles Cfg (Nat → Bool)}
    {prog : Cfg → Circ} {gate : Cfg → FormalRV.Framework.Gate}
    (hact : ∀ c, Pre c →
      FormalRV.BQAlgo.Gate.applyNat (gate c) = Circ.applyNat env (prog c))
    (hz : ReturnsZero (interp env inState) Pre roles prog) :
    ReturnsZero (GateIR.interp inState) Pre roles gate :=
  SameAction.returnsZero (φ₁ := interp env inState)
    (φ₂ := GateIR.interp inState) (i₁ := prog) (i₂ := gate) hact (fun _ => rfl) hz

end FormalRV.Contract.CircIR

#verify_clean FormalRV.Contract.CircIR.foldl_invariant_idx
#verify_clean FormalRV.Contract.CircIR.denote_forRange_invariant_idx
#verify_clean FormalRV.Contract.CircIR.denote_forRangeH_invariant_idx
#verify_clean FormalRV.Contract.CircIR.denote_forRange_invariant_lt_of_idx
#verify_clean FormalRV.Contract.CircIR.applyNat_forRange_invariant_lt
#verify_clean FormalRV.Contract.CircIR.applyNat_forRange_invariant_idx
#verify_clean FormalRV.Contract.CircIR.applyNat_forRangeH_invariant_idx
