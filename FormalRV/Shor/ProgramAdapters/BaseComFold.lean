/-
  FormalRV.Shor.ProgramAdapters.BaseComFold
  ═════════════════════════════════════════
  ★★★★ **THE CHANNEL OF A `useq`-FOLD IS THE COMPOSITION OF THE PER-CELL CHANNELS.**

  ## Why this is its own module

  Every loop lowering in this repo — `toBaseCom_forRange_foldl`, `toBaseCom_forRangeDown_foldl`,
  `toBaseCom_forRangeH_foldr` and their `toBaseComFF` twins — produces a `BaseCom` of the shape

      (List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip

  and every consumer that then wants the CHANNEL has to push `c_eval` through that fold.  Doing it
  per-consumer is the duplication this module removes.

  ⚠ ABSTRACTION BOUNDARY, deliberately drawn here.  The statement below mentions **only** `BaseCom`,
  `Com.useq` and `c_eval`.  It says nothing about `Circ`, about lowering, about wires, or about any
  paper.  That is why it lives beside neither `CircForRangeChannel` (which is `Circ`-level and carries
  loop INVARIANT rules) nor a paper adapter: it is a fact about the density semantics of a fold, and
  both papers' loop columns can consume it unchanged.

  ⚠ WHAT THIS IS NOT.  It is a RE-ASSOCIATION result, not a semantic one — it does not say what any
  cell computes, and it introduces no Kraus form, no positivity and no trace claim.  A caller supplies
  the per-cell channel; this module only guarantees the composite is their left-to-right composition,
  in the loop's own order.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Core.DensitySem
import Mathlib.LinearAlgebra.Matrix.PosDef
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.BaseComFold

open FormalRV.Framework
open FormalRV.Framework.BaseCom

set_option autoImplicit false

noncomputable section

/-! ## §1. THE FOLD RULE

Stated over an ARBITRARY index list and an ARBITRARY seed, because that is what the induction needs
and because `forRangeDown` folds over `(List.range n).reverse` rather than `List.range n`. -/

/-- **★★★★ THE `useq`-FOLD CHANNEL RULE.**  Evaluating a left-fold of `Com.useq` is the left-fold of
    the per-cell channels, started at the seed's channel. -/
theorem c_eval_foldl_useq {dim : Nat} (cells : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim) (ρ : DensityMat dim),
      c_eval (ks.foldl (fun acc k => Com.useq acc (cells k)) c0) ρ
        = ks.foldl (fun σ k => c_eval (cells k) σ) (c_eval c0 ρ) := by
  intro ks
  induction ks with
  | nil => intro c0 ρ; rfl
  | cons k ks ih =>
      intro c0 ρ
      show c_eval (ks.foldl (fun acc k => Com.useq acc (cells k)) (Com.useq c0 (cells k))) ρ
          = ks.foldl (fun σ k => c_eval (cells k) σ) (c_eval (cells k) (c_eval c0 ρ))
      rw [ih (Com.useq c0 (cells k)) ρ]
      rfl

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq

/-- ★★★★ …specialised to the `Com.cskip` seed every lowering actually emits, which drops the
    `c_eval c0` wrapper.  This is the form consumers want. -/
theorem c_eval_foldl_useq_cskip {dim : Nat} (cells : Nat → BaseCom dim) (ks : List Nat)
    (ρ : DensityMat dim) :
    c_eval (ks.foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
      = ks.foldl (fun σ k => c_eval (cells k) σ) ρ :=
  c_eval_foldl_useq cells ks Com.cskip ρ

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_cskip

/-! ## §2. ⚠ CONTROLS — the rule is about ORDER, and the order is the loop's

A fold rule that held for any order would be worthless here: `mxDescending` releases DESCENDING and
the paper's uncompute depends on it.  §2 pins that the statement really tracks the index order, and
that no cell is dropped or duplicated.

⚠ SCOPE.  §2 shows the RULE is order-faithful — it delivers `cells b ∘ cells a` for `[a,b]` and
`cells a ∘ cells b` for `[b,a]`.  It does NOT claim those two are different channels: whether they
are depends on the cells, and non-commutativity is a property of `c_eval`, not of this module.  The
control is aimed at the failure mode a fold rule can actually have (folding on the wrong side, or
losing the seed), not at re-deriving that quantum channels fail to commute. -/

/-- ⚠★★★★ **THE COMPOSITION ORDER IS LEFT-TO-RIGHT, AND IT MATTERS.**  For a two-element index list
    the composite applies `cells` at the FIRST index innermost.  Stated as an equation a reversed
    rule would contradict. -/
theorem c_eval_foldl_useq_two {dim : Nat} (cells : Nat → BaseCom dim) (a b : Nat)
    (ρ : DensityMat dim) :
    c_eval ([a, b].foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
      = c_eval (cells b) (c_eval (cells a) ρ) :=
  c_eval_foldl_useq_cskip cells [a, b] ρ

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_two

/-- ⚠★★★★ **THE RULE IS NOT SYMMETRIC IN THE INDEX LIST.**  Reversing the list reverses the
    composite, so a consumer may NOT silently swap `forRange` for `forRangeDown`: the two conclusions
    are `cells b ∘ cells a` and `cells a ∘ cells b`, in that order.

    This is the control `c_eval_foldl_useq_two` needs.  A rule that had accidentally symmetrised —
    e.g. by folding with `Com.useq (cells k) acc` instead of `Com.useq acc (cells k)` — could not
    produce both of these. -/
theorem c_eval_foldl_useq_two_reversed {dim : Nat} (cells : Nat → BaseCom dim) (a b : Nat)
    (ρ : DensityMat dim) :
    c_eval ([a, b].foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
        = c_eval (cells b) (c_eval (cells a) ρ)
      ∧ c_eval ([b, a].foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
        = c_eval (cells a) (c_eval (cells b) ρ) :=
  ⟨c_eval_foldl_useq_cskip cells [a, b] ρ, c_eval_foldl_useq_cskip cells [b, a] ρ⟩

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_two_reversed

/-- ⚠★★★★ **NO CELL IS DROPPED AND NONE IS DUPLICATED** — the off-by-one / lost-seed failure modes
    a fold rule actually has.  Empty list ⇒ the identity channel; one index ⇒ exactly that cell;
    three indices ⇒ exactly those three, once each, in order.

    ⚠ Note the empty case pins that the `Com.cskip` seed contributes NOTHING: a rule that silently
    dropped the seed would still pass the two- and three-element cases. -/
theorem c_eval_foldl_useq_cardinality {dim : Nat} (cells : Nat → BaseCom dim)
    (a b c : Nat) (ρ : DensityMat dim) :
    c_eval (([] : List Nat).foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ = ρ
      ∧ c_eval ([a].foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
        = c_eval (cells a) ρ
      ∧ c_eval ([a, b, c].foldl (fun acc k => Com.useq acc (cells k)) Com.cskip) ρ
        = c_eval (cells c) (c_eval (cells b) (c_eval (cells a) ρ)) :=
  ⟨c_eval_foldl_useq_cskip cells [] ρ, c_eval_foldl_useq_cskip cells [a] ρ,
    c_eval_foldl_useq_cskip cells [a, b, c] ρ⟩

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_cardinality

/-! ## §3. ★★★★★ TRACE PRESERVATION — per cell, then over the fold

A fold of trace-preserving channels is trace-preserving.  This is what turns a Kraus equation into a
statement a Born argument can consume: total probability is a trace, so nothing downstream can even
be *stated* until the composite is known to preserve it.

⚠⚠ **THE HYPOTHESIS IS BOUNDED TO THE INDEX LIST — `∀ k ∈ ks`, NOT `∀ k`.**  That is deliberate and
load-bearing.  Cells are indexed by wires, and in every real loop the wire grows with `k`; a `∀ k`
premise would demand trace preservation at indices that run off the device, be unsatisfiable, and
make the conclusion VACUOUS while still passing the proof gate.  This repo has been bitten by exactly
that shape before.  §3's premise mentions only the indices the fold actually visits. -/

/-- **★★★★ PURE MATRIX ALGEBRA — a complete two-operator Kraus map preserves trace.**

    `tr (K₁ρK₁ᴴ + K₂ρK₂ᴴ) = tr ((K₁ᴴK₁ + K₂ᴴK₂) ρ) = tr ρ`.  No `BaseCom` here at all; stated for
    any square complex matrices, so any two-branch channel in the repo can use it. -/
theorem trace_kraus_two {n : Nat} (K₁ K₂ ρ : Matrix (Fin n) (Fin n) ℂ)
    (hc : K₁.conjTranspose * K₁ + K₂.conjTranspose * K₂ = 1) :
    Matrix.trace (K₁ * ρ * K₁.conjTranspose + K₂ * ρ * K₂.conjTranspose) = Matrix.trace ρ := by
  have e : ∀ K : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace (K * ρ * K.conjTranspose) = Matrix.trace (K.conjTranspose * K * ρ) := by
    intro K
    rw [Matrix.trace_mul_comm (K * ρ) K.conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_add, e K₁, e K₂, ← Matrix.trace_add, ← Matrix.add_mul, hc, Matrix.one_mul]

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.trace_kraus_two

/-- **★★★★★ A FOLD OF TRACE-PRESERVING CHANNELS PRESERVES TRACE**, with the premise bounded to the
    indices the fold actually visits. -/
theorem trace_preserved_foldl {dim : Nat} (cells : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (ρ : DensityMat dim),
      (∀ k ∈ ks, ∀ σ : DensityMat dim,
        Matrix.trace (c_eval (cells k) σ) = Matrix.trace σ) →
      Matrix.trace (ks.foldl (fun σ k => c_eval (cells k) σ) ρ) = Matrix.trace ρ := by
  intro ks
  induction ks with
  | nil => intro ρ _; rfl
  | cons k ks ih =>
      intro ρ h
      show Matrix.trace (ks.foldl (fun σ k => c_eval (cells k) σ) (c_eval (cells k) ρ))
        = Matrix.trace ρ
      rw [ih (c_eval (cells k) ρ) (fun j hj => h j (List.mem_cons_of_mem k hj))]
      exact h k (List.mem_cons_self ..) ρ

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.trace_preserved_foldl

/-- ⚠★★★★ **CONTROL — the premise really is consumed at every visited index.**  A fold whose cells
    preserve trace on `[a]` but where the premise is supplied only at `b ≠ a` cannot conclude: the
    statement below is the contrapositive shape, and it type-checks only because the premise is
    indexed by membership.  Concretely: the rule gives nothing about an index outside `ks`, which is
    what keeps the `∀ k ∈ ks` form from silently widening back to `∀ k`. -/
theorem trace_preserved_foldl_premise_is_pointwise {dim : Nat} (cells : Nat → BaseCom dim)
    (a : Nat) (ρ : DensityMat dim)
    (h : ∀ σ : DensityMat dim, Matrix.trace (c_eval (cells a) σ) = Matrix.trace σ) :
    Matrix.trace ([a].foldl (fun σ k => c_eval (cells k) σ) ρ) = Matrix.trace ρ :=
  trace_preserved_foldl cells [a] ρ (fun k hk => by
    rw [List.mem_singleton.mp hk]; exact h)

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.trace_preserved_foldl_premise_is_pointwise

/-! ## §4. ★★★★★ POSITIVITY — per cell, then over the fold

The twin of §3.  Trace preservation gives total mass; positivity gives that the mass is distributed
non-negatively.  Both are needed before a band marginal is a probability distribution.

⚠ Over `ℂ`, `Matrix.PosSemidef` needs the SCOPED order instance: without `open scoped ComplexOrder`
the `PartialOrder ℂ` instance does not synthesise and these statements do not elaborate.

⚠ Same BOUNDED premise discipline as §3 — `∀ k ∈ ks`, never `∀ k`. -/

open scoped ComplexOrder

/-- **★★★★ PURE MATRIX ALGEBRA — a two-operator Kraus map preserves positive-semidefiniteness.**
    Each branch is `K ρ Kᴴ = (Kᴴ)ᴴ ρ (Kᴴ)`, which is `Matrix.PosSemidef.conjTranspose_mul_mul_same`;
    the sum is `Matrix.PosSemidef.add`.  No completeness needed — positivity is per-branch. -/
theorem psd_kraus_two {n : Nat} (K₁ K₂ ρ : Matrix (Fin n) (Fin n) ℂ) (h : ρ.PosSemidef) :
    (K₁ * ρ * K₁.conjTranspose + K₂ * ρ * K₂.conjTranspose).PosSemidef := by
  have e : ∀ K : Matrix (Fin n) (Fin n) ℂ, (K * ρ * K.conjTranspose).PosSemidef := by
    intro K
    simpa [Matrix.conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same K.conjTranspose
  exact Matrix.PosSemidef.add (e K₁) (e K₂)

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.psd_kraus_two

/-- **★★★★★ A FOLD OF POSITIVITY-PRESERVING CHANNELS PRESERVES POSITIVITY**, premise bounded to the
    indices the fold visits. -/
theorem psd_preserved_foldl {dim : Nat} (cells : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (ρ : DensityMat dim), ρ.PosSemidef →
      (∀ k ∈ ks, ∀ σ : DensityMat dim, σ.PosSemidef → (c_eval (cells k) σ).PosSemidef) →
      (ks.foldl (fun σ k => c_eval (cells k) σ) ρ).PosSemidef := by
  intro ks
  induction ks with
  | nil => intro ρ hρ _; exact hρ
  | cons k ks ih =>
      intro ρ hρ h
      show (ks.foldl (fun σ k => c_eval (cells k) σ) (c_eval (cells k) ρ)).PosSemidef
      exact ih (c_eval (cells k) ρ) (h k (List.mem_cons_self ..) ρ hρ)
        (fun j hj => h j (List.mem_cons_of_mem k hj))

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComFold.psd_preserved_foldl

end

end FormalRV.Shor.ProgramAdapters.BaseComFold
