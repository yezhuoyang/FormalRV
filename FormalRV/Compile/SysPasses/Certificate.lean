import Mathlib.Tactic
import Mathlib.Data.List.Sort

/-!
# Certificates for the staged checkers' symbolic proofs (kernel re-check)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §7 (item 5 of the plan).  OCaml: `Sysc_prove`.

The listing checkers prove inequalities `goal ≥ 0` between polynomials over natural-valued
atoms (parameters, and the opaque atoms the prover introduces for truncated subtractions,
quotients, powers and table reads), under facts `f ≥ 0`.  The OCaml prover splits cases on a
polynomial (`f ≥ 1`, or `f ≤ 0`, which together cover every integer valuation), and at each
leaf finds a Farkas combination: positive integers `c` and `λᵢ` with

  `c · goal - Σ λᵢ · factᵢ`  having only nonnegative coefficients,

so that at a valuation where every fact holds, `goal ≥ 0` (atoms being naturals, a polynomial
with nonnegative coefficients is nonnegative).

This module states that check as a decidable function over a certificate (`checkTree`) and
proves it sound (`checkTree_sound`).  A certificate exported by the OCaml prover is then
re-checked by the kernel (`decide`), so a verdict does not rest on the prover's code.  What the
atoms denote, and why the facts about them hold (a subtraction's value in each case, floor
facts, powers of two), is the next layer: here facts are hypotheses.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Certificate

/-- A monomial: a list of atom indices (with repetition), and a polynomial: monomials with
integer coefficients (a list; equal monomials may repeat). -/
abbrev Mono := List ℕ
abbrev Poly := List (Mono × ℤ)

/-- A valuation of the atoms, as naturals. -/
abbrev Val := ℕ → ℕ

def evalMono (ρ : Val) (m : Mono) : ℤ := (m.map (fun a => (ρ a : ℤ))).prod

def eval (ρ : Val) (p : Poly) : ℤ := (p.map (fun t => t.2 * evalMono ρ t.1)).sum

theorem evalMono_nonneg (ρ : Val) (m : Mono) : 0 ≤ evalMono ρ m := by
  unfold evalMono
  induction m with
  | nil => simp
  | cons a m ih => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (by positivity) ih

/-- Every coefficient nonnegative. -/
def NonnegCoeffs (p : Poly) : Bool := p.all (fun t => decide (0 ≤ t.2))

theorem eval_nonneg_of (ρ : Val) (p : Poly) (h : NonnegCoeffs p = true) : 0 ≤ eval ρ p := by
  unfold eval
  induction p with
  | nil => simp
  | cons t p ih =>
      simp only [NonnegCoeffs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg h.1 (evalMono_nonneg ρ t.1)) (ih h.2)

def scale (k : ℤ) (p : Poly) : Poly := p.map (fun t => (t.1, k * t.2))
def neg (p : Poly) : Poly := scale (-1) p
def add (p q : Poly) : Poly := p ++ q

theorem eval_scale (ρ : Val) (k : ℤ) (p : Poly) : eval ρ (scale k p) = k * eval ρ p := by
  unfold eval scale
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons, List.sum_cons, List.map_map] at *; rw [ih]; ring

theorem eval_add (ρ : Val) (p q : Poly) : eval ρ (add p q) = eval ρ p + eval ρ q := by
  simp [eval, add]

/-- Normal form: monomials sorted, equal monomials merged, zero coefficients dropped.  Only a
canonical representative is needed for the check below, which compares by evaluation-free
syntactic equality after normalisation, so normalisation must preserve evaluation. -/
def insertTerm (t : Mono × ℤ) : Poly → Poly
  | [] => [t]
  | u :: rest => if u.1 = t.1 then (u.1, u.2 + t.2) :: rest else u :: insertTerm t rest

def collect (p : Poly) : Poly := p.foldr insertTerm []

theorem eval_insertTerm (ρ : Val) (t : Mono × ℤ) (p : Poly) :
    eval ρ (insertTerm t p) = t.2 * evalMono ρ t.1 + eval ρ p := by
  induction p with
  | nil => simp [insertTerm, eval]
  | cons u rest ih =>
      unfold insertTerm
      split_ifs with h
      · simp only [eval, List.map_cons, List.sum_cons]; rw [h]; ring
      · simp only [eval, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem eval_collect (ρ : Val) (p : Poly) : eval ρ (collect p) = eval ρ p := by
  unfold collect
  induction p with
  | nil => rfl
  | cons t p ih => simp only [List.foldr_cons]; rw [eval_insertTerm, ih]; simp [eval]

/-- Monomials as sorted lists, so that equal products are equal lists. -/
def sortMono (m : Mono) : Mono := m.insertionSort (· ≤ ·)

theorem evalMono_sort (ρ : Val) (m : Mono) : evalMono ρ (sortMono m) = evalMono ρ m := by
  unfold evalMono sortMono
  exact List.Perm.prod_eq (List.Perm.map _ (List.perm_insertionSort _ m))

def sortMonos (p : Poly) : Poly := p.map (fun t => (sortMono t.1, t.2))

theorem eval_sortMonos (ρ : Val) (p : Poly) : eval ρ (sortMonos p) = eval ρ p := by
  unfold eval sortMonos
  induction p with
  | nil => rfl
  | cons t p ih => simp only [List.map_cons, List.sum_cons, List.map_map] at *; rw [← ih, evalMono_sort]

/-- The normal form used by the check. -/
def norm (p : Poly) : Poly := collect (sortMonos p)

theorem eval_norm (ρ : Val) (p : Poly) : eval ρ (norm p) = eval ρ p := by
  unfold norm; rw [eval_collect, eval_sortMonos]

/-- A Farkas leaf: `c > 0` and multipliers `λᵢ ≥ 0` for the facts, such that
`c · goal - Σ λᵢ · factᵢ` has only nonnegative coefficients (after normalisation). -/
structure Leaf where
  c : ℕ
  lams : List ℕ

def combo (facts : List Poly) (lams : List ℕ) : Poly :=
  (List.zipWith (fun f (l : ℕ) => scale (l : ℤ) f) facts lams).flatten

theorem eval_combo_nonneg (ρ : Val) : (facts : List Poly) → (lams : List ℕ) →
    (∀ f ∈ facts, 0 ≤ eval ρ f) → 0 ≤ eval ρ (combo facts lams)
  | [], _, _ => by simp [combo, eval]
  | _ :: _, [], _ => by simp [combo, eval]
  | f :: fs, l :: ls, h => by
      have h1 : 0 ≤ eval ρ (scale (l : ℤ) f) := by
        rw [eval_scale]; exact mul_nonneg (by positivity) (h f (List.mem_cons_self))
      have h2 := eval_combo_nonneg ρ fs ls (fun g hg => h g (List.mem_cons_of_mem _ hg))
      simp only [combo, List.zipWith_cons_cons, List.flatten_cons] at h2 ⊢
      have : eval ρ (scale (↑l) f ++ (List.zipWith (fun f (l : ℕ) => scale (↑l) f) fs ls).flatten)
          = eval ρ (scale (↑l) f) +
          eval ρ ((List.zipWith (fun f (l : ℕ) => scale (↑l) f) fs ls).flatten) := by
        simp [eval]
      rw [this]; exact add_nonneg h1 h2

def checkLeaf (facts : List Poly) (goal : Poly) (lf : Leaf) : Bool :=
  decide (0 < lf.c) && NonnegCoeffs (norm (add (scale (lf.c : ℤ) goal) (neg (combo facts lf.lams))))

theorem checkLeaf_sound (ρ : Val) (facts : List Poly) (goal : Poly) (lf : Leaf)
    (h : checkLeaf facts goal lf = true) (hf : ∀ f ∈ facts, 0 ≤ eval ρ f) : 0 ≤ eval ρ goal := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, hn⟩ := h
  have h1 := eval_nonneg_of ρ _ hn
  rw [eval_norm, eval_add, eval_scale, neg, eval_scale] at h1
  have h2 := eval_combo_nonneg ρ facts lf.lams hf
  have hc' : (0 : ℤ) < lf.c := by exact_mod_cast hc
  nlinarith

/-- A proof tree: a leaf, or a case split on a polynomial `s`: one subtree with the fact
`s - 1 ≥ 0`, one with `-s ≥ 0` (integers: `s ≥ 1` or `s ≤ 0`). -/
inductive Tree where
  | leaf (lf : Leaf)
  | split (s : Poly) (pos neg : Tree)

def checkTree (facts : List Poly) (goal : Poly) : Tree → Bool
  | .leaf lf => checkLeaf facts goal lf
  | .split s t1 t2 =>
      checkTree (add s [([], -1)] :: facts) goal t1 && checkTree (neg s :: facts) goal t2

theorem checkTree_sound (ρ : Val) (goal : Poly) : (t : Tree) → (facts : List Poly) →
    checkTree facts goal t = true → (∀ f ∈ facts, 0 ≤ eval ρ f) → 0 ≤ eval ρ goal
  | .leaf lf, facts, h, hf => checkLeaf_sound ρ facts goal lf h hf
  | .split s t1 t2, facts, h, hf => by
      simp only [checkTree, Bool.and_eq_true] at h
      by_cases hs : 1 ≤ eval ρ s
      · apply checkTree_sound ρ goal t1 _ h.1
        intro f hfm
        rcases List.mem_cons.mp hfm with rfl | hfm
        · have h1 : eval ρ [(([] : Mono), (-1 : ℤ))] = -1 := by simp [eval, evalMono]
          rw [eval_add, h1]; omega
        · exact hf f hfm
      · apply checkTree_sound ρ goal t2 _ h.2
        intro f hfm
        rcases List.mem_cons.mp hfm with rfl | hfm
        · rw [neg, eval_scale]; omega
        · exact hf f hfm

end FormalRV.Compile.SysPasses.Certificate
