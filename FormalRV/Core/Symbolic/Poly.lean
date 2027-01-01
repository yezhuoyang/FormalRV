import FormalRV.Core.Symbolic.NExpr

/-!
# Polynomial normal form of `NExpr` and its soundness

This module defines the normal form of `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.2: a `Poly` is a
sorted list of monomials with positive coefficients and a `Mono` a sorted list of canonical `NExpr`
atoms with positive exponents, evaluated by `Poly.eval` and `Mono.eval`. Every operation
(`Poly.add`, `Poly.mul`, `Poly.sub`, `Poly.div`, `Poly.mod`, `Poly.pow`, `Poly.ifLt`, the
re-spelling `Poly.toExpr`, the cancellation `cancel` and the conservative order `Poly.le?`) is
followed by its theorem that it changes no value in any environment; since ℕ is not a ring, monus,
division, remainder, the conditional, table reads and bounded sums stay atoms touched only by rules
that hold in ℕ without side conditions. Every function is structural and every equality test a
structural Boolean one (`NExpr.eqB`, `Mono.eqB`, `Poly.eqB`) so that the tactics can evaluate `norm`
in the kernel, and no theorem assumes the sortedness invariants. It ends with the normaliser `norm`
and its soundness theorems `norm_eval`, `eq_of_norm_eq`, `canon_eval` and `le_of_norm_le`.

## Representation

A `Mono` is a `List (NExpr × Nat)` of atoms with exponents at least 1, sorted by `NExpr.compare`
with no repeats; a `Poly` is a `List (Mono × Nat)` of monomials with coefficients at least 1, sorted
by `compareMono`. The empty list `[]` is 0 and `([], c)` is the constant `c`. No nested inductive is
needed, because an atom is a canonical `NExpr` subtree.

## Rules for the atoms

Only `+`, `*` and a literal `^` get a true polynomial form. Monus cancels the common part of its two
sides (`cancel`), which turns the Grover guard indicator `1 - (1 - (rec + n + 1))` into `1`; a fully
covered subtrahend is exact and a fully covered minuend gives 0. Division and remainder simplify for
a literal divisor 0 or 1, a divisor of every coefficient, or two literals. A literal exponent up to
8 is expanded, and the constant part of a symbolic exponent is split off (`2^(w+1) = 2·2^w`, plan
decision D1). A conditional reduces when its branches are equal, when the comparison is closed, or
when `Poly.le?` decides it.

Every function is a `List.foldl` or a match, never `termination_by`, and a sum merges its operands
in one pass (§4). Sortedness, positivity and absence of repeats are maintained by construction:
`cancel` removes what it finds, so `cancel_eval` holds for any two lists. The order buys canonicity
of the printed form; soundness never depends on it. `norm_eval` is the Lean form of the compiler's
rule (`compiler/lib/expr/gexpr/gexpr.ml`) that a printer-side simplification must never claim two
different expressions are one.
-/

namespace FormalRV.Core.Symbolic

/-- A monomial: atoms with positive exponents, sorted by `NExpr.compare`. -/
abbrev Mono := List (NExpr × Nat)

/-- A polynomial: monomials with positive coefficients, sorted by `compareMono`. -/
abbrev Poly := List (Mono × Nat)

/-! ## §1 Evaluation -/

def Mono.eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) : Mono → Nat
  | [] => 1
  | (a, k) :: rest => a.eval env aenv ^ k * Mono.eval env aenv rest

def Poly.eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) : Poly → Nat
  | [] => 0
  | (m, c) :: rest => c * Mono.eval env aenv m + Poly.eval env aenv rest

/-! ## §2 The orders -/

/-- Lexicographic on the atom list: atom first, then exponent. -/
def compareMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (a, k) :: xs, (b, j) :: ys =>
      thenCmp (NExpr.compare a b) (fun _ => thenCmp (Ord.compare k j) (fun _ => compareMono xs ys))

/-! ## §2b Equality tests

The operations compare atoms, monomials and polynomials with these structural Boolean tests.  A
derived `DecidableEq` answers for a constructor by transporting the answer for its later fields
along the proof for the first; the kernel, evaluating `norm` in a `decide`, reduces that
transport by unfolding the (often not yet evaluated) field terms, where these tests only
evaluate them.  Each comes with `_iff`, so the proofs read them as equalities. -/

/-- Structural equality of expressions. -/
def NExpr.eqB : NExpr → NExpr → Bool
  | .var s, .var t => s == t
  | .lit m, .lit n => m == n
  | .add a b, .add c d => NExpr.eqB a c && NExpr.eqB b d
  | .sub a b, .sub c d => NExpr.eqB a c && NExpr.eqB b d
  | .mul a b, .mul c d => NExpr.eqB a c && NExpr.eqB b d
  | .div a b, .div c d => NExpr.eqB a c && NExpr.eqB b d
  | .pow a b, .pow c d => NExpr.eqB a c && NExpr.eqB b d
  | .mod a b, .mod c d => NExpr.eqB a c && NExpr.eqB b d
  | .idx s i, .idx t j => s == t && NExpr.eqB i j
  | .ifLt x y a b, .ifLt x' y' a' b' =>
      NExpr.eqB x x' && NExpr.eqB y y' && NExpr.eqB a a' && NExpr.eqB b b'
  | .tableMax s e, .tableMax t f => s == t && NExpr.eqB e f
  | .recBand l h s, .recBand l' h' s' => NExpr.eqB l l' && NExpr.eqB h h' && NExpr.eqB s s'
  | _, _ => false

theorem NExpr.eqB_iff : ∀ a b : NExpr, NExpr.eqB a b = true ↔ a = b := by
  intro a
  induction a with
  | var s => intro b; cases b <;> simp [NExpr.eqB]
  | lit m => intro b; cases b <;> simp [NExpr.eqB]
  | add a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | sub a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | mul a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | div a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | pow a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | mod a₁ a₂ ih₁ ih₂ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂]
  | idx s i ih => intro b; cases b <;> simp [NExpr.eqB, ih]
  | ifLt x y a₁ a₂ ih₁ ih₂ ih₃ ih₄ =>
      intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂, ih₃, ih₄, and_assoc]
  | tableMax s e ih => intro b; cases b <;> simp [NExpr.eqB, ih]
  | recBand l h s ih₁ ih₂ ih₃ => intro b; cases b <;> simp [NExpr.eqB, ih₁, ih₂, ih₃, and_assoc]

/-- Structural equality of monomials. -/
def Mono.eqB : Mono → Mono → Bool
  | [], [] => true
  | (a, k) :: xs, (b, j) :: ys => NExpr.eqB a b && k == j && Mono.eqB xs ys
  | _, _ => false

theorem Mono.eqB_iff : ∀ m m' : Mono, Mono.eqB m m' = true ↔ m = m'
  | [], [] => by simp [Mono.eqB]
  | [], _ :: _ => by simp [Mono.eqB]
  | _ :: _, [] => by simp [Mono.eqB]
  | (a, k) :: xs, (b, j) :: ys => by
      simp [Mono.eqB, NExpr.eqB_iff, Mono.eqB_iff xs ys, and_assoc]

/-- Structural equality of polynomials. -/
def Poly.eqB : Poly → Poly → Bool
  | [], [] => true
  | (m, c) :: xs, (n, d) :: ys => Mono.eqB m n && c == d && Poly.eqB xs ys
  | _, _ => false

theorem Poly.eqB_iff : ∀ p q : Poly, Poly.eqB p q = true ↔ p = q
  | [], [] => by simp [Poly.eqB]
  | [], _ :: _ => by simp [Poly.eqB]
  | _ :: _, [] => by simp [Poly.eqB]
  | (m, c) :: xs, (n, d) :: ys => by
      simp [Poly.eqB, Mono.eqB_iff, Poly.eqB_iff xs ys, and_assoc]

/-! ## §3 Monomials

A power never carries an exponent above 1.  `(2^w)^2` is `2^(2·w)`, merged the moment two
copies of a `pow` atom meet (`insertAtom`) and when a bare `pow` atom is raised (`powConst`,
`powSym`).  This is not cosmetic: the frozen `.qppm` printer (`GExpr.prettyP`) spells
`pow (pow 2 w) 2` as `2^(w)^(2)`, which its own parser reads back as `2^(w^2)` — a different
number.  Merging keeps every printed power a `base^(exponent)` with no nesting, and it is what
makes `2^(2·w3)` and `2^w3 · 2^w3` one atom. -/

/-- `c · e`, written on the expression: a sum is scaled termwise, a literal coefficient is
    multiplied, anything else gets the coefficient in front.  On a canonical sum this is exactly
    what `Poly.toExpr` prints for the scaled polynomial. -/
def scaleExpr (c : Nat) : NExpr → NExpr
  | .add x y => .add (scaleExpr c x) (scaleExpr c y)
  | .lit n => .lit (c * n)
  | .mul (.lit k) m => .mul (.lit (c * k)) m
  | e => .mul (.lit c) e

theorem scaleExpr_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (c : Nat) :
    ∀ e : NExpr, (scaleExpr c e).eval env aenv = c * e.eval env aenv
  | .add x y => by
      simp only [scaleExpr, NExpr.eval, scaleExpr_eval env aenv c x, scaleExpr_eval env aenv c y]
      rw [Nat.mul_add]
  | .lit n => by simp [scaleExpr, NExpr.eval]
  | .mul (.lit k) m => by simp only [scaleExpr, NExpr.eval]; ac_rfl
  | .var s => by simp [scaleExpr, NExpr.eval]
  | .sub a b => by simp [scaleExpr, NExpr.eval]
  | .mul (.var s) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.add x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.sub x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.mul x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.div x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.pow x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.mod x y) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.idx n i) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.ifLt x y a b) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.tableMax n b) m => by simp [scaleExpr, NExpr.eval]
  | .mul (.recBand lo hi st) m => by simp [scaleExpr, NExpr.eval]
  | .div a b => by simp [scaleExpr, NExpr.eval]
  | .pow a b => by simp [scaleExpr, NExpr.eval]
  | .mod a b => by simp [scaleExpr, NExpr.eval]
  | .idx n i => by simp [scaleExpr, NExpr.eval]
  | .ifLt x y a b => by simp [scaleExpr, NExpr.eval]
  | .tableMax n b => by simp [scaleExpr, NExpr.eval]
  | .recBand lo hi st => by simp [scaleExpr, NExpr.eval]

/-- `a^m` as one atom with exponent `1` when `a` is a power, else `(a, m)`. -/
def mergedPow (a : NExpr) (m : Nat) : NExpr × Nat :=
  match a with
  | .pow base ex => if m = 1 then (a, 1) else (.pow base (scaleExpr m ex), 1)
  | _ => (a, m)

theorem mergedPow_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (a : NExpr) (m : Nat) :
    (mergedPow a m).1.eval env aenv ^ (mergedPow a m).2 = a.eval env aenv ^ m := by
  unfold mergedPow
  split
  · next base ex =>
      split
      · next h => subst h; rfl
      · simp only [NExpr.eval, scaleExpr_eval, Nat.pow_one]
        rw [Nat.mul_comm, Nat.pow_mul]
  · rfl

/-- Insert `a^k` into a sorted monomial, adding exponents on an equal atom; a merged power is
    re-inserted as one atom. -/
def insertAtom (a : NExpr) (k : Nat) : Mono → Mono
  | [] => [mergedPow a k]
  | (b, j) :: rest =>
      if NExpr.eqB a b then
        match mergedPow b (j + k) with
        | (b', 1) => if NExpr.eqB b' b then (b, 1) :: rest else insertAtom b' 1 rest
        | (b', m) => (b', m) :: rest
      else match NExpr.compare a b with
        | .lt => mergedPow a k :: (b, j) :: rest
        | _ => (b, j) :: insertAtom a k rest

theorem insertAtom_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ (m : Mono) (a : NExpr) (k : Nat), Mono.eval env aenv (insertAtom a k m)
      = a.eval env aenv ^ k * Mono.eval env aenv m
  | [], a, k => by simp [insertAtom, Mono.eval, mergedPow_eval]
  | (b, j) :: rest, a, k => by
      simp only [insertAtom]
      split
      · next h =>
          have h := (NExpr.eqB_iff a b).1 h
          subst h
          have hm := mergedPow_eval env aenv a (j + k)
          split
          · next b' hb' =>
              rw [hb'] at hm
              simp only [Nat.pow_one] at hm
              split
              · next hbb =>
                  have hbb := (NExpr.eqB_iff b' a).1 hbb
                  subst hbb
                  simp only [Mono.eval]
                  rw [Nat.pow_one]
                  rw [show ∀ (x r : Nat), x ^ k * (x ^ j * r) = x ^ (j + k) * r from
                        fun x r => by rw [Nat.pow_add]; ac_rfl]
                  rw [← hm]
              · rw [insertAtom_eval env aenv rest b' 1, Nat.pow_one, hm]
                simp only [Mono.eval]
                rw [Nat.pow_add]
                ac_rfl
          · next b' m' hb' =>
              rw [hb'] at hm
              simp only [Mono.eval]
              rw [hm, Nat.pow_add]
              ac_rfl
      · split
        · simp only [Mono.eval, mergedPow_eval]
        · simp only [Mono.eval, insertAtom_eval env aenv rest a k]
          ac_rfl

/-- Product of two monomials. -/
def Mono.mul (m₁ m₂ : Mono) : Mono :=
  m₁.foldl (fun acc t => insertAtom t.1 t.2 acc) m₂

theorem Mono.mul_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ m₁ m₂ : Mono, Mono.eval env aenv (Mono.mul m₁ m₂)
      = Mono.eval env aenv m₁ * Mono.eval env aenv m₂
  | [], m₂ => by simp [Mono.mul, Mono.eval]
  | (a, k) :: rest, m₂ => by
      show Mono.eval env aenv (Mono.mul rest (insertAtom a k m₂)) = _
      rw [Mono.mul_eval env aenv rest, insertAtom_eval]
      simp only [Mono.eval]
      ac_rfl

/-! ## §4 Terms and polynomial addition -/

/-- Insert a term with a positive coefficient into a sorted polynomial. -/
def insertTermPos (m : Mono) (c : Nat) : Poly → Poly
  | [] => [(m, c)]
  | (m', c') :: rest =>
      if Mono.eqB m m' then (m', c' + c) :: rest
      else match compareMono m m' with
        | .lt => (m, c) :: (m', c') :: rest
        | _ => (m', c') :: insertTermPos m c rest

theorem insertTermPos_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono) (c : Nat) :
    ∀ p : Poly, Poly.eval env aenv (insertTermPos m c p)
      = c * Mono.eval env aenv m + Poly.eval env aenv p
  | [] => by simp [insertTermPos, Poly.eval]
  | (m', c') :: rest => by
      simp only [insertTermPos]
      split
      · next h =>
          have h := (Mono.eqB_iff m m').1 h
          subst h
          simp only [Poly.eval]
          rw [Nat.add_mul]
          omega
      · split
        · simp only [Poly.eval]
        · simp only [Poly.eval, insertTermPos_eval env aenv m c rest]
          omega

/-- Insert a term; a zero coefficient inserts nothing. -/
def insertTerm (m : Mono) (c : Nat) (p : Poly) : Poly :=
  if c = 0 then p else insertTermPos m c p

theorem insertTerm_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono) (c : Nat)
    (p : Poly) :
    Poly.eval env aenv (insertTerm m c p) = c * Mono.eval env aenv m + Poly.eval env aenv p := by
  unfold insertTerm
  split
  · next h => subst h; simp
  · exact insertTermPos_eval env aenv m c p

/-- Merge the term `(m, c)`, followed by the rest `k` of the left operand, into `q`: at the
    first term of `q` not below `m`, add the coefficients of an equal monomial or put `m` first,
    and continue with `k` on what is left of `q`. -/
def mergeTerm (m : Mono) (c : Nat) (k : Poly → Poly) : Poly → Poly
  | [] => (m, c) :: k []
  | (m', c') :: rest =>
      if Mono.eqB m m' then (m', c' + c) :: k rest
      else match compareMono m m' with
        | .lt => (m, c) :: k ((m', c') :: rest)
        | _ => (m', c') :: mergeTerm m c k rest

theorem mergeTerm_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono) (c : Nat)
    (k : Poly → Poly) (K : Nat) (hk : ∀ q, Poly.eval env aenv (k q) = K + Poly.eval env aenv q) :
    ∀ q : Poly, Poly.eval env aenv (mergeTerm m c k q)
      = c * Mono.eval env aenv m + K + Poly.eval env aenv q
  | [] => by simp only [mergeTerm, Poly.eval, hk]; omega
  | (m', c') :: rest => by
      simp only [mergeTerm]
      split
      · next h =>
          have h := (Mono.eqB_iff m m').1 h
          subst h
          simp only [Poly.eval, hk]
          rw [Nat.add_mul]
          omega
      · split
        · simp only [Poly.eval, hk]; omega
        · simp only [Poly.eval, mergeTerm_eval env aenv m c k K hk rest]; omega

/-- Polynomial sum: the terms of `p` merged into `q` in one pass (for sorted operands, the
    sorted union with the coefficients of equal monomials added).  A zero coefficient inserts
    nothing. -/
def Poly.add : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => if c = 0 then Poly.add p q else mergeTerm m c (Poly.add p) q

theorem Poly.add_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ p q : Poly, Poly.eval env aenv (Poly.add p q) = Poly.eval env aenv p + Poly.eval env aenv q
  | [], q => by simp [Poly.add, Poly.eval]
  | (m, c) :: rest, q => by
      simp only [Poly.add]
      split
      · next h =>
          subst h
          simp only [Poly.eval, Poly.add_eval env aenv rest q]
          omega
      · rw [mergeTerm_eval env aenv m c (Poly.add rest) (Poly.eval env aenv rest)
          (fun q => Poly.add_eval env aenv rest q) q]
        simp only [Poly.eval]

/-! ## §5 Multiplication -/

/-- `c·m · q`, one scaled monomial times a polynomial. -/
def Poly.scaleMono (m : Mono) (c : Nat) (q : Poly) : Poly :=
  q.foldl (fun acc t => insertTerm (Mono.mul m t.1) (c * t.2) acc) []

theorem scaleMono_foldl_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono)
    (c : Nat) : ∀ (q acc : Poly),
      Poly.eval env aenv (q.foldl (fun acc t => insertTerm (Mono.mul m t.1) (c * t.2) acc) acc)
        = Poly.eval env aenv acc + c * Mono.eval env aenv m * Poly.eval env aenv q
  | [], acc => by simp [Poly.eval]
  | (m', c') :: rest, acc => by
      simp only [List.foldl]
      rw [scaleMono_foldl_eval env aenv m c rest, insertTerm_eval, Mono.mul_eval]
      simp only [Poly.eval]
      rw [Nat.mul_add]
      ac_rfl

theorem Poly.scaleMono_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono) (c : Nat)
    (q : Poly) : Poly.eval env aenv (Poly.scaleMono m c q)
      = c * Mono.eval env aenv m * Poly.eval env aenv q := by
  unfold Poly.scaleMono
  rw [scaleMono_foldl_eval]
  simp [Poly.eval]

/-- Polynomial product. -/
def Poly.mul (p q : Poly) : Poly :=
  p.foldl (fun acc t => Poly.add acc (Poly.scaleMono t.1 t.2 q)) []

theorem mul_foldl_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (q : Poly) :
    ∀ (p acc : Poly),
      Poly.eval env aenv (p.foldl (fun acc t => Poly.add acc (Poly.scaleMono t.1 t.2 q)) acc)
        = Poly.eval env aenv acc + Poly.eval env aenv p * Poly.eval env aenv q
  | [], acc => by simp [Poly.eval]
  | (m, c) :: rest, acc => by
      simp only [List.foldl]
      rw [mul_foldl_eval env aenv q rest, Poly.add_eval, Poly.scaleMono_eval]
      simp only [Poly.eval]
      rw [Nat.add_mul]
      ac_rfl

theorem Poly.mul_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly) :
    Poly.eval env aenv (Poly.mul p q) = Poly.eval env aenv p * Poly.eval env aenv q := by
  unfold Poly.mul
  rw [mul_foldl_eval]
  simp [Poly.eval]

/-! ## §6 Constants, atoms, literal powers -/

def Poly.const (n : Nat) : Poly := if n = 0 then [] else [([], n)]

theorem Poly.const_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (n : Nat) :
    Poly.eval env aenv (Poly.const n) = n := by
  unfold Poly.const
  split
  · next h => subst h; rfl
  · simp [Poly.eval, Mono.eval]

def Poly.atom (e : NExpr) : Poly := [([(e, 1)], 1)]

theorem Poly.atom_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (e : NExpr) :
    Poly.eval env aenv (Poly.atom e) = e.eval env aenv := by
  simp [Poly.atom, Poly.eval, Mono.eval]

def Poly.powNat (p : Poly) : Nat → Poly
  | 0 => [([], 1)]
  | n + 1 => Poly.mul (Poly.powNat p n) p

theorem Poly.powNat_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p : Poly) :
    ∀ n, Poly.eval env aenv (Poly.powNat p n) = Poly.eval env aenv p ^ n
  | 0 => by simp [Poly.powNat, Poly.eval, Mono.eval]
  | n + 1 => by
      simp only [Poly.powNat, Poly.mul_eval, Poly.powNat_eval env aenv p n, Nat.pow_succ]

/-- `some n` iff the polynomial is the constant `n`. -/
def Poly.isConst? : Poly → Option Nat
  | [] => some 0
  | [([], c)] => some c
  | _ => none

theorem Poly.isConst?_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) {n : Nat} :
    ∀ p : Poly, Poly.isConst? p = some n → Poly.eval env aenv p = n
  | [], h => by simp [Poly.isConst?] at h; subst h; rfl
  | [([], c)], h => by simp [Poly.isConst?] at h; subst h; simp [Poly.eval, Mono.eval]
  | ([], _) :: _ :: _, h => by simp [Poly.isConst?] at h
  | (_ :: _, _) :: _, h => by simp [Poly.isConst?] at h

/-- Split off the constant term: `p = (splitConst p).1 + (splitConst p).2`. -/
def splitConst : Poly → Poly × Nat
  | [] => ([], 0)
  | ([], c) :: rest => let r := splitConst rest; (r.1, c + r.2)
  | t :: rest => let r := splitConst rest; (t :: r.1, r.2)

theorem splitConst_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ p : Poly, Poly.eval env aenv p = Poly.eval env aenv (splitConst p).1 + (splitConst p).2
  | [] => by simp [splitConst, Poly.eval]
  | ([], c) :: rest => by
      simp only [splitConst, Poly.eval, Mono.eval, splitConst_eval env aenv rest]
      omega
  | (a :: m, c) :: rest => by
      simp only [splitConst, Poly.eval, splitConst_eval env aenv rest]
      omega

/-! ## §7 Back to an expression — the canonical re-spelling -/

/-- `a^k` as an expression; a power never nests (§3), its exponent is scaled instead. -/
def atomExpr (a : NExpr) (k : Nat) : NExpr :=
  if k = 1 then a else
  match a with
  | .pow base ex => .pow base (scaleExpr k ex)
  | _ => .pow a (.lit k)

theorem atomExpr_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (a : NExpr) (k : Nat) :
    (atomExpr a k).eval env aenv = a.eval env aenv ^ k := by
  unfold atomExpr
  split
  · next h => subst h; simp
  · split
    · simp only [NExpr.eval, scaleExpr_eval]
      rw [Nat.mul_comm, Nat.pow_mul]
    · simp [NExpr.eval]

/-- Left-nested product, `acc * a₁^k₁ * a₂^k₂ * …`. -/
def Mono.toExprAux (acc : NExpr) : Mono → NExpr
  | [] => acc
  | (a, k) :: rest => Mono.toExprAux (.mul acc (atomExpr a k)) rest

theorem Mono.toExprAux_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ (m : Mono) (acc : NExpr),
      (Mono.toExprAux acc m).eval env aenv = acc.eval env aenv * Mono.eval env aenv m
  | [], acc => by simp [Mono.toExprAux, Mono.eval]
  | (a, k) :: rest, acc => by
      simp only [Mono.toExprAux, Mono.eval]
      rw [Mono.toExprAux_eval env aenv rest]
      simp only [NExpr.eval, atomExpr_eval]
      ac_rfl

def Mono.toExpr : Mono → NExpr
  | [] => .lit 1
  | (a, k) :: rest => Mono.toExprAux (atomExpr a k) rest

theorem Mono.toExpr_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ m : Mono, (Mono.toExpr m).eval env aenv = Mono.eval env aenv m
  | [] => by simp [Mono.toExpr, Mono.eval, NExpr.eval]
  | (a, k) :: rest => by
      simp only [Mono.toExpr, Mono.eval, Mono.toExprAux_eval, atomExpr_eval]

/-- One term: `c`, `m`, or `c * m`. -/
def termExpr : Mono × Nat → NExpr
  | ([], c) => .lit c
  | (m, 1) => Mono.toExpr m
  | (m, c) => .mul (.lit c) (Mono.toExpr m)

theorem termExpr_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ t : Mono × Nat, (termExpr t).eval env aenv = t.2 * Mono.eval env aenv t.1
  | ([], c) => by simp [termExpr, NExpr.eval, Mono.eval]
  | (a :: m, 1) => by simp [termExpr, Mono.toExpr_eval]
  | (a :: m, 0) => by simp [termExpr, NExpr.eval, Mono.toExpr_eval]
  | (a :: m, c + 2) => by simp [termExpr, NExpr.eval, Mono.toExpr_eval]

/-- Left-nested sum. -/
def sumExprs (acc : NExpr) : List NExpr → NExpr
  | [] => acc
  | t :: ts => sumExprs (.add acc t) ts

def listEval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) : List NExpr → Nat
  | [] => 0
  | e :: es => e.eval env aenv + listEval env aenv es

theorem sumExprs_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ (ts : List NExpr) (acc : NExpr),
      (sumExprs acc ts).eval env aenv = acc.eval env aenv + listEval env aenv ts
  | [], acc => by simp [sumExprs, listEval]
  | t :: ts, acc => by
      simp only [sumExprs, listEval]
      rw [sumExprs_eval env aenv ts]
      simp only [NExpr.eval]
      omega

theorem listEval_append {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ xs ys : List NExpr, listEval env aenv (xs ++ ys) = listEval env aenv xs + listEval env aenv ys
  | [], ys => by simp [listEval]
  | x :: xs, ys => by simp only [List.cons_append, listEval, listEval_append env aenv xs]; omega

theorem listEval_map_termExpr {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ p : Poly, listEval env aenv (p.map termExpr) = Poly.eval env aenv p
  | [] => by simp [listEval, Poly.eval]
  | t :: rest => by
      simp only [List.map, listEval, Poly.eval, termExpr_eval, listEval_map_termExpr env aenv rest]

/-- The term list of the canonical re-spelling: non-constant terms in canonical order, then
    the constant, if any. -/
def toExprTerms (p : Poly) : List NExpr :=
  (splitConst p).1.map termExpr
    ++ (if (splitConst p).2 = 0 then [] else [NExpr.lit (splitConst p).2])

theorem toExprTerms_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p : Poly) :
    listEval env aenv (toExprTerms p) = Poly.eval env aenv p := by
  unfold toExprTerms
  have hs := splitConst_eval env aenv p
  rw [listEval_append, listEval_map_termExpr]
  split
  · next h => simp [listEval]; omega
  · simp [listEval, NExpr.eval]; omega

/-- The canonical re-spelling, as a left-nested sum. -/
def Poly.toExpr (p : Poly) : NExpr :=
  match toExprTerms p with
  | [] => .lit 0
  | t :: ts => sumExprs t ts

theorem Poly.toExpr_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p : Poly) :
    (Poly.toExpr p).eval env aenv = Poly.eval env aenv p := by
  unfold Poly.toExpr
  have key := toExprTerms_eval env aenv p
  split
  · next h => rw [h] at key; simp [listEval] at key; simp [NExpr.eval]; omega
  · next t ts h => rw [h] at key; rw [sumExprs_eval]; simp only [listEval] at key; omega

/-! ## §8 Cancellation — the invariant-free common part -/

/-- Remove up to `c` copies of `m` from `q`: `(k, q')` with `q = k·m + q'` and `k ≤ c`. -/
def take (m : Mono) (c : Nat) : Poly → Nat × Poly
  | [] => (0, [])
  | (m', c') :: rest =>
      if Mono.eqB m m' then
        let k := min c c'
        (k, if c' - k = 0 then rest else (m', c' - k) :: rest)
      else
        let r := take m c rest
        (r.1, (m', c') :: r.2)

theorem take_le (m : Mono) (c : Nat) : ∀ q : Poly, (take m c q).1 ≤ c
  | [] => by simp [take]
  | (m', c') :: rest => by
      simp only [take]
      split
      · simp; omega
      · exact take_le m c rest

theorem take_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (m : Mono) (c : Nat) :
    ∀ q : Poly, Poly.eval env aenv q
      = (take m c q).1 * Mono.eval env aenv m + Poly.eval env aenv (take m c q).2
  | [] => by simp [take, Poly.eval]
  | (m', c') :: rest => by
      simp only [take]
      split
      · next h =>
          have h := (Mono.eqB_iff m m').1 h
          subst h
          split
          · next h0 =>
              simp only [Poly.eval]
              have : min c c' = c' := by omega
              rw [this]
          · simp only [Poly.eval]
            have hsum : min c c' * Mono.eval env aenv m + (c' - min c c') * Mono.eval env aenv m
                = c' * Mono.eval env aenv m := by
              rw [← Nat.add_mul]
              have : min c c' + (c' - min c c') = c' := by omega
              rw [this]
            omega
      · dsimp only
        simp only [Poly.eval]
        rw [take_eval env aenv m c rest]
        omega

/-- Cancel the common part: `(p', q')` with `p + q' = p' + q`. -/
def cancel : Poly → Poly → Poly × Poly
  | [], q => ([], q)
  | (m, c) :: rest, q =>
      let r := take m c q
      let s := cancel rest r.2
      (if c - r.1 = 0 then s.1 else (m, c - r.1) :: s.1, s.2)

theorem cancel_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ p q : Poly, Poly.eval env aenv p + Poly.eval env aenv (cancel p q).2
      = Poly.eval env aenv (cancel p q).1 + Poly.eval env aenv q
  | [], q => by simp [cancel, Poly.eval]
  | (m, c) :: rest, q => by
      simp only [cancel]
      have ht := take_eval env aenv m c q
      have hl := take_le m c q
      have ih := cancel_eval env aenv rest (take m c q).2
      split
      · next h0 =>
          simp only [Poly.eval]
          have hk : (take m c q).1 = c := by omega
          rw [hk] at ht
          omega
      · simp only [Poly.eval]
        have hsplit : (c - (take m c q).1) * Mono.eval env aenv m
            + (take m c q).1 * Mono.eval env aenv m = c * Mono.eval env aenv m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hl]
        omega

/-! ## §9 The conservative order -/

/-- `p ≤ q` when the whole of `p` is covered by `q`.  Sound when `true`; `false` decides nothing. -/
def Poly.le? (p q : Poly) : Bool := (cancel p q).1.isEmpty

theorem Poly.le?_sound {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly)
    (h : Poly.le? p q = true) : Poly.eval env aenv p ≤ Poly.eval env aenv q := by
  unfold Poly.le? at h
  have hc := cancel_eval env aenv p q
  have hz : (cancel p q).1 = [] := by
    cases hcz : (cancel p q).1 with
    | nil => rfl
    | cons _ _ => rw [hcz] at h; simp at h
  rw [hz] at hc
  simp only [Poly.eval] at hc
  omega

/-! ## §10 Monus -/

def subOf (p' q' : Poly) : Poly :=
  match q' with
  | [] => p'
  | _ =>
    match p' with
    | [] => []
    | _ =>
      match Poly.isConst? p', Poly.isConst? q' with
      | some a, some b => Poly.const (a - b)
      | _, _ => Poly.atom (.sub (Poly.toExpr p') (Poly.toExpr q'))

theorem subOf_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q p' q' : Poly)
    (h : Poly.eval env aenv p + Poly.eval env aenv q' = Poly.eval env aenv p' +
    Poly.eval env aenv q) :
    Poly.eval env aenv (subOf p' q') = Poly.eval env aenv p - Poly.eval env aenv q := by
  unfold subOf
  split
  · simp only [Poly.eval] at h; omega
  · split
    · simp only [Poly.eval] at h; simp only [Poly.eval]; omega
    · split
      · next a b ha hb =>
          rw [Poly.const_eval, Poly.isConst?_eval env aenv _ ha,
            Poly.isConst?_eval env aenv _ hb] at *
          omega
      · rw [Poly.atom_eval]
        simp only [NExpr.eval, Poly.toExpr_eval]
        omega

/-- After cancellation: a bare monus atom on the left re-associates, `(x - y) - q = x - (y + q)`
    (`Nat.sub_sub`), so a chain of monus flattens into one.  `renorm` re-normalises the atom's
    two canonical operands; it is the fuel-bounded normaliser itself (§14), and the theorem
    below assumes only that it changes no value. -/
def subCore (renorm : NExpr → Poly) (p' q' : Poly) : Poly :=
  match p' with
  | [([(.sub x y, 1)], 1)] =>
      subOf (cancel (renorm x) (Poly.add (renorm y) q')).1
            (cancel (renorm x) (Poly.add (renorm y) q')).2
  | _ => subOf p' q'

theorem subCore_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (renorm : NExpr → Poly)
    (hren : ∀ e, Poly.eval env aenv (renorm e) = e.eval env aenv) (p q p' q' : Poly)
    (h : Poly.eval env aenv p + Poly.eval env aenv q' = Poly.eval env aenv p' +
    Poly.eval env aenv q) :
    Poly.eval env aenv (subCore renorm p' q') = Poly.eval env aenv p - Poly.eval env aenv q := by
  unfold subCore
  split
  · next x y =>
      rw [subOf_eval env aenv (renorm x) (Poly.add (renorm y) q') _ _
            (cancel_eval env aenv (renorm x) (Poly.add (renorm y) q')),
          Poly.add_eval, hren, hren]
      simp only [Poly.eval, Mono.eval, NExpr.eval, Nat.pow_one, Nat.mul_one, Nat.one_mul,
        Nat.add_zero] at h
      omega
  · exact subOf_eval env aenv p q p' q' h

/-- ℕ monus on polynomials, with a re-normaliser for the reassociation rule. -/
def Poly.subWith (renorm : NExpr → Poly) (p q : Poly) : Poly :=
  subCore renorm (cancel p q).1 (cancel p q).2

theorem Poly.subWith_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (renorm : NExpr → Poly)
    (hren : ∀ e, Poly.eval env aenv (renorm e) = e.eval env aenv) (p q : Poly) :
    Poly.eval env aenv (Poly.subWith renorm p q) = Poly.eval env aenv p - Poly.eval env aenv q :=
  subCore_eval env aenv renorm hren p q _ _ (cancel_eval env aenv p q)

/-- ℕ monus without re-normalisation (the reassociation rule then keeps the operands as they
are). -/
def Poly.sub (p q : Poly) : Poly := Poly.subWith Poly.atom p q

theorem Poly.sub_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly) :
    Poly.eval env aenv (Poly.sub p q) = Poly.eval env aenv p - Poly.eval env aenv q :=
  Poly.subWith_eval env aenv Poly.atom (fun e => Poly.atom_eval env aenv e) p q

/-! ## §11 Division and remainder -/

/-- `some (p / k)` when `k` divides every coefficient. -/
def divAll (k : Nat) (p : Poly) : Option Poly :=
  if p.all (fun t => decide (t.2 % k = 0)) then some (p.map (fun t => (t.1, t.2 / k))) else none

theorem divAll_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (k : Nat) :
    ∀ (p r : Poly), divAll k p = some r → k * Poly.eval env aenv r = Poly.eval env aenv p
  | p, r, h => by
      unfold divAll at h
      split at h
      · next hall =>
          simp only [Option.some.injEq] at h
          subst h
          induction p with
          | nil => simp [Poly.eval]
          | cons t rest ih =>
              simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
              simp only [List.map, Poly.eval]
              rw [Nat.mul_add, ih hall.2, ← Nat.mul_assoc,
                  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hall.1)]
      · simp at h

def Poly.div (p q : Poly) : Poly :=
  match Poly.isConst? q with
  | some 0 => []
  | some (k + 1) =>
      match Poly.isConst? p with
      | some a => Poly.const (a / (k + 1))
      | none =>
          match divAll (k + 1) p with
          | some r => r
          | none => Poly.atom (.div (Poly.toExpr p) (Poly.toExpr q))
  | none =>
      match p with
      | [] => []
      | _ => Poly.atom (.div (Poly.toExpr p) (Poly.toExpr q))

theorem Poly.div_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly) :
    Poly.eval env aenv (Poly.div p q) = Poly.eval env aenv p / Poly.eval env aenv q := by
  unfold Poly.div
  split
  · next hq => rw [Poly.isConst?_eval env aenv q hq]; simp [Poly.eval]
  · next k hq =>
      rw [Poly.isConst?_eval env aenv q hq]
      split
      · next a hp => rw [Poly.isConst?_eval env aenv p hp, Poly.const_eval]
      · split
        · next r hr =>
            rw [← divAll_eval env aenv (k + 1) p r hr, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
        · rw [Poly.atom_eval]
          simp only [NExpr.eval, Poly.toExpr_eval, Poly.isConst?_eval env aenv q hq]
  · split
    · simp [Poly.eval]
    · rw [Poly.atom_eval]; simp only [NExpr.eval, Poly.toExpr_eval]

def Poly.mod (p q : Poly) : Poly :=
  match Poly.isConst? q with
  | some 0 => p
  | some (k + 1) =>
      match Poly.isConst? p with
      | some a => Poly.const (a % (k + 1))
      | none =>
          match divAll (k + 1) p with
          | some _ => []
          | none => Poly.atom (.mod (Poly.toExpr p) (Poly.toExpr q))
  | none =>
      match p with
      | [] => []
      | _ => Poly.atom (.mod (Poly.toExpr p) (Poly.toExpr q))

theorem Poly.mod_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly) :
    Poly.eval env aenv (Poly.mod p q) = Poly.eval env aenv p % Poly.eval env aenv q := by
  unfold Poly.mod
  split
  · next hq => rw [Poly.isConst?_eval env aenv q hq]; simp
  · next k hq =>
      rw [Poly.isConst?_eval env aenv q hq]
      split
      · next a hp => rw [Poly.isConst?_eval env aenv p hp, Poly.const_eval]
      · split
        · next r hr =>
            rw [← divAll_eval env aenv (k + 1) p r hr, Nat.mul_mod_right]; rfl
        · rw [Poly.atom_eval]
          simp only [NExpr.eval, Poly.toExpr_eval, Poly.isConst?_eval env aenv q hq]
  · split
    · simp [Poly.eval]
    · rw [Poly.atom_eval]; simp only [NExpr.eval, Poly.toExpr_eval]

/-! ## §12 Powers -/

/-- `some (base, ex)` when the polynomial is one bare power atom. -/
def Poly.barePow? : Poly → Option (NExpr × NExpr)
  | [([(.pow base ex, 1)], 1)] => some (base, ex)
  | _ => none

theorem Poly.barePow?_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) {base ex : NExpr} :
    ∀ p : Poly, Poly.barePow? p = some (base, ex) →
      Poly.eval env aenv p = base.eval env aenv ^ ex.eval env aenv := by
  intro p h
  unfold Poly.barePow? at h
  split at h
  · next base' ex' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Poly.eval, Mono.eval, NExpr.eval]
  · simp at h

/-- A literal exponent: a constant base folds, a bare power merges its exponent, a small
    exponent expands, the rest is an atom. -/
def Poly.powConst (p : Poly) (n : Nat) : Poly :=
  match Poly.isConst? p with
  | some a => Poly.const (a ^ n)
  | none =>
      match Poly.barePow? p with
      | some (base, ex) =>
          if n = 0 then Poly.const 1 else Poly.atom (.pow base (scaleExpr n ex))
      | none => if n ≤ 8 then Poly.powNat p n else Poly.atom (.pow (Poly.toExpr p) (.lit n))

theorem Poly.powConst_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p : Poly) (n : Nat) :
    Poly.eval env aenv (Poly.powConst p n) = Poly.eval env aenv p ^ n := by
  unfold Poly.powConst
  split
  · next a hp => rw [Poly.isConst?_eval env aenv p hp, Poly.const_eval]
  · split
    · next base ex hp =>
        rw [Poly.barePow?_eval env aenv p hp]
        split
        · next h0 => subst h0; simp [Poly.const_eval]
        · rw [Poly.atom_eval]
          simp only [NExpr.eval, scaleExpr_eval]
          rw [Nat.mul_comm, Nat.pow_mul]
    · split
      · rw [Poly.powNat_eval]
      · rw [Poly.atom_eval]; simp only [NExpr.eval, Poly.toExpr_eval]

/-- `p ^ (qs + c)` with `qs` symbolic: `p^c · p^qs`, the constant split off (plan decision D1);
    a bare power base folds its exponent in, so no power is ever nested. -/
def powSym (p qs : Poly) (c : Nat) : Poly :=
  match Poly.barePow? p with
  | some (base, ex) =>
      let e := if c = 0 then NExpr.mul ex (Poly.toExpr qs)
               else NExpr.add (NExpr.mul ex (Poly.toExpr qs)) (scaleExpr c ex)
      Poly.atom (.pow base e)
  | none =>
      if c = 0 then Poly.atom (.pow (Poly.toExpr p) (Poly.toExpr qs))
      else Poly.mul (Poly.powConst p c) (Poly.atom (.pow (Poly.toExpr p) (Poly.toExpr qs)))

theorem powSym_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p qs : Poly) (c : Nat) :
    Poly.eval env aenv (powSym p qs c) = Poly.eval env aenv p ^ (Poly.eval env aenv qs + c) := by
  unfold powSym
  split
  · next base ex hp =>
      rw [Poly.barePow?_eval env aenv p hp, Poly.atom_eval]
      split
      · next h0 =>
          subst h0
          simp only [NExpr.eval, Poly.toExpr_eval, Nat.add_zero]
          rw [Nat.pow_mul]
      · simp only [NExpr.eval, Poly.toExpr_eval, scaleExpr_eval]
        rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm c, Nat.pow_mul, ← Nat.pow_add]
  · split
    · next h0 => subst h0; rw [Poly.atom_eval]; simp [NExpr.eval, Poly.toExpr_eval]
    · rw [Poly.mul_eval, Poly.powConst_eval, Poly.atom_eval]
      simp only [NExpr.eval, Poly.toExpr_eval]
      rw [Nat.pow_add, Nat.mul_comm]

/-- `p ^ q`. -/
def Poly.pow (p q : Poly) : Poly :=
  match Poly.isConst? q with
  | some n => Poly.powConst p n
  | none => powSym p (splitConst q).1 (splitConst q).2

theorem Poly.pow_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (p q : Poly) :
    Poly.eval env aenv (Poly.pow p q) = Poly.eval env aenv p ^ Poly.eval env aenv q := by
  unfold Poly.pow
  split
  · next n hq => rw [Poly.isConst?_eval env aenv q hq, Poly.powConst_eval]
  · rw [powSym_eval, ← splitConst_eval]

/-! ## §13 The conditional -/

def Poly.ifLt (x y a b : Poly) : Poly :=
  if Poly.eqB a b then a else
  match Poly.isConst? x, Poly.isConst? y with
  | some p, some q => if p < q then a else b
  | _, _ =>
      if Poly.le? y x then b
      else if Poly.le? (Poly.add x (Poly.const 1)) y then a
      else Poly.atom (.ifLt (Poly.toExpr x) (Poly.toExpr y) (Poly.toExpr a) (Poly.toExpr b))

theorem Poly.ifLt_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (x y a b : Poly) :
    Poly.eval env aenv (Poly.ifLt x y a b)
      = if Poly.eval env aenv x < Poly.eval env aenv y
        then Poly.eval env aenv a else Poly.eval env aenv b := by
  unfold Poly.ifLt
  split
  · next h => have h := (Poly.eqB_iff a b).1 h; subst h; simp
  · split
    · next p q hx hy =>
        rw [Poly.isConst?_eval env aenv x hx, Poly.isConst?_eval env aenv y hy]
        by_cases hpq : p < q <;> simp [hpq]
    · split
      · next hle =>
          have := Poly.le?_sound env aenv y x hle
          rw [ite_eq_right (by omega)]
      · split
        · next hlt =>
            have := Poly.le?_sound env aenv _ _ hlt
            rw [Poly.add_eval, Poly.const_eval] at this
            rw [ite_eq_left (by omega)]
        · rw [Poly.atom_eval]; simp only [NExpr.eval, Poly.toExpr_eval]

/-! ## §14 The normaliser and its soundness

One structural pass over the expression (`normStep`), parameterised by the re-normaliser the
monus rule needs; the re-normaliser is the pass itself at one unit less fuel (`normF`).  Both
recursions are structural — on the expression and on the fuel — so the kernel evaluates them.
Out of fuel, an expression is kept as an opaque atom, which is still sound; the fuel only bounds
how deeply nested monus chains are flattened, and `norm` gives it the expression's size, which
is more than any chain can use. -/

/-- One structural pass. -/
def normStep (renorm : NExpr → Poly) : NExpr → Poly
  | .var s => Poly.atom (.var s)
  | .lit n => Poly.const n
  | .add a b => Poly.add (normStep renorm a) (normStep renorm b)
  | .sub a b => Poly.subWith renorm (normStep renorm a) (normStep renorm b)
  | .mul a b => Poly.mul (normStep renorm a) (normStep renorm b)
  | .div a b => Poly.div (normStep renorm a) (normStep renorm b)
  | .pow a b => Poly.pow (normStep renorm a) (normStep renorm b)
  | .mod a b => Poly.mod (normStep renorm a) (normStep renorm b)
  | .idx name i => Poly.atom (.idx name (Poly.toExpr (normStep renorm i)))
  | .ifLt x y a b =>
      Poly.ifLt (normStep renorm x) (normStep renorm y) (normStep renorm a) (normStep renorm b)
  | .tableMax name bound => Poly.atom (.tableMax name (Poly.toExpr (normStep renorm bound)))
  | .recBand lo hi st =>
      Poly.atom (.recBand (Poly.toExpr (normStep renorm lo)) (Poly.toExpr (normStep renorm hi))
        (Poly.toExpr (normStep renorm st)))

theorem normStep_eval (renorm : NExpr → Poly)
    (hren : ∀ {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (e : NExpr),
      Poly.eval env aenv (renorm e) = e.eval env aenv) (e : NExpr) {E : Type} [ScalarEnv E] :
    ∀ (env : E) (aenv : ArrEnv), Poly.eval env aenv (normStep renorm e) = e.eval env aenv := by
  induction e with
  | var s => intro env aenv; simp [normStep, Poly.atom_eval, NExpr.eval]
  | lit n => intro env aenv; simp [normStep, Poly.const_eval, NExpr.eval]
  | add a b iha ihb => intro env aenv; simp only [normStep, NExpr.eval, Poly.add_eval, iha, ihb]
  | sub a b iha ihb =>
      intro env aenv
      simp only [normStep, NExpr.eval, Poly.subWith_eval env aenv renorm (hren env aenv), iha, ihb]
  | mul a b iha ihb => intro env aenv; simp only [normStep, NExpr.eval, Poly.mul_eval, iha, ihb]
  | div a b iha ihb => intro env aenv; simp only [normStep, NExpr.eval, Poly.div_eval, iha, ihb]
  | pow a b iha ihb => intro env aenv; simp only [normStep, NExpr.eval, Poly.pow_eval, iha, ihb]
  | mod a b iha ihb => intro env aenv; simp only [normStep, NExpr.eval, Poly.mod_eval, iha, ihb]
  | idx name i ih =>
      intro env aenv
      simp only [normStep, Poly.atom_eval, NExpr.eval, Poly.toExpr_eval, ih]
  | ifLt x y a b ihx ihy iha ihb =>
      intro env aenv
      simp only [normStep, NExpr.eval, Poly.ifLt_eval, ihx, ihy, iha, ihb]
  | tableMax name bound ih =>
      intro env aenv
      simp only [normStep, Poly.atom_eval, NExpr.eval, Poly.toExpr_eval, ih]
  | recBand lo hi st ihlo ihhi ihst =>
      intro env aenv
      simp only [normStep, Poly.atom_eval, NExpr.eval, Poly.toExpr_eval, ihlo, ihhi, ihst]

/-- The fuelled normaliser; out of fuel, the expression is one opaque atom. -/
def normF : Nat → NExpr → Poly
  | 0 => fun e => Poly.atom e
  | f + 1 => normStep (normF f)

theorem normF_eval {E : Type} [ScalarEnv E] :
    ∀ (f : Nat) (e : NExpr) (env : E) (aenv : ArrEnv),
      Poly.eval env aenv (normF f e) = e.eval env aenv
  | 0, e, env, aenv => by simp [normF, Poly.atom_eval]
  | f + 1, e, env, aenv =>
      normStep_eval (normF f) (fun env aenv e => normF_eval f e env aenv) e env aenv

/-- Node count, the fuel `norm` spends. -/
def NExpr.size : NExpr → Nat
  | .var _ => 1
  | .lit _ => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1
  | .div a b => a.size + b.size + 1
  | .pow a b => a.size + b.size + 1
  | .mod a b => a.size + b.size + 1
  | .idx _ i => i.size + 1
  | .ifLt x y a b => x.size + y.size + a.size + b.size + 1
  | .tableMax _ bound => bound.size + 1
  | .recBand lo hi st => lo.size + hi.size + st.size + 1

/-- The normaliser. -/
def norm (e : NExpr) : Poly := normF e.size e

/-- **`norm` changes no value, in any environment.** -/
theorem norm_eval (e : NExpr) {E : Type} [ScalarEnv E] :
    ∀ (env : E) (aenv : ArrEnv), Poly.eval env aenv (norm e) = e.eval env aenv :=
  fun env aenv => normF_eval e.size e env aenv

/-- Equal normal forms are equal values, everywhere. -/
theorem eq_of_norm_eq {a b : NExpr} (h : norm a = norm b) {E : Type} [ScalarEnv E] :
    ∀ (env : E) (aenv : ArrEnv), a.eval env aenv = b.eval env aenv := by
  intro env aenv
  rw [← norm_eval a, ← norm_eval b, h]

/-- The canonical re-spelling of an expression means the same thing. -/
theorem canon_eval (e : NExpr) {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    (Poly.toExpr (norm e)).eval env aenv = e.eval env aenv := by
  rw [Poly.toExpr_eval, norm_eval]

/-- A decided `≤` between normal forms holds everywhere. -/
theorem le_of_norm_le {a b : NExpr} (h : Poly.le? (norm a) (norm b) = true) {E : Type}
    [ScalarEnv E] : ∀ (env : E) (aenv : ArrEnv), a.eval env aenv ≤ b.eval env aenv := by
  intro env aenv
  have := Poly.le?_sound env aenv (norm a) (norm b) h
  rwa [norm_eval, norm_eval] at this

end FormalRV.Core.Symbolic
