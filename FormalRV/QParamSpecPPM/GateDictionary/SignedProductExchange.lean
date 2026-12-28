import Mathlib.Data.Matrix.Basic
import FormalRV.Verifier.ProofGate

/-!
# Exchange of products with a checked anticommutation parity

This module exchanges products of factors under a checked anticommutation parity. Individual factors
may anticommute, and two negative exchanges cancel: `twist` applies a sign, `parity`, `rowParity`
and `wordParity` count anticommutations, and `one_product`, `products` and `checked_products` are
the exchange results (`fold_sound`, `step_sound` for the checker). No factorwise commuting
assumption is substituted for the compiler's parity decision.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SignedProductExchange

def twist {R : Type*} [Neg R] (b : Bool) (x : R) : R := if b then -x else x

theorem bx_assoc (a b c : Bool) : Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bx_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

theorem twist_twist {R : Type*} [AddGroup R] (a b : Bool) (x : R) :
    twist a (twist b x) = twist (Bool.xor a b) x := by
  cases a <;> cases b <;> simp [twist]

theorem twist_mul {R : Type*} [Ring R] (b : Bool) (x y : R) :
    twist b x * y = twist b (x * y) := by cases b <;> simp [twist]

theorem mul_twist {R : Type*} [Ring R] (b : Bool) (x y : R) :
    x * twist b y = twist b (x * y) := by cases b <;> simp [twist]

def parity : List Bool → Bool
  | [] => false
  | b :: bs => Bool.xor b (parity bs)

def rowParity {α β : Type*} (anti : α → β → Bool) (p : α) (qs : List β) : Bool :=
  parity (qs.map (anti p))

def wordParity {α β : Type*} (anti : α → β → Bool) (ps : List α) (qs : List β) : Bool :=
  parity (ps.map (fun p => rowParity anti p qs))

theorem one_product {R α β : Type*} [Ring R] (A : α → R) (B : β → R)
    (anti : α → β → Bool) (p : α) (qs : List β)
    (h : ∀ q ∈ qs, A p * B q = twist (anti p q) (B q * A p)) :
    A p * (qs.map B).prod = twist (rowParity anti p qs) ((qs.map B).prod * A p) := by
  induction qs with
  | nil => simp [rowParity, parity, twist]
  | cons q qs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem q hx))
    simp only [List.map_cons, List.prod_cons, rowParity, parity] at ht ⊢
    calc
      A p * (B q * (qs.map B).prod) = (A p * B q) * (qs.map B).prod :=
        (mul_assoc _ _ _).symm
      _ = twist (anti p q) ((B q * A p) * (qs.map B).prod) := by
        rw [h q (by simp), twist_mul]
      _ = twist (anti p q) (B q * (A p * (qs.map B).prod)) := by rw [mul_assoc]
      _ = twist (anti p q) (B q * twist (parity (qs.map (anti p)))
          ((qs.map B).prod * A p)) := by rw [ht]
      _ = twist (Bool.xor (anti p q) (parity (qs.map (anti p))))
          ((B q * (qs.map B).prod) * A p) := by
        rw [mul_twist, twist_twist, mul_assoc]

theorem products {R α β : Type*} [Ring R] (A : α → R) (B : β → R)
    (anti : α → β → Bool) (ps : List α) (qs : List β)
    (h : ∀ p ∈ ps, ∀ q ∈ qs, A p * B q = twist (anti p q) (B q * A p)) :
    (ps.map A).prod * (qs.map B).prod =
      twist (wordParity anti ps qs) ((qs.map B).prod * (ps.map A).prod) := by
  induction ps with
  | nil => simp [wordParity, parity, twist]
  | cons p ps ih =>
    have hp := one_product A B anti p qs (h p (by simp))
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem p hx))
    simp only [List.map_cons, List.prod_cons, wordParity, parity] at ht ⊢
    calc
      (A p * (ps.map A).prod) * (qs.map B).prod =
          A p * ((ps.map A).prod * (qs.map B).prod) := mul_assoc _ _ _
      _ = twist (parity (ps.map (fun x => rowParity anti x qs)))
          (A p * ((qs.map B).prod * (ps.map A).prod)) := by rw [ht, mul_twist]
      _ = twist (parity (ps.map (fun x => rowParity anti x qs)))
          ((A p * (qs.map B).prod) * (ps.map A).prod) := by rw [mul_assoc]
      _ = twist (Bool.xor (parity (ps.map (fun x => rowParity anti x qs)))
          (rowParity anti p qs)) (((qs.map B).prod * A p) * (ps.map A).prod) := by
        rw [hp, twist_mul, twist_twist]
      _ = twist (Bool.xor (rowParity anti p qs)
          (parity (ps.map (fun x => rowParity anti x qs))))
          ((qs.map B).prod * (A p * (ps.map A).prod)) := by rw [bx_comm, mul_assoc]

/-- The exact optional update used by PauliAlgebra.commutesD?. -/
def step (acc anti : Option Bool) : Option Bool := match acc, anti with
  | some b, some true => some (!b)
  | some b, some false => some b
  | _, _ => none

theorem fold_none {α : Type*} (f : α → Option Bool → Option Bool) (xs : List α)
    (hn : ∀ x ∈ xs, f x none = none) : xs.foldl (fun a x => f x a) none = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hn x (by simp)]
    exact ih (fun y hy => hn y (List.mem_cons_of_mem x hy))

/-- A successful optional fold agrees with its total parity interpretation.
Failure is absorbing, so an undecidable pair cannot be silently discarded. -/
theorem fold_sound {α : Type*} (f : α → Option Bool → Option Bool) (bit : α → Bool)
    (xs : List α) (hn : ∀ x ∈ xs, f x none = none)
    (hs : ∀ x ∈ xs, ∀ a b, f x (some a) = some b → b = Bool.xor a (bit x)) :
    ∀ a b, xs.foldl (fun acc x => f x acc) (some a) = some b →
      b = Bool.xor a (parity (xs.map bit)) := by
  induction xs with
  | nil => intro a b h; cases h; cases a <;> rfl
  | cons x xs ih =>
    intro a b hab
    simp only [List.foldl_cons] at hab
    cases hx : f x (some a) with
    | none =>
      rw [hx, fold_none f xs (fun y hy => hn y (List.mem_cons_of_mem x hy))] at hab
      contradiction
    | some c =>
      rw [hx] at hab
      have hc := hs x (by simp) a c hx
      have ht := ih (fun y hy => hn y (List.mem_cons_of_mem x hy))
        (fun y hy => hs y (List.mem_cons_of_mem x hy)) c b hab
      simpa only [List.map_cons, parity, hc, bx_assoc] using ht

theorem step_sound {c : Option Bool} {v a b : Bool}
    (hc : ∀ k, c = some k → k = v) (h : step (some a) c = some b) :
    b = Bool.xor a v := by
  cases c with
  | none => simp [step] at h
  | some k =>
    have hk := hc k rfl
    subst v
    cases a <;> cases k <;> cases h <;> rfl

/-- The nested parity calculation used by the compiler. -/
theorem checked_products {α β : Type*} (check : α → β → Option Bool)
    (anti : α → β → Bool) (ps : List α) (qs : List β)
    (hc : ∀ p ∈ ps, ∀ q ∈ qs, ∀ b, check p q = some b → b = anti p q)
    (h : ps.foldl (fun acc p => qs.foldl (fun a q => step a (check p q)) acc)
      (some true) = some true) : wordParity anti ps qs = false := by
  have hn (p : α) : qs.foldl (fun a q => step a (check p q)) none = none :=
    fold_none (fun q a => step a (check p q)) qs (fun q _ => by cases check p q <;> rfl)
  have hs (p : α) (hp : p ∈ ps) (a b : Bool)
      (hab : qs.foldl (fun acc q => step acc (check p q)) (some a) = some b) :
      b = Bool.xor a (rowParity anti p qs) :=
    fold_sound (fun q acc => step acc (check p q)) (anti p) qs
      (fun q _ => by cases check p q <;> rfl)
      (fun q hq a b hh => step_sound (hc p hp q hq) hh) a b hab
  have ht := fold_sound (fun p acc => qs.foldl (fun a q => step a (check p q)) acc)
    (fun p => rowParity anti p qs) ps (fun p _ => hn p) hs true true h
  change true = Bool.xor true (wordParity anti ps qs) at ht
  cases hp : wordParity anti ps qs with
  | false => rfl
  | true => rw [hp] at ht; cases ht

#verify_clean products
#verify_clean checked_products

end FormalRV.QParamSpecPPM.SignedProductExchange
