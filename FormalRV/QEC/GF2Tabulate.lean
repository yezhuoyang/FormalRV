import FormalRV.QEC.GF2Linear

/-!
# GF(2) sums and tabulated matrices

This module gives two tools that turn a statement about list-based GF(2) matrices into a statement
about entry functions. `xorSum l f` is the GF(2) sum of `f` over the list `l`: it is additive
(`xorSum_xor`), linear (`xorSum_and_right`), it exchanges with a second sum (`xorSum_comm`), and
against the indicator of one index it selects that index (`xorSum_range_select`). The inner product
`dotBit` of two vectors read off one list is such a sum (`dotBit_map`), and it splits over a
concatenation (`dotBit_append`). `tabulate n f` is the `n × n` matrix with entry `f i j`: its
transpose and the horizontal concatenation of two tables are read off the entry functions
(`transpose_tabulate`, `hcat_tabulate`), and a block list over two ranges is one list over the
product range (`flatMap_range_map`).
-/

namespace FormalRV.Framework.LDPC

/-! ## §1. GF(2) sums over a list -/

/-- The GF(2) sum of `f` over a list. -/
def xorSum {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => xor (f x) acc) false

/-- The sum over the empty list is `false`. -/
@[simp] theorem xorSum_nil {α : Type} (f : α → Bool) : xorSum [] f = false := rfl

/-- The sum over `x :: l` adds `f x` to the sum over `l`. -/
@[simp] theorem xorSum_cons {α : Type} (x : α) (l : List α) (f : α → Bool) :
    xorSum (x :: l) f = xor (f x) (xorSum l f) := rfl

/-- The sum over a concatenation is the sum of the two sums. -/
theorem xorSum_append {α : Type} (l l' : List α) (f : α → Bool) :
    xorSum (l ++ l') f = xor (xorSum l f) (xorSum l' f) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

/-- The sum of a pointwise sum is the sum of the two sums. -/
theorem xorSum_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorSum l (fun x => xor (f x) (g x)) = xor (xorSum l f) (xorSum l g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [xorSum_cons, ih]
    cases f x <;> cases g x <;> cases xorSum l f <;> cases xorSum l g <;> rfl

/-- A constant factor comes out of the sum. -/
theorem xorSum_and_right {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    xorSum l (fun x => f x && c) = (xorSum l f && c) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [xorSum_cons, ih]
    cases f x <;> cases c <;> cases xorSum l f <;> rfl

/-- Two functions that agree on the list have the same sum. -/
theorem xorSum_congr {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    xorSum l f = xorSum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [xorSum_cons, xorSum_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A function that is `false` on the list has sum `false`. -/
theorem xorSum_eq_false {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) :
    xorSum l f = false := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [xorSum_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- Two sums exchange. -/
theorem xorSum_comm {α β : Type} (l : List α) (l' : List β) (h : α → β → Bool) :
    xorSum l (fun x => xorSum l' (fun y => h x y)) =
      xorSum l' (fun y => xorSum l (fun x => h x y)) := by
  induction l with
  | nil => exact (xorSum_eq_false l' _ fun _ _ => rfl).symm
  | cons x l ih => simp only [xorSum_cons, ih, xorSum_xor]

/-- A sum over `range n` against the indicator of one index below `n` selects that index. -/
theorem xorSum_range_select (n p : Nat) (hp : p < n) (g : Nat → Bool) :
    xorSum (List.range n) (fun j => decide (j = p) && g j) = g p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, xorSum_append, xorSum_cons, xorSum_nil, Bool.xor_false]
    by_cases h : p = n
    · subst h
      rw [xorSum_eq_false _ _ fun j hj => by
        have := List.mem_range.mp hj
        simp [Nat.ne_of_lt this]]
      simp
    · rw [ih (by omega)]
      have : decide (n = p) = false := decide_eq_false (fun e => h e.symm)
      simp [this]

/-- The parity of a count is the GF(2) sum. -/
theorem decide_countP_odd {α : Type} (l : List α) (f : α → Bool) :
    decide (l.countP f % 2 = 1) = xorSum l f := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [xorSum_cons, ← ih, List.countP_cons]
    rcases Nat.mod_two_eq_zero_or_one (l.countP f) with h | h <;> cases f x <;>
      simp [h, Nat.add_mod]

/-- The inner product of two vectors read off one list is a GF(2) sum over that list. -/
theorem dotBit_map {α : Type} (l : List α) (f g : α → Bool) :
    dotBit (l.map f) (l.map g) = xorSum l (fun x => f x && g x) := by
  rw [dotBit, List.zip_map', List.countP_map, ← decide_countP_odd]
  rfl

/-- The inner product of two concatenations whose first parts have equal length is the sum of the
inner products of the parts. -/
theorem dotBit_append (a b c d : BoolVec) (h : a.length = c.length) :
    dotBit (a ++ b) (c ++ d) = xor (dotBit a c) (dotBit b d) := by
  simp only [dotBit, List.zip_append h, List.countP_append]
  rcases Nat.mod_two_eq_zero_or_one ((a.zip c).countP fun p => p.1 && p.2) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one ((b.zip d).countP fun p => p.1 && p.2) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

/-! ## §2. Matrices tabulated from an entry function -/

/-- The `n × n` matrix with entry `f i j`. -/
def tabulate (n : Nat) (f : Nat → Nat → Bool) : BoolMat :=
  (List.range n).map fun i => (List.range n).map (f i)

/-- A block list over `range l` of maps over `range m` is one map over `range (l * m)`. -/
theorem flatMap_range_map {β : Type} (l m : Nat) (f : Nat → Nat → β) :
    (List.range l).flatMap (fun a => (List.range m).map (f a)) =
      (List.range (l * m)).map (fun i => f (i / m) (i % m)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.map_map]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.map_congr_left fun b hb => ?_
    have hb' := List.mem_range.mp hb
    have hm : 0 < m := by omega
    simp only [Function.comp_apply]
    rw [Nat.add_comm (l * m) b, Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb', Nat.zero_add]

/-- `getD` of a mapped range at an index below its length. -/
theorem getD_map_range {α : Type _} (n i : Nat) (f : Nat → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The transpose of a table is the table of the swapped entry function. -/
theorem transpose_tabulate (n : Nat) (f : Nat → Nat → Bool) :
    transpose (tabulate n f) n = tabulate n (fun j i => f i j) := by
  simp only [transpose, tabulate, List.map_map, Function.comp_def]
  refine List.map_congr_left fun j hj => List.map_congr_left fun i _ => ?_
  exact getD_map_range n j (f i) false (List.mem_range.mp hj)

/-- Row `i` of the horizontal concatenation of two tables is row `i` of the first followed by
row `i` of the second. -/
theorem hcat_tabulate (n : Nat) (f g : Nat → Nat → Bool) :
    hcat (tabulate n f) (tabulate n g) =
      (List.range n).map (fun i => (List.range n).map (f i) ++ (List.range n).map (g i)) := by
  simp only [hcat, tabulate, List.zipWith_map, List.zipWith_self]

end FormalRV.Framework.LDPC
