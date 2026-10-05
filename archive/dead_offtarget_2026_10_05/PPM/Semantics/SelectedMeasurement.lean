/-
  FormalRV.PPM.Semantics.SelectedMeasurement
  ───────────────────────────────────────────
  The RECORD-SELECTED Pauli product of the `.qppm` / `.qec` layers, stated over the ground PPM
  syntax and executor.  In `.qppm` it is written `measure X q[a] Z q[b]^m[k] -> m[j]`, in `.qec`
  `X[F[b][l]] Z[F[b'][l']]^c[lo,hi)`: a factor with a selector is part of the measured product
  exactly when the selector's recorded parity is 1.  Design and prior art:
  `docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md` (addition A).

  ★ ADDITIVE.  No existing type, constructor, evaluator or theorem changes.  The meaning is the
  ground executor's own `measure` of the selected product (`stepSelected`), and §2–§3 prove that
  it IS the ground layer's existing selective-destruction primitives:
    • one selector group   = `measureSel`  (the auto-corrected π/8 injection reads `X`/`Y`);
    • two selector groups  = `measureSel2` (the twisted CCZ-state readouts).
  §4 states the joint-measurement batch (`mergebatch`, addition B) facts the lowering relies on:
  each product's helper, check and outcome slices are disjoint and lie inside the declared bands,
  and R2's offset rule places the products' data ladders one after another.
-/
import FormalRV.PPM.Semantics.ProgramSemantics

namespace FormalRV.PPM.Prog

/-! ## §1. Syntax and the selected product. -/

/-- A factor of a record-selected product: always present (`sel = none`), or present exactly
when the XOR-parity of the listed outcome slots is 1. -/
structure SelFactor where
  factor : PFactor
  sel    : Option (List CVar)
  deriving Repr, DecidableEq

/-- Is the factor part of the measured product under the outcome trace `outs`? -/
def SelFactor.present (outs : List Bool) (f : SelFactor) : Bool :=
  match f.sel with
  | none => true
  | some par => xorParity outs par

/-- The measured product: the present factors, in their written order. -/
def selectedProduct (outs : List Bool) (fs : List SelFactor) : PauliProduct :=
  (fs.filter (SelFactor.present outs)).map SelFactor.factor

/-- One selected measurement: the ground `measure` of the product selected by the outcomes
recorded so far. -/
def stepSelected (n : Nat) (outcome : Bool) (st : ExecState) (dst : CVar)
    (fs : List SelFactor) : ExecState :=
  stepStmt n outcome st (.measure dst (selectedProduct st.outs fs))

/-- Is the factor unselected, or selected by one of the listed groups? -/
def SelFactor.inGroups (groups : List (List CVar)) (f : SelFactor) : Bool :=
  match f.sel with
  | none => true
  | some par => decide (par ∈ groups)

/-- The product measured when exactly the listed selector groups read 1. -/
def selectedBy (groups : List (List CVar)) (fs : List SelFactor) : PauliProduct :=
  (fs.filter (SelFactor.inGroups groups)).map SelFactor.factor

/-! ## §2. One selector group is `measureSel`. -/

theorem selectedProduct_one (outs : List Bool) (par : List CVar) (fs : List SelFactor)
    (h : ∀ f ∈ fs, f.sel = none ∨ f.sel = some par) :
    selectedProduct outs fs =
      if xorParity outs par then selectedBy [par] fs else selectedBy [] fs := by
  unfold selectedProduct selectedBy
  cases h1 : xorParity outs par <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;> apply List.filter_congr <;> intro f hf <;>
    rcases h f hf with h0 | h0 <;> simp [SelFactor.present, SelFactor.inGroups, h0, h1]

/-- A product whose selected factors share one selector steps exactly as the ground
selective-destruction measurement `measureSel` of its two branch products. -/
theorem stepSelected_eq_measureSel (n : Nat) (outcome : Bool) (st : ExecState) (dst : CVar)
    (par : List CVar) (fs : List SelFactor) (h : ∀ f ∈ fs, f.sel = none ∨ f.sel = some par) :
    stepSelected n outcome st dst fs =
      stepStmt n outcome st (.measureSel par dst (selectedBy [par] fs) (selectedBy [] fs)) := by
  unfold stepSelected
  rw [selectedProduct_one st.outs par fs h]
  rfl

/-! ## §3. Two selector groups are `measureSel2`. -/

theorem selectedProduct_two (outs : List Bool) (par1 par2 : List CVar) (fs : List SelFactor)
    (hne : par1 ≠ par2)
    (h : ∀ f ∈ fs, f.sel = none ∨ f.sel = some par1 ∨ f.sel = some par2) :
    selectedProduct outs fs =
      if xorParity outs par1 then
        (if xorParity outs par2 then selectedBy [par1, par2] fs else selectedBy [par1] fs)
      else (if xorParity outs par2 then selectedBy [par2] fs else selectedBy [] fs) := by
  unfold selectedProduct selectedBy
  cases h1 : xorParity outs par1 <;> cases h2 : xorParity outs par2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;> apply List.filter_congr <;> intro f hf <;>
    rcases h f hf with h0 | h0 | h0 <;>
    simp [SelFactor.present, SelFactor.inGroups, h0, h1, h2, hne, Ne.symm hne]

/-- A product with two distinct selectors steps exactly as the ground four-way selective
measurement `measureSel2`; `P_{s₁s₂}` is the product measured when the selectors read
`(s₁, s₂)`.  The twisted CCZ readouts `X_x Z_y^{m_c} Z_z^{m_b}` are this case. -/
theorem stepSelected_eq_measureSel2 (n : Nat) (outcome : Bool) (st : ExecState) (dst : CVar)
    (par1 par2 : List CVar) (fs : List SelFactor) (hne : par1 ≠ par2)
    (h : ∀ f ∈ fs, f.sel = none ∨ f.sel = some par1 ∨ f.sel = some par2) :
    stepSelected n outcome st dst fs =
      stepStmt n outcome st (.measureSel2 par1 par2 dst (selectedBy [] fs)
        (selectedBy [par2] fs) (selectedBy [par1] fs) (selectedBy [par1, par2] fs)) := by
  unfold stepSelected
  rw [selectedProduct_two st.outs par1 par2 fs hne h]
  rfl

/-! ## §4. The joint-measurement batch. -/

/-- Slice `i` of a batch band of `t` slices of width `w` starting at `base`, as a half-open
range: product `i` of `mergebatch … with ancilla[h, h+t) checks ancilla[k, k+t·w) -> c[o, o+t·w)`
owns helper slice `batchSlice h 1 i`, checks `batchSlice k w i` and outcomes `batchSlice o w i`,
with `w = 2 · rounds`. -/
def batchSlice (base w i : Nat) : Nat × Nat := (base + i * w, base + (i + 1) * w)

/-- Two products' slices are disjoint. -/
theorem batchSlice_disjoint {base w i j : Nat} (hij : i ≠ j) :
    (batchSlice base w i).2 ≤ (batchSlice base w j).1 ∨
      (batchSlice base w j).2 ≤ (batchSlice base w i).1 := by
  unfold batchSlice
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_right w hlt) base)
  · exact Or.inr (Nat.add_le_add_left (Nat.mul_le_mul_right w hlt) base)

/-- Every product's slice lies inside the declared band. -/
theorem batchSlice_within {base w i t : Nat} (hi : i < t) :
    base ≤ (batchSlice base w i).1 ∧ (batchSlice base w i).2 ≤ base + t * w := by
  unfold batchSlice
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right w hi) base⟩

/-- R2's placement of the products' data ladders in one round of a batch.  Product `i`'s
ladder occupies `[lsᵢ, leᵢ)` of its own round; its round is shifted by `offᵢ`, with
`off₀ = 0` and `offᵢ = offᵢ₋₁ + (leᵢ₋₁ ∸ lsᵢ)`.  Returns each product's shifted window. -/
def batchLadders (off : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (ls, le) :: rest => (off + ls, off + le) :: batchLadders (off + (le - nextStart rest)) rest
where
  /-- The next product's ladder start, `0` after the last product. -/
  nextStart : List (Nat × Nat) → Nat
    | [] => 0
    | (ls, _) :: _ => ls

/-- Consecutive windows do not overlap: each ends before the next begins. -/
def LaddersOrdered : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.2 ≤ b.1 ∧ LaddersOrdered (b :: rest)

/-- The products of a batch never touch data at the same time: under R2's offsets each data
ladder starts no earlier than the previous one ends. -/
theorem batchLadders_ordered : ∀ (off : Nat) (ps : List (Nat × Nat)),
    LaddersOrdered (batchLadders off ps)
  | _, [] => trivial
  | _, [_] => trivial
  | off, (ls, le) :: (ls', le') :: rest => by
      have ih := batchLadders_ordered (off + (le - ls')) ((ls', le') :: rest)
      simp only [batchLadders, batchLadders.nextStart, LaddersOrdered] at ih ⊢
      exact ⟨by omega, ih⟩

end FormalRV.PPM.Prog
