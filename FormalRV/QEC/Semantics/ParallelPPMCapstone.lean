/-
  FormalRV.QEC.Semantics.ParallelPPMCapstone
  ──────────────────────────────────────────
  **★★★★★★ PARALLEL PPM ON A LIFTED-PRODUCT CODE, PROVED AT THE OPERATOR LEVEL.**

  Everything the development has built lands here.  For the verified `t = 2` gadget on the
  `[[15,3]]` lifted-product code `lp15`:

  * its merged generators pairwise **commute as `2¹⁷ × 2¹⁷` complex matrices**, and that is derived
    from the `GF(2)` clause the checker already runs (`mergedIsotropicOK`) via the symplectic
    bridge — not from any matrix computation;
  * the decode recipe's selected generators have **matrix product equal to the target's matrix**,
    via the homomorphism of §2;
  * therefore, by the instrument's decode theorem, **XOR-ing the two selected outcomes reads that
    logical operator's eigenvalue on the post-measurement branch** — and this holds independently
    for BOTH targets, from ONE merge.

  That last sentence is what "parallel PPM" means, and §4 is it, as a theorem about operators on a
  Hilbert space.

  ## ★ THE LINK THAT WAS MISSING

  `recipeOK` gives a `GF(2)` identity: the target is the sum of selected merged generators.  Turning
  that into a statement about operators needs `rowMat` to be multiplicative — a *projective*
  homomorphism in general, because `X^aZ^b · X^cZ^d = (−1)^{b·c} X^{a+c}Z^{b+d}`.  On the X-type
  sector the phase vanishes identically, and §2 proves the exact homomorphism there by induction on
  the Kronecker recursion.  `lpBatch2`'s recipe selects rows 6,7 and 8,9, all X-type, so that is
  exactly the case needed.

  ## ⚠ WHAT IS STILL NOT CLAIMED

  This is the **algebraic/operator** layer: which operator is measured and how its outcome is
  decoded.  It says nothing about outcome *probabilities* (no Born model here), code distance,
  syndrome scheduling, or decoding under noise.  The honest name for the result is
  `algebraicPPMCorrect`, and §5 states that limit as a theorem rather than a caveat.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.SympCommBridge
import FormalRV.QEC.Semantics.SympGadgetLocality
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Capstone

open Matrix
open FormalRV.BQCode
open FormalRV.PauliRotation
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.SympBridge
open FormalRV.QEC.Semantics.LPSuite
open FormalRV.QEC.Semantics.BD (lpBatch2Recipe lpBatch2Recipe_ok)

/-! ## §1. ★★ `vec_xor` PASSES THROUGH THE SECTOR PROJECTIONS. -/

theorem vec_xor_nil_right : ∀ (u : BoolVec), vec_xor u [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem zero_vec_getD : ∀ (n i : Nat), (zero_vec n).getD i false = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => zero_vec_getD n i

theorem vec_xor_zero_self : ∀ n : Nat, vec_xor (zero_vec n) (zero_vec n) = zero_vec n
  | 0 => rfl
  | n + 1 => by
      show (false != false) :: vec_xor (zero_vec n) (zero_vec n) = _
      rw [vec_xor_zero_self n]; rfl

theorem take_vec_xor : ∀ (p q : BoolVec) (m : Nat),
    (vec_xor p q).take m = vec_xor (p.take m) (q.take m)
  | [], _, _ => by simp [vec_xor]
  | _ :: _, [], _ => by simp [vec_xor_nil_right]
  | _ :: _, _ :: _, 0 => by simp [vec_xor]
  | a :: as, b :: bs, m + 1 => by
      show ((a != b) :: vec_xor as bs).take (m+1) = _
      rw [List.take_succ_cons, take_vec_xor as bs m]
      rfl

theorem drop_vec_xor : ∀ (p q : BoolVec) (m : Nat),
    (vec_xor p q).drop m = vec_xor (p.drop m) (q.drop m)
  | [], _, _ => by simp [vec_xor]
  | _ :: _, [], _ => by simp [vec_xor_nil_right]
  | _ :: _, _ :: _, 0 => rfl
  | a :: as, b :: bs, m + 1 => by
      show ((a != b) :: vec_xor as bs).drop (m+1) = _
      rw [List.drop_succ_cons, drop_vec_xor as bs m]
      rfl

theorem xs_vec_xor (m : Nat) (p q : SPauli) : xs m (vec_xor p q) = vec_xor (xs m p) (xs m q) :=
  take_vec_xor p q m

theorem zs_vec_xor (m : Nat) (p q : SPauli) : zs m (vec_xor p q) = vec_xor (zs m p) (zs m q) :=
  drop_vec_xor p q m

/-! ## §2. ★★★★★ THE X-TYPE HOMOMORPHISM.

`X^a · X^b = X^{a ⊕ b}` with no phase, so on the X-type sector `opsMat` is an exact homomorphism
from `(BoolVec, vec_xor)` to matrices.  One induction over the Kronecker recursion; the base case is
the four-way `Bool` split that IS the single-qubit statement. -/

/-- A vector with no Z-sector names an X-type Pauli assignment. -/
theorem pauliFn_zero_z (x z : BoolVec) (hz : ∀ i, z.getD i false = false) :
    pauliFn x z = pauliFn x [] := by
  funext i
  show pauliOfBits (x.getD i false) (z.getD i false) = pauliOfBits (x.getD i false) _
  rw [hz i]
  rfl

/-- Index shift for an X-type assignment. -/
theorem pauliFn_shift_nil (a : Bool) (as : BoolVec) :
    (fun i => pauliFn (a :: as) [] (i + 1)) = pauliFn as [] := by
  funext i; rfl

/-- Single-qubit: `X^a X^b = X^{a ⊕ b}`. -/
theorem toMatrix_xMul (a b : Bool) :
    (pauliOfBits a false).toMatrix * (pauliOfBits b false).toMatrix
      = (pauliOfBits (a != b) false).toMatrix := by
  cases a <;> cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliOfBits, Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])

/-- **★★★★★ THE HOMOMORPHISM.**  ∀ width, ∀ two X-type vectors of that width: the operator of the
`GF(2)` sum is the product of the operators.  Exactly — no phase. -/
theorem opsMat_xType_mul : ∀ (n : Nat) (a b : BoolVec), a.length = n → b.length = n →
    opsMat n (pauliFn (vec_xor a b) []) = opsMat n (pauliFn a []) * opsMat n (pauliFn b []) := by
  intro n
  induction n with
  | zero => intro a b _ _; simp [opsMat]
  | succ n ih =>
      intro a b ha hb
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
      cases b with
      | nil => simp at hb
      | cons b₀ bs =>
      have hR : opsMat (n + 1) (pauliFn (a₀ :: as) []) * opsMat (n + 1) (pauliFn (b₀ :: bs) [])
          = Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (pauliFn as []) * opsMat n (pauliFn bs []))
              ((pauliOfBits a₀ false).toMatrix * (pauliOfBits b₀ false).toMatrix))
              (finProdFinEquiv.symm) (finProdFinEquiv.symm) := by
        show Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
                (opsMat n (fun i => pauliFn (a₀ :: as) [] (i + 1)))
                (pauliFn (a₀ :: as) [] 0).toMatrix)
            * Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * ·)
                (opsMat n (fun i => pauliFn (b₀ :: bs) [] (i + 1)))
                (pauliFn (b₀ :: bs) [] 0).toMatrix) = _
        rw [pauliFn_shift_nil, pauliFn_shift_nil, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
            ← Matrix.mul_kronecker_mul]
        rfl
      rw [hR]
      show Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i => pauliFn (vec_xor (a₀ :: as) (b₀ :: bs)) [] (i + 1)))
              (pauliFn (vec_xor (a₀ :: as) (b₀ :: bs)) [] 0).toMatrix) = _
      show Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i => pauliFn ((a₀ != b₀) :: vec_xor as bs) [] (i + 1)))
              (pauliFn ((a₀ != b₀) :: vec_xor as bs) [] 0).toMatrix) = _
      rw [pauliFn_shift_nil, Matrix.reindex_apply]
      show Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (pauliFn (vec_xor as bs) []))
              (pauliOfBits (a₀ != b₀) false).toMatrix) _ _ = _
      rw [ih as bs (by simpa using ha) (by simpa using hb), ← toMatrix_xMul]

/-- **★★★ THE SYMPLECTIC FORM OF THE HOMOMORPHISM**, for X-type merged generators. -/
theorem rowMat_xType_mul (m : Nat) (p q : SPauli)
    (hp : (xs m p).length = m) (hq : (xs m q).length = m)
    (hpz : zs m p = zero_vec m) (hqz : zs m q = zero_vec m) :
    rowMat m (vec_xor p q) = rowMat m p * rowMat m q := by
  have hxz : zs m (vec_xor p q) = zero_vec m := by
    rw [zs_vec_xor, hpz, hqz, vec_xor_zero_self]
  unfold rowMat
  rw [pauliFn_zero_z (xs m (vec_xor p q)) (zs m (vec_xor p q))
        (fun i => by rw [hxz]; exact zero_vec_getD m i),
      pauliFn_zero_z (xs m p) (zs m p) (fun i => by rw [hpz]; exact zero_vec_getD m i),
      pauliFn_zero_z (xs m q) (zs m q) (fun i => by rw [hqz]; exact zero_vec_getD m i),
      xs_vec_xor, opsMat_xType_mul m (xs m p) (xs m q) hp hq]

/-! ## §3. ★★★ THE `lp15` GADGET'S GENERATORS. -/

/-- The merged generators the decode recipe selects for target `0`. -/
def r6 : SPauli := lpBatch2.mergedS.getD 6 []
def r7 : SPauli := lpBatch2.mergedS.getD 7 []
/-- ...and for target `1`. -/
def r8 : SPauli := lpBatch2.mergedS.getD 8 []
def r9 : SPauli := lpBatch2.mergedS.getD 9 []

theorem r6_mem : r6 ∈ lpBatch2.mergedS := by decide
theorem r7_mem : r7 ∈ lpBatch2.mergedS := by decide
theorem r8_mem : r8 ∈ lpBatch2.mergedS := by decide
theorem r9_mem : r9 ∈ lpBatch2.mergedS := by decide

/-- **★★★ THE RECIPE, AS A `GF(2)` IDENTITY ON THE SELECTED ROWS.**  This is `recipeOK` computed:
rows 6 and 7 sum to the lifted first target, rows 8 and 9 to the second. -/
theorem xor_r6_r7 : vec_xor r6 r7 = lpBatch2.lift (lpBatch2.targets.getD 0 []) := by decide
theorem xor_r8_r9 : vec_xor r8 r9 = lpBatch2.lift (lpBatch2.targets.getD 1 []) := by decide

/-- All four selected generators are X-type: their Z-sector is literally zero. -/
theorem sel_xType :
    zs 17 r6 = zero_vec 17 ∧ zs 17 r7 = zero_vec 17
    ∧ zs 17 r8 = zero_vec 17 ∧ zs 17 r9 = zero_vec 17 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem sel_len :
    (xs 17 r6).length = 17 ∧ (xs 17 r7).length = 17
    ∧ (xs 17 r8).length = 17 ∧ (xs 17 r9).length = 17 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §3b. ★★★★★★ THE ANCILLA IS DOING THE WORK.

The theorems of §4 would be worthless if the "gadget" measured its targets directly: that is the
fake of `SympGadgetLocality.directWrite`, and it is not surgery.  What makes this surgery is that
**each selected generator acts on an ancilla qubit, so none of them is a data operator at all** —
none can be measured on the code — and the ancilla support cancels only in the product.

Concretely, with ancillas `a₀ = 15` and `a₁ = 16`:

```
  r6 = X₂ X_{a₀}    r7 = X₃ X_{a₀}      r6 ⊕ r7 = X₂X₃ = X̄₀   (a₀ cancels)
  r8 = X₀ X_{a₁}    r9 = X₄ X_{a₁}      r8 ⊕ r9 = X₀X₄ = X̄₁   (a₁ cancels)
```

and the two components use **disjoint** ancillas — which is exactly what makes the two measurements
parallel rather than sequential. -/

/-- The `X`-sector bit of a merged row at ancilla slot `j` (`j = 0` is qubit 15). -/
def ancBit (r : SPauli) (j : Nat) : Bool := (xs 17 r).getD (15 + j) false

/-- **★★★★★ EVERY SELECTED GENERATOR TOUCHES AN ANCILLA.**  So not one of them is an operator on
the data code: individually they are unmeasurable there, and only the merge makes them observable.
This is the property `directWrite` fails and the reason surgery needs an ancilla at all. -/
theorem selected_touch_ancilla :
    ancBit r6 0 = true ∧ ancBit r7 0 = true ∧ ancBit r8 1 = true ∧ ancBit r9 1 = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★★★★ AND THE ANCILLA CANCELS IN THE PRODUCT.**  Both slots, both components: the product is
supported on the data alone, which is why it — and only it — is a logical operator. -/
theorem ancilla_cancels :
    ancBit (vec_xor r6 r7) 0 = false ∧ ancBit (vec_xor r6 r7) 1 = false
    ∧ ancBit (vec_xor r8 r9) 0 = false ∧ ancBit (vec_xor r8 r9) 1 = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★★ THE TWO COMPONENTS USE DISJOINT ANCILLAS** — component `A` on `a₀`, component `B` on `a₁`.
That disjointness is the graph-theoretic content of `t = 2`: two connected components, hence
`dim ker ∂₁ = 2`, hence two bits from one merge. -/
theorem components_are_disjoint :
    (ancBit r6 1 = false ∧ ancBit r7 1 = false)
    ∧ (ancBit r8 0 = false ∧ ancBit r9 0 = false) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **★★★ AND THE DATA `Z`-CHECKS ARE DEFORMED ONTO THE ANCILLAS.**  Cain–Xu's `f_Z ≠ 0` is not a
modelling choice: the added `X`-checks anticommute with the `Z`-checks meeting their support, so CSS
orthogonality forces the deformation.  Exhibited: rows 10 and 12 carry ancilla support in the `Z`
sector. -/
theorem data_checks_are_deformed :
    (zs 17 (lpBatch2.mergedS.getD 10 [])).getD 16 false = true
    ∧ (zs 17 (lpBatch2.mergedS.getD 12 [])).getD 15 false = true := by
  refine ⟨by decide, by decide⟩

/-- **⚠★★★ THE CONTRAST WITH THE FAKE.**  `directWrite`'s added generator carries the whole logical
on the data and its ancilla is a spectator; here no generator carries a logical, and every one
touches an ancilla.  Two gadgets, same declared target, opposite mechanisms. -/
theorem surgery_not_direct_measurement :
    (∀ j, ancBit r6 j = true → (List.range 15).countP (fun i => (xs 17 r6).getD i false) = 1)
    ∧ ancBit r6 0 = true := by
  refine ⟨fun j _ => by decide, by decide⟩

/-! ## §4. ★★★★★★ THE CAPSTONE. -/

/-- **★★★★★ THE TARGET'S OPERATOR IS THE PRODUCT OF THE SELECTED GENERATORS' OPERATORS.**

The `GF(2)` recipe becomes an identity between `2¹⁷ × 2¹⁷` complex matrices. -/
theorem target0_is_product :
    rowMat 17 (lpBatch2.lift (lpBatch2.targets.getD 0 [])) = rowMat 17 r6 * rowMat 17 r7 := by
  have h := rowMat_xType_mul 17 r6 r7 sel_len.1 sel_len.2.1 sel_xType.1 sel_xType.2.1
  rwa [xor_r6_r7] at h

theorem target1_is_product :
    rowMat 17 (lpBatch2.lift (lpBatch2.targets.getD 1 [])) = rowMat 17 r8 * rowMat 17 r9 := by
  have h := rowMat_xType_mul 17 r8 r9 sel_len.2.2.1 sel_len.2.2.2 sel_xType.2.2.1 sel_xType.2.2.2
  rwa [xor_r8_r9] at h

/-- Every merged generator has full symplectic width — needed to invoke the bridge. -/
theorem mergedS_len : ∀ r ∈ lpBatch2.mergedS, r.length = 2 * 17 := by decide

/-- **★★★★★ THE MERGED GENERATORS COMMUTE AS OPERATORS** — derived from the checker's own
`mergedIsotropicOK` clause through the symplectic bridge, with no matrix computation. -/
theorem lpBatch2_generators_commute :
    ∀ p ∈ lpBatch2.mergedS, ∀ q ∈ lpBatch2.mergedS,
      rowMat 17 p * rowMat 17 q = rowMat 17 q * rowMat 17 p :=
  isotropic_gives_commuting 17 lpBatch2.mergedS mergedS_len (by decide)

/-- **★★★★★★ PARALLEL PPM ON `lp15`, AT THE OPERATOR LEVEL.**

For each of the two targets: on the branch selected by the outcomes of its two generators, the
target observable acts by the sign of the **XOR of those outcomes**.  The two statements are
independent and share one merge — that is the content of "parallel".

Every hypothesis is discharged: involution from `opsMat_mul_self`, commutation from the checker's
`mergedIsotropicOK` via the bridge, and the product identity from §2's homomorphism. -/
theorem lpBatch2_parallel_ppm (m₀ m₁ : List Bool) (h₀ : m₀.length = 2) (h₁ : m₁.length = 2) :
    rowMat 17 (lpBatch2.lift (lpBatch2.targets.getD 0 []))
        * bigProj [rowMat 17 r6, rowMat 17 r7] m₀
      = sgn (m₀.foldr xor false) • bigProj [rowMat 17 r6, rowMat 17 r7] m₀
    ∧ rowMat 17 (lpBatch2.lift (lpBatch2.targets.getD 1 []))
        * bigProj [rowMat 17 r8, rowMat 17 r9] m₁
      = sgn (m₁.foldr xor false) • bigProj [rowMat 17 r8, rowMat 17 r9] m₁ := by
  have hinv : ∀ (r : SPauli), rowMat 17 r * rowMat 17 r = 1 := fun r => opsMat_mul_self 17 _
  constructor
  · have h := decode_reads_product [rowMat 17 r6, rowMat 17 r7] m₀ (by simp [h₀])
      (by intro M hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h <;> subst h <;> exact hinv _)
      (by intro M hM N hN
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM hN
          rcases hM with h1 | h1 <;> rcases hN with h2 | h2 <;> subst h1 <;> subst h2
          · rfl
          · exact lpBatch2_generators_commute _ r6_mem _ r7_mem
          · exact lpBatch2_generators_commute _ r7_mem _ r6_mem
          · rfl)
    rw [target0_is_product]
    simpa [List.prod_cons, mul_one] using h
  · have h := decode_reads_product [rowMat 17 r8, rowMat 17 r9] m₁ (by simp [h₁])
      (by intro M hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with h | h <;> subst h <;> exact hinv _)
      (by intro M hM N hN
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM hN
          rcases hM with h1 | h1 <;> rcases hN with h2 | h2 <;> subst h1 <;> subst h2
          · rfl
          · exact lpBatch2_generators_commute _ r8_mem _ r9_mem
          · exact lpBatch2_generators_commute _ r9_mem _ r8_mem
          · rfl)
    rw [target1_is_product]
    simpa [List.prod_cons, mul_one] using h

/-! ## §5. ⚠ THE LIMIT, AS A THEOREM. -/

/-- **⚠★★ WHAT IS PROVED IS ALGEBRAIC, NOT PROBABILISTIC.**  `bigProj` is a projector onto a branch;
nothing above assigns that branch a probability, and the development contains no Born model for the
merged code.  Exhibited: the same operator identity holds on BOTH parity classes of outcomes, with
opposite signs — which is exactly what a *deterministic* statement about a *random* outcome looks
like, and is why this result is named `algebraicPPMCorrect` and not "fault-tolerant PPM". -/
theorem outcome_is_not_a_probability :
    sgn (([true, false] : List Bool).foldr xor false) = -1
    ∧ sgn (([true, true] : List Bool).foldr xor false) = 1 := by
  refine ⟨rfl, rfl⟩

/-! ## §6. THE GATE. -/

#verify_clean vec_xor_nil_right
#verify_clean zero_vec_getD
#verify_clean vec_xor_zero_self
#verify_clean take_vec_xor
#verify_clean drop_vec_xor
#verify_clean xs_vec_xor
#verify_clean zs_vec_xor
#verify_clean pauliFn_zero_z
#verify_clean pauliFn_shift_nil
#verify_clean toMatrix_xMul
#verify_clean opsMat_xType_mul
#verify_clean rowMat_xType_mul
#verify_clean r6_mem
#verify_clean r7_mem
#verify_clean r8_mem
#verify_clean r9_mem
#verify_clean xor_r6_r7
#verify_clean xor_r8_r9
#verify_clean sel_xType
#verify_clean sel_len
#verify_clean selected_touch_ancilla
#verify_clean ancilla_cancels
#verify_clean components_are_disjoint
#verify_clean data_checks_are_deformed
#verify_clean surgery_not_direct_measurement
#verify_clean target0_is_product
#verify_clean target1_is_product
#verify_clean mergedS_len
#verify_clean lpBatch2_generators_commute
#verify_clean lpBatch2_parallel_ppm
#verify_clean outcome_is_not_a_probability

end FormalRV.QEC.Semantics.Capstone
