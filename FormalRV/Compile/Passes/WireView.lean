import FormalRV.Compile.Execution.CanonicalSourceExecution
import FormalRV.Compile.Register.CanonicalPreparationChart

/-!
# Wirings: the source register as a view of an extended register

A source program's logical register holds data wires and source ancilla ports.  The compiled
program is in SSA form for ancillas: each preparation of a port defines a fresh logical-ancilla
block, and a block is never redefined (preparing and reusing physical ancillas is the VM's job). A
block whose port has been prepared again is a dead value, which may still be entangled with the
data.  The simulation therefore relates the source state to an extended logical state — data wires
and every logical-ancilla block — through a **wiring**: which source wire each live extended wire
carries.

* `Wiring.view`: trace out the dead extended wires, read each live one at the source wire it
  carries, and put `|0⟩` on every source wire none carries.
* `Wiring.lifts_product`: a Pauli word on live wires passes through the view, on both sides,
  as the source word (`Lifts`, closed under sums, products, scalars and adjoints).
* `Wiring.view_prep`: preparing a resource state on fresh extended wires, then rebinding the
  port to them (`Wiring.rebind`, which kills the port's old carriers), is the source
  preparation of the view.  The proof decomposes the preparation into single-wire resets and an
  insertion (`prepW`); `Wiring.reset0_view` is the one entrywise fact: resetting a source wire
  is viewing without its carrier.
* `carrier_channel`: the canonical source preparation (`CanonicalPreparation.carrier`) is
  `prepW` on its contiguous port.

Basis labels are bit functions (`bits`), wire `w` the `w`-th least significant digit, as in
`opsMat` (`opsMat_bits`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.WireView

open Matrix
open FormalRV.PauliRotation (opsMat)

/-! ## §1. Basis labels as bit functions -/

/-- Basis labels of `n` qubits: wire `w` is digit `w`, least significant first. -/
abbrev Bits (n : Nat) := Fin n → Fin 2

def bits {n : Nat} : Fin (2 ^ n) ≃ Bits n := finFunctionFinEquiv.symm

theorem bits_symm_val {n : Nat} (x : Bits n) : ((bits.symm x : Fin (2 ^ n)) : Nat) =
    ∑ i, (x i : Nat) * 2 ^ (i : Nat) := by
  simp [bits]

theorem bits_symm_succ {n : Nat} (x : Bits (n + 1)) :
    (bits.symm x : Fin (2 ^ (n + 1))) = finProdFinEquiv (bits.symm (Fin.tail x), x 0) := by
  apply Fin.ext
  rw [bits_symm_val, Fin.sum_univ_succ]
  show _ = (x 0 : Nat) + 2 * ((bits.symm (Fin.tail x) : Fin (2 ^ n)) : Nat)
  rw [bits_symm_val, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Entries of a Pauli string**: the product of its single-wire entries. -/
theorem opsMat_bits : ∀ (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) (x y : Bits n),
    opsMat n f (bits.symm x) (bits.symm y) = ∏ i : Fin n, (f i).toMatrix (x i) (y i)
  | 0, f, x, y => by
      have hx := (bits.symm x).isLt
      have hy := (bits.symm y).isLt
      have : (bits.symm x : Fin (2 ^ 0)) = bits.symm y := Fin.ext (by simp at hx hy; omega)
      rw [this]
      simp [opsMat]
  | n + 1, f, x, y => by
      rw [bits_symm_succ x, bits_symm_succ y, Fin.prod_univ_succ]
      simp only [opsMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
      rw [opsMat_bits n (fun i ↦ f (i + 1)) (Fin.tail x) (Fin.tail y)]
      simp only [Fin.tail, Fin.val_succ, Fin.val_zero]
      ring

/-! ## §2. Single-wire operators -/

/-- `U` on wire `w`, the identity elsewhere. -/
def wireOp (n : Nat) (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j ↦ if ∀ v, v ≠ w → bits i v = bits j v then U (bits i w) (bits j w) else 0

theorem pauliI_apply (a b : Fin 2) :
    FormalRV.BQCode.Pauli.I.toMatrix a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem opsMat_single (n : Nat) (w : Fin n) (p : FormalRV.BQCode.Pauli) :
    opsMat n (fun i ↦ if i = (w : Nat) then p else .I) = wireOp n w p.toMatrix := by
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j, opsMat_bits]
  simp only [wireOp, Equiv.apply_symm_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  rw [ite_eq_left rfl]
  have hrest : ∏ v ∈ Finset.univ.erase w,
      (if (v : Nat) = (w : Nat) then p else FormalRV.BQCode.Pauli.I).toMatrix (bits i v)
      (bits j v) = ∏ v ∈ Finset.univ.erase w, (if bits i v = bits j v then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hne : (v : Nat) ≠ (w : Nat) := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
    rw [ite_eq_right hne, pauliI_apply]
  rw [hrest, Finset.prod_boole]
  by_cases h : ∀ v, v ≠ w → bits i v = bits j v
  · rw [ite_eq_left h, ite_eq_left (fun v hv ↦ h v (Finset.mem_erase.mp hv).1), mul_one]
  · have h2 : ¬ ∀ v ∈ Finset.univ.erase w, bits i v = bits j v :=
      fun h2 ↦ h (fun v hv ↦ h2 v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩))
    rw [ite_eq_right h, ite_eq_right h2, mul_zero]

/-! ## §3. Summing against a single-wire operator -/

theorem filter_agree {n : Nat} (w : Fin n) (x : Bits n) :
    Finset.univ.filter (fun y : Bits n ↦ ∀ v, v ≠ w → x v = y v) =
      Finset.univ.image (fun c : Fin 2 ↦ Function.update x w c) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    refine ⟨y w, funext fun v ↦ ?_⟩
    by_cases hv : v = w
    · subst hv; simp
    · rw [Function.update_of_ne hv]; exact h v hv
  · rintro ⟨c, rfl⟩ v hv
    rw [Function.update_of_ne hv]

theorem update_injective {n : Nat} (w : Fin n) (x : Bits n) :
    Function.Injective (fun c : Fin 2 ↦ Function.update x w c) := by
  intro a b h
  have := congrFun h w
  simpa using this

theorem sum_wireOp_left {n : Nat} (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Bits n)
    (g : Fin (2 ^ n) → ℂ) :
    ∑ j, wireOp n w U (bits.symm x) j * g j =
      ∑ c : Fin 2, U (x w) c * g (bits.symm (Function.update x w c)) := by
  rw [← bits.symm.sum_comp]
  simp only [wireOp, Equiv.apply_symm_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, filter_agree, Finset.sum_image (fun a _ b _ h ↦ update_injective w x h)]
  simp

theorem sum_wireOp_right {n : Nat} (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Bits n)
    (g : Fin (2 ^ n) → ℂ) :
    ∑ j, g j * wireOp n w U j (bits.symm x) =
      ∑ c : Fin 2, g (bits.symm (Function.update x w c)) * U c (x w) := by
  rw [← bits.symm.sum_comp]
  simp only [wireOp, Equiv.apply_symm_apply, mul_ite, mul_zero]
  have hsymm : ∀ y : Bits n, (∀ v, v ≠ w → y v = x v) ↔ (∀ v, v ≠ w → x v = y v) :=
    fun y ↦ ⟨fun h v hv ↦ (h v hv).symm, fun h v hv ↦ (h v hv).symm⟩
  simp only [hsymm]
  rw [← Finset.sum_filter, filter_agree, Finset.sum_image (fun a _ b _ h ↦ update_injective w x h)]
  simp

/-! ## §4. Wirings and their view -/

/-- Which source wire each extended wire carries, if any. -/
structure Wiring (m m2 : Nat) where
  src : Fin m2 → Option (Fin m)
  inj : ∀ e f w, src e = some w → src f = some w → e = f

variable {m m2 : Nat}

def Wiring.Live (ω : Wiring m m2) (w : Fin m) : Prop := ∃ e, ω.src e = some w

instance (ω : Wiring m m2) : DecidablePred ω.Live := fun _ ↦ Fintype.decidableExistsFintype

/-- A source label and an assignment of the dead extended wires, as an extended label. -/
def Wiring.lift (ω : Wiring m m2) (x : Bits m) (a : Bits m2) : Bits m2 := fun e ↦
  match ω.src e with
  | some w => x w
  | none => a e

/-- An assignment of the dead wires: zero on every live one. -/
def Wiring.DeadOK (ω : Wiring m m2) (a : Bits m2) : Prop := ∀ e, (ω.src e).isSome → a e = 0

instance (ω : Wiring m m2) : DecidablePred ω.DeadOK := fun _ ↦ Fintype.decidableForallFintype

/-- A source label that is zero on every source wire no extended wire carries. -/
def Wiring.ZeroOK (ω : Wiring m m2) (x : Bits m) : Prop := ∀ w, ¬ ω.Live w → x w = 0

instance (ω : Wiring m m2) : DecidablePred ω.ZeroOK := fun _ ↦ Fintype.decidableForallFintype

/-- **The view**: trace out the dead extended wires, read each live one at the source wire it
carries, and put `|0⟩` on every source wire none carries. -/
noncomputable def Wiring.view (ω : Wiring m m2) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  fun i j ↦ if ω.ZeroOK (bits i) ∧ ω.ZeroOK (bits j) then
    ∑ a ∈ Finset.univ.filter ω.DeadOK,
      R (bits.symm (ω.lift (bits i) a)) (bits.symm (ω.lift (bits j) a))
  else 0

theorem Wiring.lift_update (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (x : Bits m) (a : Bits m2) (c : Fin 2) :
    Function.update (ω.lift x a) e c = ω.lift (Function.update x w c) a := by
  funext f
  by_cases h : f = e
  · subst h; simp [Wiring.lift, he]
  · rw [Function.update_of_ne h]
    simp only [Wiring.lift]
    split
    · rename_i v hv
      have : v ≠ w := fun hvw ↦ h (ω.inj f e w (hvw ▸ hv) he)
      rw [Function.update_of_ne this]
    · rfl

theorem Wiring.lift_at (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (x : Bits m) (a : Bits m2) : ω.lift x a e = x w := by
  simp [Wiring.lift, he]

theorem Wiring.zeroOK_update (ω : Wiring m m2) {w : Fin m} (hw : ω.Live w) (x : Bits m)
    (c : Fin 2) : ω.ZeroOK (Function.update x w c) ↔ ω.ZeroOK x := by
  constructor
  · intro h v hv
    have hne : v ≠ w := fun h2 ↦ hv (h2 ▸ hw)
    have := h v hv
    rwa [Function.update_of_ne hne] at this
  · intro h v hv
    have hne : v ≠ w := fun h2 ↦ hv (h2 ▸ hw)
    rw [Function.update_of_ne hne]
    exact h v hv

/-- **A live single-wire operator passes through the view**, on the left. -/
theorem Wiring.view_wireOp_left (ω : Wiring m m2) {e : Fin m2} {w : Fin m}
    (he : ω.src e = some w) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (wireOp m2 e U * R) = wireOp m w U * ω.view R := by
  have hw : ω.Live w := ⟨e, he⟩
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  simp only [Matrix.mul_apply]
  rw [sum_wireOp_left w U x]
  simp only [Wiring.view, Equiv.apply_symm_apply, Matrix.mul_apply]
  simp only [Wiring.zeroOK_update ω hw]
  split
  · have hL : ∀ a, ∑ z, wireOp m2 e U (bits.symm (ω.lift x a)) z * R z (bits.symm (ω.lift y a)) =
        ∑ c : Fin 2, U (x w) c *
          R (bits.symm (ω.lift (Function.update x w c) a)) (bits.symm (ω.lift y a)) := by
      intro a
      rw [sum_wireOp_left e U (ω.lift x a)]
      simp only [Wiring.lift_at ω he, Wiring.lift_update ω he]
    simp only [hL, Finset.mul_sum]
    exact Finset.sum_comm
  · simp

/-- **A live single-wire operator passes through the view**, on the right. -/
theorem Wiring.view_wireOp_right (ω : Wiring m m2) {e : Fin m2} {w : Fin m}
    (he : ω.src e = some w) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (R * wireOp m2 e U) = ω.view R * wireOp m w U := by
  have hw : ω.Live w := ⟨e, he⟩
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  simp only [Matrix.mul_apply]
  rw [sum_wireOp_right w U y]
  simp only [Wiring.view, Equiv.apply_symm_apply, Matrix.mul_apply]
  simp only [Wiring.zeroOK_update ω hw]
  split
  · have hR : ∀ a, ∑ z, R (bits.symm (ω.lift x a)) z * wireOp m2 e U z (bits.symm (ω.lift y a)) =
        ∑ c : Fin 2, R (bits.symm (ω.lift x a))
          (bits.symm (ω.lift (Function.update y w c) a)) * U c (y w) := by
      intro a
      rw [sum_wireOp_right e U (ω.lift y a)]
      simp only [Wiring.lift_at ω he, Wiring.lift_update ω he]
    simp only [hR, Finset.sum_mul]
    exact Finset.sum_comm
  · simp

/-! ## §5. Linearity and the operators that pass through -/

theorem Wiring.view_add (ω : Wiring m m2) (R S : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (R + S) = ω.view R + ω.view S := by
  ext i j
  simp only [Wiring.view, Matrix.add_apply]
  split
  · rw [← Finset.sum_add_distrib]
  · simp

theorem Wiring.view_smul (ω : Wiring m m2) (c : ℂ) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (c • R) = c • ω.view R := by
  ext i j
  simp only [Wiring.view, Matrix.smul_apply, smul_eq_mul]
  split
  · rw [Finset.mul_sum]
  · simp

/-- `A2` on the extended register passes through the view as `A`, on both sides. -/
def Wiring.Lifts (ω : Wiring m m2) (A2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Prop :=
  (∀ R, ω.view (A2 * R) = A * ω.view R) ∧ (∀ R, ω.view (R * A2) = ω.view R * A)

theorem Wiring.lifts_one (ω : Wiring m m2) : ω.Lifts 1 1 :=
  ⟨fun R ↦ by simp, fun R ↦ by simp⟩

theorem Wiring.lifts_mul (ω : Wiring m m2) {A2 B2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ}
    {A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : ω.Lifts A2 A) (hB : ω.Lifts B2 B) :
    ω.Lifts (A2 * B2) (A * B) :=
  ⟨fun R ↦ by rw [Matrix.mul_assoc, hA.1, hB.1, Matrix.mul_assoc],
   fun R ↦ by rw [← Matrix.mul_assoc, hB.2, hA.2, Matrix.mul_assoc]⟩

theorem Wiring.lifts_add (ω : Wiring m m2) {A2 B2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ}
    {A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : ω.Lifts A2 A) (hB : ω.Lifts B2 B) :
    ω.Lifts (A2 + B2) (A + B) :=
  ⟨fun R ↦ by rw [Matrix.add_mul, ω.view_add, hA.1, hB.1, Matrix.add_mul],
   fun R ↦ by rw [Matrix.mul_add, ω.view_add, hA.2, hB.2, Matrix.mul_add]⟩

theorem Wiring.lifts_smul (ω : Wiring m m2) (c : ℂ) {A2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ}
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : ω.Lifts A2 A) :
    ω.Lifts (c • A2) (c • A) :=
  ⟨fun R ↦ by rw [Matrix.smul_mul, ω.view_smul, hA.1, Matrix.smul_mul],
   fun R ↦ by rw [Matrix.mul_smul, ω.view_smul, hA.2, Matrix.mul_smul]⟩

theorem Wiring.lifts_wireOp (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : ω.Lifts (wireOp m2 e U) (wireOp m w U) :=
  ⟨ω.view_wireOp_left he U, ω.view_wireOp_right he U⟩

theorem Wiring.lifts_conj (ω : Wiring m m2) {A2 B2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ}
    {A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : ω.Lifts A2 A) (hB : ω.Lifts B2 B)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (A2 * R * B2) = A * ω.view R * B := by
  rw [hB.2, hA.1]

/-! ## §6. Pauli words -/

open FormalRV.Compile.SignedPauliMatrix (signedMatrix pauliBQ)
open FormalRV.Compile.ExactCodeEncoder (logicalWord)
open FormalRV.Compile.CodeInterpretation (kindPauli)
open FormalRV.Compile.CanonicalSourceExecution (Word product)

theorem signedMatrix_logicalWord (n : Nat) (kind : FormalRV.PPM.Prog.PKind) (w : Fin n) :
    signedMatrix n (logicalWord n kind w) = wireOp n w (pauliBQ (kindPauli kind)).toMatrix := by
  rw [← opsMat_single]
  simp only [signedMatrix, logicalWord, FormalRV.Compile.SignedPauliMatrix.phaseScalar, one_smul]
  congr 1
  funext i
  simp only [FormalRV.Compile.SignedPauliMatrix.pauliAt]
  by_cases hi : i < n
  · rw [List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    split <;> rfl
  · have hne : i ≠ (w : Nat) := fun h ↦ hi (h ▸ w.isLt)
    rw [List.getElem?_eq_none (by simpa using hi)]
    simp [hne, pauliBQ]

/-- Two word lists that the wiring relates wire by wire. -/
def Wiring.WordsRel (ω : Wiring m m2) (words2 words : List Word) : Prop :=
  List.Forall₂ (fun (u v : Word) ↦ u.1 = v.1 ∧
    ∃ (hu : u.2 < m2) (hv : v.2 < m), ω.src ⟨u.2, hu⟩ = some ⟨v.2, hv⟩) words2 words

theorem Wiring.lifts_product (ω : Wiring m m2) :
    ∀ {words2 words : List Word}, ω.WordsRel words2 words →
      ω.Lifts (product m2 words2) (product m words)
  | [], [], .nil => by simpa [product] using ω.lifts_one
  | u :: us, v :: vs, .cons ⟨hk, hu, hv, he⟩ rest => by
      simp only [product, List.map_cons, List.prod_cons]
      refine ω.lifts_mul ?_ (ω.lifts_product rest)
      have h1 := signedMatrix_logicalWord m2 u.1 ⟨u.2, hu⟩
      have h2 := signedMatrix_logicalWord m v.1 ⟨v.2, hv⟩
      simp only at h1 h2
      rw [h1, h2, hk]
      exact ω.lifts_wireOp he _

/-! ## §7. The identity wiring -/

def Wiring.id (n : Nat) : Wiring n n := ⟨some, fun _ _ _ h1 h2 ↦ by simp_all⟩

theorem Wiring.id_view (n : Nat) (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (Wiring.id n).view R = R := by
  ext i j
  have hz : ∀ x : Bits n, (Wiring.id n).ZeroOK x := fun x w hw ↦ absurd ⟨w, rfl⟩ hw
  have hdead : Finset.univ.filter (Wiring.id n).DeadOK = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext e; exact h e rfl
    · rintro rfl e _; rfl
  have hlift : ∀ x : Bits n, (Wiring.id n).lift x 0 = x := fun x ↦ rfl
  simp only [Wiring.view, hz, and_self, ite_true, hdead, Finset.sum_singleton, hlift,
    Equiv.symm_apply_apply]

/-! ## §8. Adjoints and sums -/

theorem wireOp_conjTranspose (n : Nat) (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (wireOp n w U)ᴴ = wireOp n w Uᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, wireOp]
  have hs : (∀ v, v ≠ w → bits j v = bits i v) ↔ (∀ v, v ≠ w → bits i v = bits j v) :=
    ⟨fun h v hv ↦ (h v hv).symm, fun h v hv ↦ (h v hv).symm⟩
  simp only [hs]
  split <;> simp

theorem Wiring.view_conjTranspose (ω : Wiring m m2) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view Rᴴ = (ω.view R)ᴴ := by
  ext i j
  simp only [Wiring.view, Matrix.conjTranspose_apply]
  by_cases h : ω.ZeroOK (bits i) ∧ ω.ZeroOK (bits j)
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_sum]
  · rw [ite_eq_right h, ite_eq_right (fun h2 ↦ h ⟨h2.2, h2.1⟩), star_zero]

theorem Wiring.view_zero (ω : Wiring m m2) : ω.view 0 = 0 := by
  ext i j
  simp [Wiring.view]

theorem Wiring.view_sum {ι : Type*} (ω : Wiring m m2) (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (∑ c ∈ s, f c) = ∑ c ∈ s, ω.view (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ω.view_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ω.view_add, ih]

theorem Wiring.lifts_conjTranspose (ω : Wiring m m2)
    {A2 : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ} {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hA : ω.Lifts A2 A) : ω.Lifts A2ᴴ Aᴴ := by
  refine ⟨fun R ↦ ?_, fun R ↦ ?_⟩
  · have := hA.2 Rᴴ
    rw [← Matrix.conjTranspose_conjTranspose (A2ᴴ * R), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ω.view_conjTranspose, this, Matrix.conjTranspose_mul,
      ω.view_conjTranspose, Matrix.conjTranspose_conjTranspose]
  · have := hA.1 Rᴴ
    rw [← Matrix.conjTranspose_conjTranspose (R * A2ᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ω.view_conjTranspose, this, Matrix.conjTranspose_mul,
      ω.view_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem Wiring.lifts_zero (ω : Wiring m m2) : ω.Lifts 0 0 :=
  ⟨fun R ↦ by simp [ω.view_zero], fun R ↦ by simp [ω.view_zero]⟩

theorem Wiring.lifts_sum {ι : Type*} (ω : Wiring m m2) (s : Finset ι)
    {f2 : ι → Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ} {f : ι → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : ∀ c ∈ s, ω.Lifts (f2 c) (f c)) : ω.Lifts (∑ c ∈ s, f2 c) (∑ c ∈ s, f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ω.lifts_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ω.lifts_add (h a (Finset.mem_insert_self a s))
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))

/-! ## §9. Resetting one wire, and killing its carrier -/

/-- `|b⟩⟨c|` on one wire. -/
def ketBra (b c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ if i = b ∧ j = c then 1 else 0

/-- Reset one wire to `|0⟩`: trace it out and put `|0⟩` there. -/
noncomputable def reset0 (n : Nat) (w : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ c : Fin 2, wireOp n w (ketBra 0 c) * ρ * (wireOp n w (ketBra 0 c))ᴴ

theorem reset0_apply (n : Nat) (w : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (x y : Bits n) :
    reset0 n w ρ (bits.symm x) (bits.symm y) =
      if x w = 0 ∧ y w = 0 then
        ∑ c : Fin 2, ρ (bits.symm (Function.update x w c)) (bits.symm (Function.update y w c))
      else 0 := by
  simp only [reset0, Matrix.sum_apply, wireOp_conjTranspose]
  have hterm : ∀ c : Fin 2, (wireOp n w (ketBra 0 c) * ρ * wireOp n w (ketBra 0 c)ᴴ)
      (bits.symm x) (bits.symm y) =
      if x w = 0 ∧ y w = 0 then
        ρ (bits.symm (Function.update x w c)) (bits.symm (Function.update y w c)) else 0 := by
    intro c
    rw [Matrix.mul_apply, sum_wireOp_right w _ y]
    simp only [Matrix.mul_apply]
    simp only [sum_wireOp_left w _ x]
    simp only [Matrix.conjTranspose_apply, ketBra]
    by_cases hx : x w = 0 <;> by_cases hy : y w = 0 <;> simp [hx, hy]
  simp only [hterm]
  split <;> simp

theorem Wiring.lifts_reset0 (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (reset0 m2 e R) = reset0 m w (ω.view R) := by
  simp only [reset0, ω.view_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact ω.lifts_conj (ω.lifts_wireOp he _) (ω.lifts_conjTranspose (ω.lifts_wireOp he _)) R

/-- Stop carrying the source wire `w`. -/
def Wiring.killSrc (ω : Wiring m m2) (w : Fin m) : Wiring m m2 :=
  ⟨fun e ↦ if ω.src e = some w then none else ω.src e, fun e f v h1 h2 ↦ by
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact ω.inj e f v h1 h2⟩

theorem Wiring.ext {ω1 ω2 : Wiring m m2} (h : ω1.src = ω2.src) : ω1 = ω2 := by
  cases ω1; cases ω2; simp_all

theorem Wiring.killSrc_not_live (ω : Wiring m m2) {w : Fin m} (hw : ¬ ω.Live w) :
    ω.killSrc w = ω := by
  apply Wiring.ext
  funext e
  simp only [Wiring.killSrc]
  split
  · rename_i h; exact absurd ⟨e, h⟩ hw
  · rfl

theorem Wiring.killSrc_live (ω : Wiring m m2) (w v : Fin m) (hv : v ≠ w) :
    (ω.killSrc w).Live v ↔ ω.Live v := by
  simp only [Wiring.Live, Wiring.killSrc]
  constructor
  · rintro ⟨e, he⟩
    split at he
    · cases he
    · exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [ite_eq_right (by rw [he]; simp [hv])]
    exact he

theorem Wiring.killSrc_not_live_self (ω : Wiring m m2) (w : Fin m) : ¬ (ω.killSrc w).Live w := by
  rintro ⟨e, he⟩
  simp only [Wiring.killSrc] at he
  split at he
  · cases he
  · rename_i h; exact h he

/-- `update` at `e` of an assignment zero on the live wires, as an assignment for the
wiring without `e`'s carrier. -/
theorem Wiring.sum_dead_split (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (g : Bits m2 → ℂ) :
    ∑ a ∈ Finset.univ.filter (ω.killSrc w).DeadOK, g a =
      ∑ c : Fin 2, ∑ a ∈ Finset.univ.filter ω.DeadOK, g (Function.update a e c) := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ.filter ω.DeadOK)
    (f := fun c a ↦ g (Function.update a e c))]
  symm
  refine Finset.sum_bij' (fun p _ ↦ Function.update p.2 e p.1)
    (fun a _ ↦ (a e, Function.update a e 0)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro f hf
    by_cases hfe : f = e
    · subst hfe; simp [Wiring.killSrc, he] at hf
    · rw [Function.update_of_ne hfe]
      apply hp
      simp only [Wiring.killSrc] at hf
      split at hf
      · simp at hf
      · exact hf
  · intro a ha
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro f hf
    by_cases hfe : f = e
    · subst hfe; simp
    · rw [Function.update_of_ne hfe]
      apply ha
      simp only [Wiring.killSrc]
      rw [ite_eq_right]
      · exact hf
      · intro h
        exact hfe (ω.inj f e w h he)
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
    funext f
    by_cases hfe : f = e
    · subst hfe; simp [hp f (by simp [he])]
    · simp [Function.update_of_ne hfe]
  · intro a _
    simp
  · intro p _
    rfl

theorem Wiring.lift_kill (ω : Wiring m m2) {e : Fin m2} {w : Fin m} (he : ω.src e = some w)
    (x : Bits m) (a : Bits m2) (c : Fin 2) :
    (ω.killSrc w).lift x (Function.update a e c) = ω.lift (Function.update x w c) a := by
  funext f
  by_cases hfe : f = e
  · subst hfe
    simp [Wiring.lift, Wiring.killSrc, he]
  · have hk : (ω.killSrc w).src f = if ω.src f = some w then none else ω.src f := rfl
    simp only [Wiring.lift, hk, Function.update_of_ne hfe]
    cases hsf : ω.src f with
    | none => simp
    | some v =>
        have hvw : v ≠ w := fun h2 ↦ hfe (ω.inj f e w (h2 ▸ hsf) he)
        simp [hvw]

theorem Wiring.zeroOK_kill (ω : Wiring m m2) (w : Fin m) (x : Bits m) :
    (ω.killSrc w).ZeroOK x ↔ x w = 0 ∧ ∀ v, v ≠ w → ¬ ω.Live v → x v = 0 := by
  constructor
  · intro h
    refine ⟨h w (ω.killSrc_not_live_self w), fun v hv hl ↦ h v ?_⟩
    rwa [ω.killSrc_live w v hv]
  · rintro ⟨h0, h⟩ v hv
    by_cases hvw : v = w
    · subst hvw; exact h0
    · exact h v hvw (by rwa [ω.killSrc_live w v hvw] at hv)

/-- **Resetting a source wire kills its carrier.** -/
theorem Wiring.reset0_view (ω : Wiring m m2) (w : Fin m)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    reset0 m w (ω.view R) = (ω.killSrc w).view R := by
  by_cases hw : ω.Live w
  · obtain ⟨e, he⟩ := hw
    ext i j
    rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
    generalize bits i = x
    generalize bits j = y
    rw [reset0_apply]
    simp only [Wiring.view, Equiv.apply_symm_apply, ω.zeroOK_update ⟨e, he⟩, ω.zeroOK_kill]
    rw [ω.sum_dead_split he]
    simp only [ω.lift_kill he]
    have hz : ∀ z : Bits m, (∀ v, v ≠ w → ¬ ω.Live v → z v = 0) ↔ ω.ZeroOK z := by
      intro z
      constructor
      · intro h v hv
        exact h v (fun h2 ↦ hv (h2 ▸ ⟨e, he⟩)) hv
      · intro h v _ hv
        exact h v hv
    simp only [hz]
    by_cases hx : x w = 0 <;> by_cases hy : y w = 0 <;> by_cases hzx : ω.ZeroOK x <;>
      by_cases hzy : ω.ZeroOK y <;> simp [hx, hy, hzx, hzy]
  · rw [ω.killSrc_not_live hw]
    ext i j
    rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
    generalize bits i = x
    generalize bits j = y
    rw [reset0_apply]
    simp only [Wiring.view, Equiv.apply_symm_apply]
    have hzero : ∀ (z : Bits m) (c : Fin 2), ω.ZeroOK (Function.update z w c) → c = 0 := by
      intro z c h
      have := h w hw
      simpa using this
    by_cases hx : x w = 0 <;> by_cases hy : y w = 0
    · rw [ite_eq_left ⟨hx, hy⟩, Fin.sum_univ_two]
      have h1 : ¬ (ω.ZeroOK (Function.update x w 1) ∧ ω.ZeroOK (Function.update y w 1)) :=
        fun h ↦ absurd (hzero x 1 h.1) (by decide)
      rw [ite_eq_right h1, add_zero]
      have hx0 : Function.update x w 0 = x := by rw [← hx]; simp
      have hy0 : Function.update y w 0 = y := by rw [← hy]; simp
      rw [hx0, hy0]
    · rw [ite_eq_right (by tauto)]
      rw [ite_eq_right]
      intro h
      exact hy (h.2 w hw)
    · rw [ite_eq_right (by tauto)]
      rw [ite_eq_right]
      intro h
      exact hx (h.1 w hw)
    · rw [ite_eq_right (by tauto)]
      rw [ite_eq_right]
      intro h
      exact hx (h.1 w hw)

/-! ## §10. Preparing a port -/

theorem Wiring.lifts_ofFn (ω : Wiring m m2) :
    ∀ (k : Nat) (f2 : Fin k → Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ)
      (f : Fin k → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ), (∀ t, ω.Lifts (f2 t) (f t)) →
      ω.Lifts (List.ofFn f2).prod (List.ofFn f).prod
  | 0, _, _, _ => by simpa using ω.lifts_one
  | k + 1, f2, f, h => by
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      exact ω.lifts_mul (h 0) (ω.lifts_ofFn k _ _ fun t ↦ h t.succ)

/-- `|ψ⟩⟨0…0|` on the wires `W`: a sum of products of single-wire operators. -/
noncomputable def insertOp (n : Nat) {k : Nat} (W : Fin k → Fin n) (ψ : Bits k → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ p : Bits k, ψ p • (List.ofFn fun t ↦ wireOp n (W t) (ketBra (p t) 0)).prod

theorem Wiring.lifts_insertOp (ω : Wiring m m2) {k : Nat} {W2 : Fin k → Fin m2} {W : Fin k → Fin m}
    (h : ∀ t, ω.src (W2 t) = some (W t)) (ψ : Bits k → ℂ) :
    ω.Lifts (insertOp m2 W2 ψ) (insertOp m W ψ) :=
  ω.lifts_sum _ fun _ _ ↦ ω.lifts_smul _
    (ω.lifts_ofFn k _ _ fun t ↦ ω.lifts_wireOp (h t) _)

/-- Reset the wires `ws` to `|0⟩`, one at a time. -/
noncomputable def resets (n : Nat) (ws : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ws.foldr (reset0 n) ρ

/-- `|+⟩` on one wire. -/
noncomputable def plusKet : Bits 1 → ℂ := fun _ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- **Preparing `ψ` on the wires `W`**: reset them, then insert `ψ`. -/
noncomputable def prepW (n : Nat) {k : Nat} (W : Fin k → Fin n) (ψ : Bits k → ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  insertOp n W ψ * resets n (List.ofFn W) ρ * (insertOp n W ψ)ᴴ

theorem Wiring.lifts_resets (ω : Wiring m m2) :
    ∀ (k : Nat) (W2 : Fin k → Fin m2) (W : Fin k → Fin m), (∀ t, ω.src (W2 t) = some (W t)) →
      ∀ R, ω.view (resets m2 (List.ofFn W2) R) = resets m (List.ofFn W) (ω.view R)
  | 0, _, _, _, R => by simp [resets]
  | k + 1, W2, W, h, R => by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [resets, List.foldr_cons]
      rw [ω.lifts_reset0 (h 0)]
      congr 1
      exact ω.lifts_resets k (fun t ↦ W2 t.succ) (fun t ↦ W t.succ) (fun t ↦ h t.succ) R

/-- Stop carrying every source wire in `ws`. -/
def Wiring.killSrcs (ω : Wiring m m2) (ws : List (Fin m)) : Wiring m m2 :=
  ws.foldr (fun w acc ↦ acc.killSrc w) ω

theorem Wiring.resets_view (ω : Wiring m m2) :
    ∀ (ws : List (Fin m)) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ),
      resets m ws (ω.view R) = (ω.killSrcs ws).view R
  | [], _ => rfl
  | w :: ws, R => by
      simp only [resets, List.foldr_cons, Wiring.killSrcs] at *
      have := ω.resets_view ws R
      simp only [resets, Wiring.killSrcs] at this
      rw [this, Wiring.reset0_view]

theorem Wiring.killSrcs_src (ω : Wiring m m2) :
    ∀ (ws : List (Fin m)) (f : Fin m2), (ω.killSrcs ws).src f =
      match ω.src f with
      | some v => if v ∈ ws then none else some v
      | none => none
  | [], f => by
      simp only [Wiring.killSrcs, List.foldr_nil, List.not_mem_nil, ite_false]
      cases ω.src f <;> rfl
  | w :: ws, f => by
      have ih := ω.killSrcs_src ws f
      simp only [Wiring.killSrcs, List.foldr_cons] at ih ⊢
      show (if _ = some w then none else _) = _
      rw [ih]
      cases hf : ω.src f with
      | none => simp
      | some v =>
          by_cases hv : v ∈ ws
          · simp [hv]
          · by_cases hvw : v = w
            · subst hvw; simp
            · simp [hv, hvw]

theorem Wiring.killSrcs_src_some (ω : Wiring m m2) {ws : List (Fin m)} {f : Fin m2} {v : Fin m}
    (h : (ω.killSrcs ws).src f = some v) : v ∉ ws ∧ ω.src f = some v := by
  rw [ω.killSrcs_src] at h
  cases hsf : ω.src f with
  | none => rw [hsf] at h; cases h
  | some u =>
      rw [hsf] at h
      simp only at h
      by_cases hu : u ∈ ws
      · rw [ite_eq_left hu] at h; cases h
      · rw [ite_eq_right hu] at h
        cases h
        exact ⟨hu, rfl⟩

/-- The port index an extended wire belongs to. -/
def portOf {k : Nat} (W2 : Fin k → Fin m2) (f : Fin m2) : Option (Fin k) :=
  (List.finRange k).find? (fun t ↦ W2 t = f)

theorem portOf_some {k : Nat} {W2 : Fin k → Fin m2} {f : Fin m2} {t : Fin k}
    (h : portOf W2 f = some t) : W2 t = f := by
  have := List.find?_some h
  simpa using this

theorem portOf_none {k : Nat} {W2 : Fin k → Fin m2} {f : Fin m2} (h : portOf W2 f = none)
    (t : Fin k) : W2 t ≠ f := by
  rw [portOf, List.find?_eq_none] at h
  intro h2
  exact h t (List.mem_finRange t) (by simpa using h2)

theorem portOf_self {k : Nat} {W2 : Fin k → Fin m2} (hW2 : Function.Injective W2) (t : Fin k) :
    portOf W2 (W2 t) = some t := by
  cases h : portOf W2 (W2 t) with
  | none => exact absurd rfl (portOf_none h t)
  | some u => rw [hW2 (portOf_some h)]

/-- The source wire an extended wire carries after the port is rebound. -/
def Wiring.rebindSrc (ω : Wiring m m2) {k : Nat} (W2 : Fin k → Fin m2) (W : Fin k → Fin m)
    (f : Fin m2) : Option (Fin m) :=
  match portOf W2 f with
  | some t => some (W t)
  | none => (ω.killSrcs (List.ofFn W)).src f

/-- The new port's extended wires carry its source wires; their old carriers die. -/
def Wiring.rebind (ω : Wiring m m2) {k : Nat} (W2 : Fin k → Fin m2) (W : Fin k → Fin m)
    (hW : Function.Injective W) : Wiring m m2 :=
  ⟨ω.rebindSrc W2 W, by
    intro e f v h1 h2
    cases hpe : portOf W2 e <;> cases hpf : portOf W2 f <;>
      simp only [Wiring.rebindSrc, hpe, hpf] at h1 h2
    · exact (ω.killSrcs (List.ofFn W)).inj e f v h1 h2
    · rename_i u
      cases h2
      exact absurd (List.mem_ofFn.mpr ⟨u, rfl⟩) (ω.killSrcs_src_some h1).1
    · rename_i t
      cases h1
      exact absurd (List.mem_ofFn.mpr ⟨t, rfl⟩) (ω.killSrcs_src_some h2).1
    · rename_i t u
      cases h1
      have := hW (Option.some.inj h2)
      subst this
      rw [← portOf_some hpe, ← portOf_some hpf]⟩

theorem Wiring.rebind_src_port (ω : Wiring m m2) {k : Nat} {W2 : Fin k → Fin m2} {W : Fin k → Fin m}
    (hW2 : Function.Injective W2) (hW : Function.Injective W) (t : Fin k) :
    (ω.rebind W2 W hW).src (W2 t) = some (W t) := by
  show ω.rebindSrc W2 W (W2 t) = _
  simp only [Wiring.rebindSrc, portOf_self hW2 t]

theorem Wiring.rebind_kill (ω : Wiring m m2) {k : Nat} {W2 : Fin k → Fin m2} {W : Fin k → Fin m}
    (hW : Function.Injective W) (hfresh : ∀ t, ω.src (W2 t) = none) :
    (ω.rebind W2 W hW).killSrcs (List.ofFn W) = ω.killSrcs (List.ofFn W) := by
  apply Wiring.ext
  funext f
  rw [Wiring.killSrcs_src]
  show (match ω.rebindSrc W2 W f with
    | some v => if v ∈ List.ofFn W then none else some v
    | none => none) = _
  cases hp : portOf W2 f with
  | some t =>
      simp only [Wiring.rebindSrc, hp, List.mem_ofFn, exists_apply_eq_apply, ite_true]
      rw [Wiring.killSrcs_src, ← portOf_some hp, hfresh t]
  | none =>
      simp only [Wiring.rebindSrc, hp]
      cases hk : (ω.killSrcs (List.ofFn W)).src f with
      | none => rfl
      | some v => simp [(ω.killSrcs_src_some hk).1]

theorem reset0_add (n : Nat) (w : Fin n) (ρ σ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (ρ + σ) = reset0 n w ρ + reset0 n w σ := by
  simp only [reset0, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem resets_add (n : Nat) :
    ∀ (ws : List (Fin n)) (ρ σ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      resets n ws (ρ + σ) = resets n ws ρ + resets n ws σ
  | [], _, _ => rfl
  | w :: ws, ρ, σ => by
      simp only [resets, List.foldr_cons] at *
      have := resets_add n ws ρ σ
      simp only [resets] at this
      rw [this, reset0_add]

/-- The preparation channel is additive. -/
theorem prepW_add (n : Nat) {k : Nat} (W : Fin k → Fin n) (ψ : Bits k → ℂ)
    (ρ σ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (ρ + σ) = prepW n W ψ ρ + prepW n W ψ σ := by
  simp only [prepW, resets_add, Matrix.mul_add, Matrix.add_mul]

/-- **Preparing the extended port prepares the source port.** -/
theorem Wiring.view_prep (ω : Wiring m m2) {k : Nat} {W2 : Fin k → Fin m2} {W : Fin k → Fin m}
    (hW2 : Function.Injective W2) (hW : Function.Injective W) (hfresh : ∀ t, ω.src (W2 t) = none)
    (ψ : Bits k → ℂ) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    (ω.rebind W2 W hW).view (prepW m2 W2 ψ R) = prepW m W ψ (ω.view R) := by
  set ω2 := ω.rebind W2 W hW
  have hport : ∀ t, ω2.src (W2 t) = some (W t) := ω.rebind_src_port hW2 hW
  have hins := ω2.lifts_insertOp hport ψ
  simp only [prepW]
  rw [ω2.lifts_conj hins (ω2.lifts_conjTranspose hins), ω2.lifts_resets k W2 W hport,
    ω2.resets_view, ω.rebind_kill hW hfresh, ← ω.resets_view]

/-! ## §11. Entries of the preparation channel -/

/-- Overwrite the wires `W` of `x` by `z`. -/
def setW {n k : Nat} (W : Fin k → Fin n) (z : Bits k) (x : Bits n) : Bits n := fun v ↦
  match portOf W v with
  | some t => z t
  | none => x v

theorem setW_port {n k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W) (z : Bits k)
    (x : Bits n) (t : Fin k) : setW W z x (W t) = z t := by
  simp [setW, portOf_self hW t]

theorem setW_off {n k : Nat} (W : Fin k → Fin n) (z : Bits k) (x : Bits n) {v : Fin n}
    (hv : ∀ t, W t ≠ v) : setW W z x v = x v := by
  have : portOf W v = none := by
    cases h : portOf W v with
    | none => rfl
    | some t => exact absurd (portOf_some h) (hv t)
  simp [setW, this]

theorem setW_ext {n k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W) {z : Bits k}
    {x y : Bits n} (hport : ∀ t, y (W t) = z t) (hoff : ∀ v, (∀ t, W t ≠ v) → y v = x v) :
    y = setW W z x := by
  funext v
  by_cases h : ∃ t, W t = v
  · obtain ⟨t, rfl⟩ := h
    rw [setW_port hW, hport]
  · push Not at h
    rw [setW_off W z x h, hoff v h]

theorem ofFn_wireOp_apply (n : Nat) :
    ∀ (k : Nat) (W : Fin k → Fin n), Function.Injective W →
      ∀ (U : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (x y : Bits n),
      (List.ofFn fun t ↦ wireOp n (W t) (U t)).prod (bits.symm x) (bits.symm y) =
        if (∀ v, (∀ t, W t ≠ v) → x v = y v) then ∏ t, U t (x (W t)) (y (W t)) else 0
  | 0, W, _, U, x, y => by
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
      have hc : (∀ v, (∀ t : Fin 0, W t ≠ v) → x v = y v) ↔ x = y :=
        ⟨fun h ↦ funext fun v ↦ h v (fun t ↦ t.elim0), fun h v _ ↦ h ▸ rfl⟩
      by_cases h : x = y
      · subst h; simp
      · rw [ite_eq_right (fun h2 ↦ h (hc.mp h2)),
          Matrix.one_apply_ne (fun h2 ↦ h (bits.symm.injective h2))]
  | k + 1, W, hW, U, x, y => by
      have hW' : Function.Injective (fun t : Fin k ↦ W t.succ) :=
        fun a b h ↦ Fin.succ_injective _ (hW h)
      have hfresh : ∀ t : Fin k, W t.succ ≠ W 0 := fun t h ↦ Fin.succ_ne_zero t (hW h)
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_wireOp_left (W 0) (U 0) x]
      simp only [ofFn_wireOp_apply n k (fun t ↦ W t.succ) hW' (fun t ↦ U t.succ)]
      have hupd : ∀ (c : Fin 2) (t : Fin k), Function.update x (W 0) c (W t.succ) = x (W t.succ) :=
        fun c t ↦ Function.update_of_ne (hfresh t) _ _
      simp only [hupd]
      have hcond : ∀ c : Fin 2, (∀ v, (∀ t : Fin k, W t.succ ≠ v) →
          Function.update x (W 0) c v = y v) ↔
          (c = y (W 0) ∧ ∀ v, (∀ t : Fin (k + 1), W t ≠ v) → x v = y v) := by
        intro c
        constructor
        · intro h
          refine ⟨?_, fun v hv ↦ ?_⟩
          · have := h (W 0) hfresh
            simpa using this
          · have := h v (fun t ↦ hv t.succ)
            rwa [Function.update_of_ne (fun h2 ↦ hv 0 h2.symm)] at this
        · rintro ⟨rfl, h⟩ v hv
          by_cases hv0 : v = W 0
          · subst hv0; simp
          · rw [Function.update_of_ne hv0]
            apply h v
            intro t
            refine Fin.cases ?_ (fun t ↦ hv t) t
            exact fun h2 ↦ hv0 h2.symm
      simp only [hcond, mul_ite, mul_zero, ite_and]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      split
      · rw [Fin.prod_univ_succ]
      · rfl

theorem sum_setW {n k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W) (x : Bits n)
    (f : Bits n → ℂ) :
    ∑ y : Bits n, (if (∀ v, (∀ t, W t ≠ v) → x v = y v) ∧ (∀ t, y (W t) = 0) then f y else 0) =
      f (setW W 0 x) := by
  rw [Finset.sum_eq_single (setW W 0 x)]
  · rw [ite_eq_left ⟨fun v hv ↦ (setW_off W 0 x hv).symm, fun t ↦ setW_port hW 0 x t⟩]
  · intro y _ hy
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hy (setW_ext hW (fun t ↦ h2 t) (fun v hv ↦ (h1 v hv).symm))
  · simp

theorem insertOp_apply {n k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W)
    (ψ : Bits k → ℂ) (x y : Bits n) :
    insertOp n W ψ (bits.symm x) (bits.symm y) =
      if (∀ v, (∀ t, W t ≠ v) → x v = y v) ∧ (∀ t, y (W t) = 0) then ψ (fun t ↦ x (W t))
      else 0 := by
  simp only [insertOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ofFn_wireOp_apply n k W hW]
  have hterm : ∀ p : Bits k, ψ p * (if (∀ v, (∀ t, W t ≠ v) → x v = y v) then
      ∏ t, ketBra (p t) 0 (x (W t)) (y (W t)) else 0) =
      if ((∀ v, (∀ t, W t ≠ v) → x v = y v) ∧ (∀ t, y (W t) = 0)) then
        (if (fun t ↦ x (W t)) = p then ψ p else 0) else 0 := by
    intro p
    have hprod : (∏ t, ketBra (p t) 0 (x (W t)) (y (W t))) =
        if (fun t ↦ x (W t)) = p ∧ ∀ t, y (W t) = 0 then 1 else 0 := by
      simp only [ketBra]
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · intro h
        exact ⟨funext fun t ↦ (h t (Finset.mem_univ t)).1, fun t ↦ (h t (Finset.mem_univ t)).2⟩
      · rintro ⟨h1, h2⟩ t _
        exact ⟨congrFun h1 t, h2 t⟩
    rw [hprod]
    by_cases h1 : ∀ v, (∀ t, W t ≠ v) → x v = y v <;>
      by_cases h2 : ∀ t, y (W t) = 0 <;> by_cases h3 : (fun t ↦ x (W t)) = p <;>
      simp [h1, h2, h3]
  simp only [hterm]
  by_cases hA : (∀ v, (∀ t, W t ≠ v) → x v = y v) ∧ (∀ t, y (W t) = 0)
  · rw [ite_eq_left hA]
    simp only [ite_eq_left hA]
    rw [Finset.sum_ite_eq]
    simp
  · rw [ite_eq_right hA]
    simp [hA]

theorem resets_ofFn_apply (n : Nat) :
    ∀ (k : Nat) (W : Fin k → Fin n), Function.Injective W →
      ∀ (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x y : Bits n),
      resets n (List.ofFn W) ρ (bits.symm x) (bits.symm y) =
        if ∀ t, x (W t) = 0 ∧ y (W t) = 0 then
          ∑ z : Bits k, ρ (bits.symm (setW W z x)) (bits.symm (setW W z y))
        else 0
  | 0, W, _, ρ, x, y => by
      have hx : ∀ z : Bits 0, setW W z x = x :=
        fun z ↦ funext fun v ↦ setW_off W z x (fun t ↦ t.elim0)
      have hy : ∀ z : Bits 0, setW W z y = y :=
        fun z ↦ funext fun v ↦ setW_off W z y (fun t ↦ t.elim0)
      simp [resets, hx, hy]
  | k + 1, W, hW, ρ, x, y => by
      have hW' : Function.Injective (fun t : Fin k ↦ W t.succ) :=
        fun a b h ↦ Fin.succ_injective _ (hW h)
      have hfresh : ∀ t : Fin k, W t.succ ≠ W 0 := fun t h ↦ Fin.succ_ne_zero t (hW h)
      rw [List.ofFn_succ]
      simp only [resets, List.foldr_cons]
      rw [reset0_apply]
      have ih := resets_ofFn_apply n k (fun t ↦ W t.succ) hW' ρ
      simp only [resets] at ih
      simp only [ih]
      have hupd : ∀ (c : Fin 2) (z : Bits n) (t : Fin k),
          Function.update z (W 0) c (W t.succ) = z (W t.succ) :=
        fun c z t ↦ Function.update_of_ne (hfresh t) _ _
      simp only [hupd]
      have hcons : ∀ (c : Fin 2) (z : Bits k) (u : Bits n),
          setW (fun t ↦ W t.succ) z (Function.update u (W 0) c) = setW W (Fin.cons c z) u := by
        intro c z u
        apply setW_ext hW
        · intro t
          refine Fin.cases ?_ (fun t ↦ ?_) t
          · rw [setW_off _ z _ (fun t h ↦ hfresh t h)]; simp
          · rw [setW_port hW' z _ t]; simp
        · intro v hv
          rw [setW_off _ z _ (fun t ↦ hv t.succ), Function.update_of_ne (fun h ↦ hv 0 h.symm)]
      simp only [hcons]
      by_cases h0 : x (W 0) = 0 ∧ y (W 0) = 0
      · by_cases hrest : ∀ t : Fin k, x (W t.succ) = 0 ∧ y (W t.succ) = 0
        · have hall : ∀ t : Fin (k + 1), x (W t) = 0 ∧ y (W t) = 0 :=
            fun t ↦ Fin.cases h0 hrest t
          rw [ite_eq_left h0, ite_eq_left hall]
          simp only [ite_eq_left hrest]
          symm
          rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp, Fintype.sum_prod_type]
          rfl
        · rw [ite_eq_left h0, ite_eq_right (fun h ↦ hrest fun t ↦ h t.succ)]
          simp [hrest]
      · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (h 0))]

/-- **The preparation channel, entrywise**: the kets on the port, and the port traced out. -/
theorem prepW_apply {n k : Nat} {W : Fin k → Fin n} (hW : Function.Injective W)
    (ψ : Bits k → ℂ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x y : Bits n) :
    prepW n W ψ ρ (bits.symm x) (bits.symm y) =
      ψ (fun t ↦ x (W t)) * star (ψ (fun t ↦ y (W t))) *
        ∑ z : Bits k, ρ (bits.symm (setW W z x)) (bits.symm (setW W z y)) := by
  simp only [prepW, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ j1, ∑ j0, insertOp n W ψ (bits.symm x) j0 * resets n (List.ofFn W) ρ j0 j1 =
      ψ (fun t ↦ x (W t)) * resets n (List.ofFn W) ρ (bits.symm (setW W 0 x)) j1 := by
    intro j1
    rw [← bits.symm.sum_comp]
    simp only [insertOp_apply hW, ite_mul, zero_mul]
    exact sum_setW hW x (fun j0 ↦ ψ (fun t ↦ x (W t)) * resets n (List.ofFn W) ρ (bits.symm j0) j1)
  simp only [hinner]
  rw [← bits.symm.sum_comp]
  simp only [insertOp_apply hW]
  have hstar : ∀ j1 : Bits n, ψ (fun t ↦ x (W t)) *
      resets n (List.ofFn W) ρ (bits.symm (setW W 0 x)) (bits.symm j1) *
      star (if (∀ v, (∀ t, W t ≠ v) → y v = j1 v) ∧ (∀ t, j1 (W t) = 0) then
        ψ (fun t ↦ y (W t)) else 0) =
      if (∀ v, (∀ t, W t ≠ v) → y v = j1 v) ∧ (∀ t, j1 (W t) = 0) then
        ψ (fun t ↦ x (W t)) * resets n (List.ofFn W) ρ (bits.symm (setW W 0 x)) (bits.symm j1) *
          star (ψ (fun t ↦ y (W t))) else 0 := by
    intro j1
    split <;> simp
  simp only [hstar]
  rw [sum_setW hW y (fun j1 ↦ ψ (fun t ↦ x (W t)) *
    resets n (List.ofFn W) ρ (bits.symm (setW W 0 x)) (bits.symm j1) * star (ψ (fun t ↦ y (W t))))]
  rw [resets_ofFn_apply n k W hW, ite_eq_left (fun t ↦ ⟨setW_port hW 0 x t, setW_port hW 0 y t⟩)]
  have hset : ∀ (z : Bits k) (u : Bits n), setW W z (setW W 0 u) = setW W z u := by
    intro z u
    apply setW_ext hW (fun t ↦ setW_port hW z _ t)
    intro v hv
    rw [setW_off W z _ hv, setW_off W 0 u hv]
  simp only [hset]
  ring

/-! ## §12. The source preparation is `prepW` on its port -/

open FormalRV.Compile.PreparationExecution (arity ket deliver_eq_replace replace partialTrace
  pureDensity Carrier)
open FormalRV.Compile.CanonicalPreparationChart (boundedPorts fromBound)

theorem boundedPorts_injective (width start count : Nat) (h : start + count ≤ width) :
    Function.Injective (boundedPorts width start count h) := by
  intro a b hab
  have := congrArg Fin.val hab
  simp only [boundedPorts] at this
  exact Fin.ext (by omega)

/-- **The canonical source preparation**, on the destination's contiguous port. -/
theorem carrier_channel (dc lw : Nat) (sp : FormalRV.QParamPPM.MagicSpecies) (slot : Nat)
    (h : dc + slot + arity sp ≤ lw) (ρ : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    (⟨_, CanonicalPreparation.partition lw (dc + slot) (arity sp) h⟩ :
      ObservedPreparationExecution.LogicalCarrier (Fin (2 ^ lw)) sp).carrier.targetChannel ρ =
      prepW lw (boundedPorts lw (dc + slot) (arity sp) h) (fun p ↦ ket sp (bits.symm p)) ρ := by
  set W := boundedPorts lw (dc + slot) (arity sp) h
  have hW : Function.Injective W := boundedPorts_injective lw (dc + slot) (arity sp) h
  set p := CanonicalPreparation.partition lw (dc + slot) (arity sp) h
  have hsel : ∀ hh l t, bits (p.symm (hh, l)) (W t) = bits l t :=
    (fromBound lw (dc + slot) (arity sp) h).selected
  have hin : ∀ v, (∀ t, W t ≠ v) → ∀ hh a b, bits (p.symm (hh, a)) v = bits (p.symm (hh, b)) v :=
    (fromBound lw (dc + slot) (arity sp) h).inactive
  have hport : ∀ x : Bits lw, (p (bits.symm x)).2 = bits.symm (fun t ↦ x (W t)) := by
    intro x
    apply bits.injective
    rw [Equiv.apply_symm_apply]
    funext t
    have := hsel (p (bits.symm x)).1 (p (bits.symm x)).2 t
    rw [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  have hset : ∀ (x : Bits lw) (a : Fin (2 ^ arity sp)),
      p.symm ((p (bits.symm x)).1, a) = bits.symm (setW W (bits a) x) := by
    intro x a
    apply bits.injective
    rw [Equiv.apply_symm_apply]
    funext v
    by_cases hv : ∃ t, W t = v
    · obtain ⟨t, rfl⟩ := hv
      rw [hsel, setW_port hW]
    · push Not at hv
      rw [setW_off W _ x hv, hin v hv _ a (p (bits.symm x)).2, Prod.mk.eta, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  rw [prepW_apply hW, Carrier.channel_correct]
  simp only [Carrier.sourceChannel, replace, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    partialTrace, pureDensity]
  simp only [ObservedPreparationExecution.LogicalCarrier.carrier, Carrier.prepared,
    Matrix.one_mulVec]
  change (∑ a, ρ (p.symm ((p (bits.symm x)).1, a)) (p.symm ((p (bits.symm y)).1, a))) *
      (ket sp (p (bits.symm x)).2 * star (ket sp (p (bits.symm y)).2)) = _
  rw [hport x, hport y]
  simp only [hset]
  rw [← bits.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  ring

/-! ## §12. Dead source wires -/

theorem wireOp_mul_apply {n : Nat} {w v : Fin n} (hwv : w ≠ v) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Bits n) :
    (wireOp n w U * wireOp n v V) (bits.symm x) (bits.symm y) =
      if ∀ u, u ≠ w → u ≠ v → x u = y u then U (x w) (y w) * V (x v) (y v) else 0 := by
  rw [Matrix.mul_apply, sum_wireOp_left w U x]
  simp only [wireOp, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (y w)]
  · rw [Function.update_of_ne hwv.symm]
    by_cases h : ∀ u, u ≠ w → u ≠ v → x u = y u
    · rw [ite_eq_left h, ite_eq_left]
      intro u hu
      by_cases huw : u = w
      · subst huw; simp
      · rw [Function.update_of_ne huw]; exact h u huw hu
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      intro h2
      apply h
      intro u huw huv
      have := h2 u huv
      rwa [Function.update_of_ne huw] at this
  · intro c _ hc
    rw [ite_eq_right, mul_zero]
    intro h2
    have := h2 w hwv
    simp only [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Operators on two different wires commute. -/
theorem wireOp_comm {n : Nat} {w v : Fin n} (hwv : w ≠ v) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n w U * wireOp n v V = wireOp n v V * wireOp n w U := by
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  rw [wireOp_mul_apply hwv, wireOp_mul_apply hwv.symm]
  have hc : (∀ u, u ≠ w → u ≠ v → x u = y u) ↔ (∀ u, u ≠ v → u ≠ w → x u = y u) :=
    ⟨fun h u h1 h2 ↦ h u h2 h1, fun h u h1 h2 ↦ h u h2 h1⟩
  simp only [hc, mul_comm]

/-- `A` commutes with every operator on wire `w`: it acts as the identity there. -/
def OffWire (n : Nat) (w : Fin n) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ U, wireOp n w U * A = A * wireOp n w U

namespace OffWire

variable {n : Nat} {w : Fin n} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem conjTranspose (h : OffWire n w A) : OffWire n w Aᴴ := by
  intro U
  have := congrArg Matrix.conjTranspose (h Uᴴ)
  simp only [Matrix.conjTranspose_mul, wireOp_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at this
  exact this.symm

theorem one : OffWire n w 1 := fun U ↦ by simp

theorem mul (hA : OffWire n w A) (hB : OffWire n w B) : OffWire n w (A * B) := fun U ↦ by
  rw [← Matrix.mul_assoc, hA U, Matrix.mul_assoc, hB U, Matrix.mul_assoc]

theorem add (hA : OffWire n w A) (hB : OffWire n w B) : OffWire n w (A + B) := fun U ↦ by
  rw [Matrix.mul_add, Matrix.add_mul, hA U, hB U]

theorem smul (c : ℂ) (hA : OffWire n w A) : OffWire n w (c • A) := fun U ↦ by
  rw [Matrix.mul_smul, Matrix.smul_mul, hA U]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ i ∈ s, OffWire n w (f i)) : OffWire n w (∑ i ∈ s, f i) := fun U ↦ by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi U

theorem list_prod : ∀ (l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
    (∀ A ∈ l, OffWire n w A) → OffWire n w l.prod
  | [], _ => by simpa using (one : OffWire n w 1)
  | A :: l, h => by
      rw [List.prod_cons]
      exact mul (h A (List.mem_cons_self ..))
        (list_prod l fun B hB ↦ h B (List.mem_cons_of_mem _ hB))

end OffWire

theorem offWire_wireOp {n : Nat} {w v : Fin n} (hwv : v ≠ w) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    OffWire n w (wireOp n v U) := fun V ↦ (wireOp_comm (Ne.symm hwv) V U)

theorem reset0_conj {n : Nat} {w : Fin n} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : OffWire n w A) (hB : OffWire n w B) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (A * ρ * B) = A * reset0 n w ρ * B := by
  simp only [reset0, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [wireOp_conjTranspose]
  calc wireOp n w (ketBra 0 c) * (A * ρ * B) * wireOp n w (ketBra 0 c)ᴴ
      = (wireOp n w (ketBra 0 c) * A) * ρ * (B * wireOp n w (ketBra 0 c)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (A * wireOp n w (ketBra 0 c)) * ρ * (wireOp n w (ketBra 0 c)ᴴ * B) := by
        rw [hA, ← hB]
    _ = A * (wireOp n w (ketBra 0 c) * ρ * wireOp n w (ketBra 0 c)ᴴ) * B := by
        simp only [Matrix.mul_assoc]

theorem reset0_sum {n : Nat} (w : Fin n) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (∑ i ∈ s, f i) = ∑ i ∈ s, reset0 n w (f i) := by
  simp only [reset0, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Resets of two wires commute. -/
theorem reset0_comm {n : Nat} (w v : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (reset0 n v ρ) = reset0 n v (reset0 n w ρ) := by
  by_cases hwv : w = v
  · subst hwv; rfl
  · have hv : reset0 n v ρ =
        ∑ c : Fin 2, wireOp n v (ketBra 0 c) * ρ * (wireOp n v (ketBra 0 c))ᴴ := rfl
    rw [hv, reset0_sum]
    show _ = ∑ c : Fin 2, wireOp n v (ketBra 0 c) * reset0 n w ρ * (wireOp n v (ketBra 0 c))ᴴ
    apply Finset.sum_congr rfl
    intro c _
    rw [wireOp_conjTranspose]
    exact reset0_conj (offWire_wireOp (Ne.symm hwv) _) (offWire_wireOp (Ne.symm hwv) _) ρ

/-- Resetting a wire twice is resetting it once. -/
theorem reset0_idem {n : Nat} (w : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (reset0 n w ρ) = reset0 n w ρ := by
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  rw [reset0_apply, reset0_apply]
  split
  · simp only [reset0_apply, Function.update_self, Function.update_idem]
    rw [Fin.sum_univ_two]
    simp
  · rfl

theorem reset0_resets_comm {n : Nat} (w : Fin n) :
    ∀ (l : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      reset0 n w (resets n l ρ) = resets n l (reset0 n w ρ)
  | [], _ => rfl
  | v :: l, ρ => by
      show reset0 n w (reset0 n v (resets n l ρ)) = reset0 n v (resets n l (reset0 n w ρ))
      rw [reset0_comm w v, reset0_resets_comm w l ρ]

theorem reset0_resets_mem {n : Nat} {w : Fin n} :
    ∀ {l : List (Fin n)}, w ∈ l → ∀ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      reset0 n w (resets n l ρ) = resets n l ρ
  | v :: l, h, ρ => by
      show reset0 n w (reset0 n v (resets n l ρ)) = reset0 n v (resets n l ρ)
      rcases List.mem_cons.mp h with rfl | h
      · exact reset0_idem w _
      · rw [reset0_comm w v, reset0_resets_mem h]

theorem resets_conj {n : Nat} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    ∀ (l : List (Fin n)), (∀ w ∈ l, OffWire n w A) → (∀ w ∈ l, OffWire n w B) →
      ∀ ρ, resets n l (A * ρ * B) = A * resets n l ρ * B
  | [], _, _, _ => rfl
  | v :: l, hA, hB, ρ => by
      show reset0 n v (resets n l (A * ρ * B)) = A * reset0 n v (resets n l ρ) * B
      rw [resets_conj l (fun w hw ↦ hA w (List.mem_cons_of_mem _ hw))
        (fun w hw ↦ hB w (List.mem_cons_of_mem _ hw)) ρ]
      exact reset0_conj (hA v (List.mem_cons_self ..)) (hB v (List.mem_cons_self ..)) _

theorem offWire_insertOp {n k : Nat} {W : Fin k → Fin n} {w : Fin n} (hW : ∀ t, W t ≠ w)
    (ψ : Bits k → ℂ) : OffWire n w (insertOp n W ψ) :=
  OffWire.sum _ fun p _ ↦ OffWire.smul _ (OffWire.list_prod _ fun A hA ↦ by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hA
    exact offWire_wireOp (hW t) _)

/-- Preparing on `W` commutes with resetting a wire outside `W`. -/
theorem prepW_reset0_nmem {n k : Nat} {W : Fin k → Fin n} {w : Fin n} (hW : ∀ t, W t ≠ w)
    (ψ : Bits k → ℂ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (reset0 n w ρ) = reset0 n w (prepW n W ψ ρ) := by
  simp only [prepW]
  rw [reset0_conj (offWire_insertOp hW ψ) (offWire_insertOp hW ψ).conjTranspose,
    reset0_resets_comm]

/-- Preparing on `W` forgets a reset of a wire of `W`. -/
theorem prepW_reset0_mem {n k : Nat} {W : Fin k → Fin n} {w : Fin n} (hW : ∃ t, W t = w)
    (ψ : Bits k → ℂ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (reset0 n w ρ) = prepW n W ψ ρ := by
  simp only [prepW]
  obtain ⟨t, rfl⟩ := hW
  rw [← reset0_resets_comm, reset0_resets_mem (List.mem_ofFn.mpr ⟨t, rfl⟩)]

theorem offWire_product {n : Nat} {w : Fin n} :
    ∀ (words : List Word), (∀ u ∈ words, ∃ h : u.2 < n, (⟨u.2, h⟩ : Fin n) ≠ w) →
      OffWire n w (product n words)
  | [], _ => by simpa [product] using (OffWire.one : OffWire n w 1)
  | u :: us, h => by
      simp only [product, List.map_cons, List.prod_cons]
      obtain ⟨hu, hne⟩ := h u (List.mem_cons_self ..)
      refine OffWire.mul ?_ (offWire_product us fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
      rw [signedMatrix_logicalWord n u.1 ⟨u.2, hu⟩]
      exact offWire_wireOp hne _

section dead

/-- **Every source wire the wiring does not carry, reset to `|0⟩`**: what the view says of a
source state.  A port whose wire no block carries is dead; its content is not observed. -/
noncomputable def Wiring.clean (ω : Wiring m m2) (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  resets m ((List.finRange m).filter fun w ↦ !decide (ω.Live w)) ρ

theorem Wiring.killSrcs_dead (ω : Wiring m m2) :
    ∀ (ws : List (Fin m)), (∀ w ∈ ws, ¬ ω.Live w) → ω.killSrcs ws = ω := by
  intro ws h
  apply Wiring.ext
  funext f
  rw [ω.killSrcs_src]
  cases hf : ω.src f with
  | none => rfl
  | some v =>
      simp only
      rw [ite_eq_right]
      intro hv
      exact h v hv ⟨f, hf⟩

theorem Wiring.clean_view (ω : Wiring m m2) (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.clean (ω.view R) = ω.view R := by
  rw [Wiring.clean, ω.resets_view, ω.killSrcs_dead]
  intro w hw
  simpa using (List.mem_filter.mp hw).2

/-- An operator on carried wires passes through the reset of the others. -/
theorem Wiring.clean_conj (ω : Wiring m m2) {A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hA : ∀ w, ¬ ω.Live w → OffWire m w A) (hB : ∀ w, ¬ ω.Live w → OffWire m w B)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ω.clean (A * ρ * B) = A * ω.clean ρ * B :=
  resets_conj _ (fun w hw ↦ hA w (by simpa using (List.mem_filter.mp hw).2))
    (fun w hw ↦ hB w (by simpa using (List.mem_filter.mp hw).2)) ρ

/-- The resets of the wires satisfying `P'`, after a preparation on `W`, are the preparation
after the resets of the wires satisfying `P`: `P'` drops only wires of `W`, and keeps none. -/
theorem resets_filter_prepW {n k : Nat} {W : Fin k → Fin n} (ψ : Bits k → ℂ)
    (P P' : Fin n → Bool) :
    ∀ (l : List (Fin n)), (∀ w ∈ l, P' w = true → P w = true) →
      (∀ w ∈ l, P w = true → P' w = false → ∃ t, W t = w) →
      (∀ w ∈ l, P' w = true → ∀ t, W t ≠ w) →
      ∀ ρ, resets n (l.filter P') (prepW n W ψ ρ) = prepW n W ψ (resets n (l.filter P) ρ)
  | [], _, _, _, _ => rfl
  | w :: l, h1, h2, h3, ρ => by
      have ih := resets_filter_prepW ψ P P' l (fun v hv ↦ h1 v (List.mem_cons_of_mem _ hv))
        (fun v hv ↦ h2 v (List.mem_cons_of_mem _ hv)) (fun v hv ↦ h3 v (List.mem_cons_of_mem _ hv))
      cases hP' : P' w
      · cases hP : P w
        · simp only [List.filter_cons, hP', hP, Bool.false_eq_true, ↓reduceIte]
          exact ih ρ
        · simp only [List.filter_cons, hP', hP, Bool.false_eq_true, ↓reduceIte]
          show _ = prepW n W ψ (reset0 n w (resets n (l.filter P) ρ))
          rw [prepW_reset0_mem (h2 w (List.mem_cons_self ..) hP hP'), ih ρ]
      · have hP := h1 w (List.mem_cons_self ..) hP'
        simp only [List.filter_cons, hP', hP, ↓reduceIte]
        show reset0 n w (resets n (l.filter P') (prepW n W ψ ρ)) =
          prepW n W ψ (reset0 n w (resets n (l.filter P) ρ))
        rw [ih ρ, prepW_reset0_nmem (h3 w (List.mem_cons_self ..) hP')]

/-- **A preparation keeps a cleaned state clean**: the new wiring carries the prepared wires,
and carries every wire the old one did, except possibly wires of `W`. -/
theorem Wiring.clean_prepW (ω ω' : Wiring m m2) {k : Nat} {W : Fin k → Fin m} (ψ : Bits k → ℂ)
    (hW : ∀ t, ω'.Live (W t)) (hkeep : ∀ w, ω.Live w → ω'.Live w ∨ ∃ t, W t = w)
    (hnew : ∀ w, ω'.Live w → ω.Live w ∨ ∃ t, W t = w)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ω'.clean (prepW m W ψ ρ) = prepW m W ψ (ω.clean ρ) := by
  refine resets_filter_prepW ψ _ _ _ (fun w _ h ↦ ?_) (fun w _ h h' ↦ ?_) (fun w _ h t ht ↦ ?_) ρ
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    intro hl
    rcases hkeep w hl with h2 | ⟨t, rfl⟩
    · exact h h2
    · exact h (hW t)
  · have hl' : ω'.Live w := by simpa using h'
    have hl : ¬ ω.Live w := by simpa using h
    rcases hnew w hl' with h2 | h2
    · exact absurd h2 hl
    · exact h2
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (ht ▸ hW t)

/-- A preparation on fresh extended wires keeps a cleaned state clean. -/
theorem Wiring.clean_rebind (ω : Wiring m m2) {k : Nat} {W2 : Fin k → Fin m2} {W : Fin k → Fin m}
    (hW2 : Function.Injective W2) (hW : Function.Injective W) (hfresh : ∀ t, ω.src (W2 t) = none)
    (ψ : Bits k → ℂ) (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (ω.rebind W2 W hW).clean (prepW m W ψ ρ) = prepW m W ψ (ω.clean ρ) := by
  refine ω.clean_prepW (ω.rebind W2 W hW) ψ (fun t ↦ ⟨W2 t, ω.rebind_src_port hW2 hW t⟩) ?_ ?_ ρ
  · rintro w ⟨f, hf⟩
    by_cases hw : ∃ t, W t = w
    · exact .inr hw
    · left
      refine ⟨f, ?_⟩
      show ω.rebindSrc W2 W f = some w
      cases hp : portOf W2 f with
      | some t => rw [← portOf_some hp, hfresh t] at hf; cases hf
      | none =>
          simp only [Wiring.rebindSrc, hp]
          rw [Wiring.killSrcs_src, hf]
          simp only
          rw [ite_eq_right]
          intro hm
          obtain ⟨t, ht⟩ := List.mem_ofFn.mp hm
          exact hw ⟨t, ht⟩
  · rintro w ⟨f, hf⟩
    change ω.rebindSrc W2 W f = some w at hf
    cases hp : portOf W2 f with
    | some t => simp only [Wiring.rebindSrc, hp] at hf; exact .inr ⟨t, Option.some.inj hf⟩
    | none =>
        simp only [Wiring.rebindSrc, hp] at hf
        exact .inl ⟨f, (ω.killSrcs_src_some hf).2⟩

/-- The source words a wiring relates to extended words lie on carried wires. -/
theorem Wiring.wordsRel_live (ω : Wiring m m2) : ∀ {words2 words : List Word},
    ω.WordsRel words2 words → ∀ v ∈ words, ∃ h : v.2 < m, ω.Live ⟨v.2, h⟩
  | [], [], .nil => fun v hv ↦ by cases hv
  | _ :: _, _ :: _, .cons ⟨_, hu, hv, he⟩ rest => fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hv, ⟨_, he⟩⟩
      · exact ω.wordsRel_live rest x hx

theorem Wiring.offWire_product (ω : Wiring m m2) {words2 words : List Word}
    (h : ω.WordsRel words2 words) (w : Fin m) (hw : ¬ ω.Live w) : OffWire m w (product m words) :=
  WireView.offWire_product words fun v hv ↦ by
    obtain ⟨hlt, hl⟩ := ω.wordsRel_live h v hv
    exact ⟨hlt, fun he ↦ hw (he ▸ hl)⟩

end dead

end FormalRV.Compile.Passes.WireView

