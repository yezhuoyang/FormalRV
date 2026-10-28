import FormalRV.Compile.Register.Block.BlockRegister
import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout
import FormalRV.Compile.CodeBlock.CanonicalLogicalAction
import FormalRV.Compile.CodeBlock.CertifiedCodeBlock

/-!
# Block operators as flat-register Pauli operators

This module identifies the composed block operators with the existing flat-register Pauli interpreter:
`family` and `BlockEncoding.onPort` act on the block family (`onPort_family`), `InventoryPhysicalLayout.blockWires` numbers the
flat wires, and `family_ops`, `onPort_ops`, `onPort_signed` and `onPort_axis` show that they are the
little-endian wire operations.
`declared_intertwines` shows that a certified code block's declared logical operator on any block port
intertwines the composed encoder with the matching flat-register wire operator.
-/

namespace FormalRV.Compile.BlockRegisterOperators

open BlockEncoding BlockRegister SystemTensorPermutation
open FormalRV.BQCode FormalRV.PauliRotation
open scoped Matrix Kronecker BigOperators

noncomputable def family {P : Type} [Fintype P] [DecidableEq P] :
    (count : Nat) → (Fin count → Matrix P P ℂ) → Matrix (Space P count) (Space P count) ℂ
  | 0, _ => 1
  | count + 1, operators => operators 0 ⊗ₖ family count (fun i ↦ operators i.succ)

theorem family_apply (width count : Nat)
    (operators : Fin count → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (row col : Space (Fin (2 ^ width)) count) :
    family count operators row col = ∏ i : Fin count,
      operators i (BlockRegister.blockAt row i) (BlockRegister.blockAt col i) := by
  induction count with
  | zero =>
    cases row
    cases col
    simp only [Fintype.prod_empty]
    rfl
  | succ count ih =>
    rcases row with ⟨r, rs⟩
    rcases col with ⟨c, cs⟩
    simp only [family, Matrix.kronecker_apply, Fin.prod_univ_succ, BlockRegister.blockAt,
      Fin.cases_zero, Fin.cases_succ, ih]

theorem family_one {P : Type} [Fintype P] [DecidableEq P] (count : Nat) :
    family count (fun _ ↦ (1 : Matrix P P ℂ)) = 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change (1 : Matrix P P ℂ) ⊗ₖ family count (fun _ ↦ 1) = _
    rw [ih, Matrix.one_kronecker_one]
    rfl

theorem onPort_family {P : Type} [Fintype P] [DecidableEq P] (A : Matrix P P ℂ)
    (count : Nat) (port : Fin count) :
    BlockEncoding.onPort A count port = family count (fun i ↦ if i = port then A else 1) := by
  induction count with
  | zero => exact Fin.elim0 port
  | succ count ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) port
    · simp [BlockEncoding.onPort, family, family_one]
    · have hz : (0 : Fin (count + 1)) ≠ j.succ := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
      simp [BlockEncoding.onPort, family, ih, hz]

theorem wireEquiv_apply (width count : Nat) (p : Fin count) (i : Fin width) :
    InventoryPhysicalLayout.blockWires width count (p, i) = wire width count p i := by
  apply Fin.ext
  simp [InventoryPhysicalLayout.blockWires, wire, finProdFinEquiv_apply_val, Nat.add_comm]

theorem family_ops (width count : Nat) (f : Nat → Pauli) :
    (family count (fun p ↦ opsMat width (fun i ↦ f (width * p.val + i)))).submatrix
        (index width count).symm (index width count).symm = opsMat (width * count) f := by
  ext row col
  obtain ⟨r, rfl⟩ := (index width count).surjective row
  obtain ⟨c, rfl⟩ := (index width count).surjective col
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, family_apply]
  conv_rhs => rw [← finFunctionFinEquiv.apply_symm_apply (index width count r),
    ← finFunctionFinEquiv.apply_symm_apply (index width count c), opsMat_basis_product]
  have he (p : Fin count) :
      opsMat width (fun i ↦ f (width * p.val + i)) (blockAt r p) (blockAt c p) =
        ∏ i : Fin width, (f (width * p.val + i.val)).toMatrix
          (finFunctionFinEquiv.symm (blockAt r p) i)
          (finFunctionFinEquiv.symm (blockAt c p) i) := by
    simpa only [Equiv.apply_symm_apply] using opsMat_basis_product width
      (fun i ↦ f (width * p.val + i)) (finFunctionFinEquiv.symm (blockAt r p))
        (finFunctionFinEquiv.symm (blockAt c p))
  simp_rw [he]
  let entry := fun x : Fin count × Fin width ↦ (f (width * x.1.val + x.2.val)).toMatrix
    (finFunctionFinEquiv.symm (blockAt r x.1) x.2)
    (finFunctionFinEquiv.symm (blockAt c x.1) x.2)
  change (∏ p, ∏ i, entry (p, i)) = _
  rw [← Fintype.prod_prod_type entry]
  apply Fintype.prod_equiv (InventoryPhysicalLayout.blockWires width count)
  intro ⟨p, i⟩
  rw [wireEquiv_apply, index_bit, index_bit]
  rfl

theorem onPort_ops (width count : Nat) (port : Fin count) (f g : Nat → Pauli)
    (matching : ∀ (p : Fin count) (i : Fin width),
      g (width * p.val + i.val) = if p = port then f i.val else .I) :
    BlockRegister.onPort (opsMat width f) count port = opsMat (width * count) g := by
  unfold BlockRegister.onPort
  rw [onPort_family]
  have he : (fun p : Fin count ↦ if p = port then opsMat width f else 1) =
      (fun p ↦ opsMat width (fun i ↦ g (width * p.val + i))) := by
    funext p
    by_cases hp : p = port
    · rw [if_pos hp]
      apply SystemSurgeryTensor.opsMat_congr
      intro i hi
      exact (matching p ⟨i, hi⟩).trans (if_pos hp) |>.symm
    · rw [if_neg hp, ← opsMat_one width]
      apply SystemSurgeryTensor.opsMat_congr
      intro i hi
      exact (matching p ⟨i, hi⟩).trans (if_neg hp) |>.symm
  rw [he]
  exact family_ops width count g

theorem onPort_smul {P : Type} [Fintype P] [DecidableEq P] (scalar : ℂ)
    (A : Matrix P P ℂ) (count : Nat) (port : Fin count) :
    BlockEncoding.onPort (scalar • A) count port =
      scalar • BlockEncoding.onPort A count port := by
  induction count with
  | zero => exact Fin.elim0 port
  | succ count ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) port
    · simp only [BlockEncoding.onPort, Fin.cases_zero, Matrix.smul_kronecker]
      rfl
    · simp only [BlockEncoding.onPort, Fin.cases_succ, ih, Matrix.kronecker_smul]
      rfl

open SignedPauliMatrix AddressedPauliMatrix

theorem ambient_absent (width n : Nat) (place : Nat → Nat)
    (p : FormalRV.Framework.PauliSem.PauliString) (j : Fin width)
    (h : ∀ i, i < n → place i ≠ j.val) :
    pauliAt (ambient width n place p) j.val = .I := by
  have hf : (List.range n).find? (fun i ↦ place i == j.val) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    simpa using h i (List.mem_range.mp hi)
  simp [pauliAt, ambient, j.isLt, hf]

theorem onPort_signed (width count : Nat) (port : Fin count)
    (p : FormalRV.Framework.PauliSem.PauliString) :
    BlockRegister.onPort (signedMatrix width p) count port =
      signedMatrix (width * count)
        (ambient (width * count) width (fun i ↦ width * port.val + i) p) := by
  unfold signedMatrix
  change (BlockEncoding.onPort (phaseScalar p.phase • _) count port).submatrix _ _ = _
  rw [onPort_smul, Matrix.submatrix_smul]
  change phaseScalar p.phase • BlockRegister.onPort (opsMat width
    (fun i ↦ pauliBQ (pauliAt p i))) count port = phaseScalar p.phase •
      opsMat (width * count) (fun i ↦ pauliBQ
        (pauliAt (ambient (width * count) width (fun j ↦ width * port.val + j) p) i))
  apply congrArg (phaseScalar p.phase • ·)
  apply onPort_ops
  intro block slot
  by_cases hb : block = port
  · subst block
    rw [if_pos rfl, ambient_at (width * count) width _ p slot.val slot.isLt]
    · exact (wire width count port slot).isLt
    · intro j _ h
      omega
  · rw [if_neg hb]
    change pauliBQ (pauliAt (ambient (width * count) width
      (fun j ↦ width * port.val + j) p) (wire width count block slot).val) = .I
    rw [ambient_absent (width * count) width _ p (wire width count block slot)]
    · rfl
    · intro j hj he
      have hw : 0 < width := by omega
      have hd := congrArg (· / width) he
      have hp : port.val = block.val := by
        simpa [wire, Nat.mul_add_div hw, Nat.div_eq_of_lt hj,
          Nat.div_eq_of_lt slot.isLt] using hd
      exact hb (Fin.ext hp.symm)

theorem onPort_axis (width count : Nat) (port : Fin count) (slot : Fin width)
    (kind : FormalRV.PPM.Prog.PKind) :
    BlockRegister.onPort (axisMat width [⟨slot.val, kind⟩]) count port =
      axisMat (width * count) [⟨(wire width count port slot).val, kind⟩] := by
  apply onPort_ops
  intro block i
  by_cases hb : block = port
  · subst block
    simp [kindFn_single, wire]
  · have hn : (wire width count port slot).val ≠ width * block.val + i.val := by
      intro he
      have hw : 0 < width := by omega
      have hd := congrArg (· / width) he
      have hp : port.val = block.val := by
        simpa [wire, Nat.mul_add_div hw, Nat.div_eq_of_lt i.isLt,
          Nat.div_eq_of_lt slot.isLt] using hd
      exact hb (Fin.ext hp.symm)
    simp [kindFn_single, hn, hb]

theorem declared_intertwines (c : CertifiedCodeBlock.Certificate code)
    (count : Nat) (port : Fin count) (slot : Fin code.k) (kind : FormalRV.PPM.Prog.PKind) :
    ∃ p, CodeInterpretation.selectedLogical code kind slot.val = some p ∧
      signedMatrix (code.n * count)
          (ambient (code.n * count) code.n (fun i ↦ code.n * port.val + i) p) *
          (BlockRegister.certificate c.block count).matrix =
        (BlockRegister.certificate c.block count).matrix *
          axisMat (code.k * count) [⟨(wire code.k count port slot).val, kind⟩] := by
  obtain ⟨p, hp, ha⟩ := c.logical_action kind slot
  refine ⟨p, hp, ?_⟩
  have h := BlockRegister.intertwines c.block _ _ ha count port
  rw [onPort_signed, CanonicalLogicalAction.logical_word_axis, onPort_axis] at h
  exact h

#verify_clean family_apply
#verify_clean family_one
#verify_clean onPort_family
#verify_clean wireEquiv_apply
#verify_clean family_ops
#verify_clean onPort_ops
#verify_clean onPort_smul
#verify_clean onPort_signed
#verify_clean onPort_axis
#verify_clean declared_intertwines

end FormalRV.Compile.BlockRegisterOperators
