import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareInverse

/-!
# The comparator's coherent pair channel and overflow phase

This module proves the comparator's channel. `compareCommand` is the source's forward computation, carry
phase and descending measured inverse; `compare_pair` is its full coherent pair channel; the forward gates
reach the classical post-state (`prop_classical`, `forward_classical`) and the final carry is the adder's
carry, also for arbitrary spectator wires (`final_carry_classical`, `carry_overflow`). The main result
`compare_family` shows that an arbitrary coherent family acquires exactly the source's overflow phase
(`comparisonPhase`), with a record mixture independent of both operands and the amplitudes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareCompareSweep

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.GidneyInPlace.GateReversible
open HoareForwardSource
open PPRelease (lamCZ)
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra

noncomputable def markCom (dim carry flag : Nat) : BaseCom dim :=
  .useq (.embedU (BaseUCom.CNOT carry flag))
    (.useq (.embedU (BaseUCom.Rz (-Real.pi) flag)) (.embedU (BaseUCom.CNOT carry flag)))

theorem mark_pair (dim carry flag : Nat) (hc : carry < dim) (hf : flag < dim)
    (hne : carry ≠ flag) (f g : Nat → Bool) (hf0 : f flag = false) (hg0 : g flag = false) :
    c_eval (markCom dim carry flag) (outerOf dim f g) =
      (if f carry = g carry then (1 : ℂ) else -1) • outerOf dim f g := by
  change c_eval (.embedU (BaseUCom.CNOT carry flag))
    (c_eval (.embedU (BaseUCom.Rz (-Real.pi) flag))
      (c_eval (.embedU (BaseUCom.CNOT carry flag)) (outerOf dim f g))) = _
  rw [embedU_CNOT_pair dim carry flag hc hf hne, one_smul,
    embedU_Rz_pair dim flag hf, c_eval_smul,
    embedU_CNOT_pair dim carry flag hc hf hne, one_smul]
  have undo (u : Nat → Bool) :
      update (update u flag (xor (u flag) (u carry))) flag
        (xor ((update u flag (xor (u flag) (u carry))) flag)
          ((update u flag (xor (u flag) (u carry))) carry)) = u :=
    applyNat_CX_involution carry flag hne u
  rw [undo, undo, update_eq, update_eq, hf0, hg0, Bool.false_xor,
    Bool.false_xor, zpair_sign]

/-- The source's forward computation, carry phase and descending measured inverse. -/
noncomputable def compareCommand (dim off n cb : Nat) : BaseCom dim :=
  .useq (gateCom dim (forwardAt off (n - 2)))
    (.useq (markCom dim (off + (3 * (n - 1) + 2)) (off + (3 * n + 2)))
      (releasePrefix dim off n cb n))

def finalCarry (n : Nat) (f : Nat → Bool) : Bool :=
  Gate.applyNat (forwardGate (n - 2)) f (3 * (n - 1) + 2)

theorem forwardAt_value (off j : Nat) (f : Nat → Bool) (q : Nat) :
    Gate.applyNat (forwardAt off j) f (off + q) =
      Gate.applyNat (forwardGate j) (fun i ↦ f (off + i)) q := by
  rw [forwardAt_eq, FormalRV.Shor.ProgramAdapters.CircGateBridge.gateShift_eq_shiftGate]
  simpa only [Nat.add_comm] using! FormalRV.Arithmetic.applyNat_shiftGate_at
    off (forwardGate j) f q

/-- The full coherent pair channel; the arithmetic carry is identified separately. -/
theorem compare_pair (dim off n cb : Nat) (hn : 2 ≤ n)
    (hcb : off + (3 * n + 3) ≤ cb) (hd : cb + n ≤ dim)
    (f g : Nat → Bool)
    (hfq : ∀ i < n, f (off + (3 * i + 2)) = false)
    (hgq : ∀ i < n, g (off + (3 * i + 2)) = false)
    (hfr : ∀ k < n, f (cb + k) = false) (hgr : ∀ k < n, g (cb + k) = false)
    (hff : f (off + (3 * n + 2)) = false) (hgf : g (off + (3 * n + 2)) = false) :
    c_eval (compareCommand dim off n cb) (outerOf dim f g) =
      (if finalCarry n (fun q ↦ f (off + q)) = finalCarry n (fun q ↦ g (off + q))
        then (1 : ℂ) else -1) •
        ((1 / 2 : ℂ) ^ n • mix dim (releaseRecords n cb n) (outerOf dim f g)) := by
  have hgeom := forwardAt_geometry dim off (n - 2) (by omega)
  have hloc := WindowLocal.ofGIn _ _ hgeom.2
  have flag (u : Nat → Bool) :
      Gate.applyNat (forwardAt off (n - 2)) u (off + (3 * n + 2)) = u (off + (3 * n + 2)) :=
    hloc.2 u _ (by omega)
  change c_eval (releasePrefix dim off n cb n)
    (c_eval (markCom dim (off + (3 * (n - 1) + 2)) (off + (3 * n + 2)))
      (c_eval (gateCom dim (forwardAt off (n - 2))) (outerOf dim f g))) = _
  rw [gateCom_pair dim _ hgeom.1, one_smul,
    mark_pair dim _ _ (by omega) (by omega) (by omega) _ _
      (by rw [flag]; exact hff) (by rw [flag]; exact hgf), c_eval_smul,
    forward_inverse_pair dim off n cb hn hcb hd f g hfq hgq hfr hgr]
  simp only [forwardAt_value, finalCarry]
  rfl

/-- Transport the existing gate prefix to the maintained classical post-state. -/
theorem prop_classical : ∀ (m : Nat) (f : Nat → Bool),
    Gate.applyNat (propGate m) f = gidney_propagation_post_state m f
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, f => by
      rw [propGate, applyNat_ascGate_succ]
      change Gate.applyNat (interiorGate (m + 1)) (Gate.applyNat (propGate (m + 1)) f) = _
      rw [prop_classical (m + 1) f]
      rfl

theorem forward_classical (n : Nat) (hn : 2 ≤ n) (f : Nat → Bool) :
    Gate.applyNat (forwardGate (n - 2)) f = gidney_forward_faithful_full_post_state n f := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, forwardGate, Gate.applyNat, prop_classical]
  rfl

/-- The final carry is the existing adder carry, also for arbitrary spectator wires. -/
theorem final_carry_classical (n a b : Nat) (hn : 2 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (f : Nat → Bool)
    (hread : ∀ i < n, f (3 * i) = a.testBit i)
    (htgt : ∀ i < n, f (3 * i + 1) = b.testBit i)
    (hcar : ∀ i < n, f (3 * i + 2) = false) :
    finalCarry n f = Adder.carry false n a.testBit b.testBit := by
  have hn2 : n - 2 + 2 = n := by omega
  have hloc := WindowLocal.ofGIn _ _ (forward_geometry (3 * n) (n - 2) (by omega)).2
  have he : ∀ q, q < 3 * (n - 2 + 2) → f q = adder_input_F n a b q := by
    simpa only [hn2] using! FormalRV.Examples.MeasAdder.Spec.encoding_agrees_on_band
      (n - 2) a b f (by simpa only [hn2] using! hread)
        (by simpa only [hn2] using! htgt) (by simpa only [hn2] using! hcar)
  unfold finalCarry
  rw [hloc.1 f (adder_input_F n a b) he _ (by omega), forward_classical n hn]
  have h := (Gidney.post_last_bit_invariant_holds n a b hn ha hb) (n - 1) (by omega)
  simpa only [carry_idx, show n - 1 + 1 = n by omega] using! h.1

theorem carry_overflow (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Adder.carry false n a.testBit b.testBit = decide (2 ^ n ≤ a + b) := by
  have hsum := Adder.sumfb_eq_testBit_add a b n
  simp only [Adder.sumfb, Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb,
    Bool.xor_false] at hsum
  rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
  have hp : 0 < 2 ^ n := by positivity
  by_cases h : 2 ^ n ≤ a + b
  · have hdiv : (a + b) / 2 ^ n = 1 := (Nat.div_eq_iff hp).mpr (by simp only [one_mul]; omega)
    simp [hdiv, h]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [h]

theorem final_carry_overflow (n a b : Nat) (hn : 2 ≤ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (f : Nat → Bool)
    (hread : ∀ i < n, f (3 * i) = a.testBit i)
    (htgt : ∀ i < n, f (3 * i + 1) = b.testBit i)
    (hcar : ∀ i < n, f (3 * i + 2) = false) :
    finalCarry n f = decide (2 ^ n ≤ a + b) := by
  rw [final_carry_classical n a b hn ha hb f hread htgt hcar, carry_overflow n a b ha hb]

def comparisonPhase (n a b : Nat) : ℂ := if 2 ^ n ≤ a + b then -1 else 1

/-- An arbitrary coherent family acquires precisely the source's overflow phase.
The record mixture is independent of both operands and the amplitudes. -/
theorem compare_family {ι : Type} (dim off n cb : Nat) (hn : 2 ≤ n)
    (hcb : off + (3 * n + 3) ≤ cb) (hd : cb + n ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (a b : ι → Nat) (F : ι → Nat → Bool)
    (hF : ∀ x ∈ S, a x < 2 ^ n ∧ b x < 2 ^ n ∧
      (∀ i < n, F x (off + (3 * i)) = (a x).testBit i ∧
        F x (off + (3 * i + 1)) = (b x).testBit i ∧ F x (off + (3 * i + 2)) = false) ∧
      (∀ k < n, F x (cb + k) = false) ∧ F x (off + (3 * n + 2)) = false) :
    c_eval (compareCommand dim off n cb) (superOf dim S α F) =
      (1 / 2 : ℂ) ^ n • mix dim (releaseRecords n cb n)
        (superOf dim S (fun x ↦ α x * comparisonPhase n (a x) (b x)) F) := by
  classical
  let M : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim (releaseRecords n cb n)
      map_add' := mix_add dim _
      map_smul' := fun z ρ ↦ mix_smul dim _ z ρ }
  change c_eval (compareCommand dim off n cb) (superOf dim S α F) =
    (1 / 2 : ℂ) ^ n • M (superOf dim S (fun x ↦ α x * comparisonPhase n (a x) (b x)) F)
  simp only [superOf, c_eval_finset_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hax, hbx, hfx, hrx, hflagx⟩ := hF x hx
  obtain ⟨hay, hby, hfy, hry, hflagy⟩ := hF y hy
  rw [c_eval_smul, compare_pair dim off n cb hn hcb hd (F x) (F y)
    (fun i hi ↦ (hfx i hi).2.2) (fun i hi ↦ (hfy i hi).2.2) hrx hry hflagx hflagy,
    final_carry_overflow n (a x) (b x) hn hax hbx (fun q ↦ F x (off + q))
      (fun i hi ↦ (hfx i hi).1) (fun i hi ↦ (hfx i hi).2.1) (fun i hi ↦ (hfx i hi).2.2),
    final_carry_overflow n (a y) (b y) hn hay hby (fun q ↦ F y (off + q))
      (fun i hi ↦ (hfy i hi).1) (fun i hi ↦ (hfy i hi).2.1) (fun i hi ↦ (hfy i hi).2.2)]
  simp only [map_smul, comparisonPhase, star_mul, smul_smul]
  change _ = _ • mix dim (releaseRecords n cb n) (outerOf dim (F x) (F y))
  by_cases hpx : 2 ^ n ≤ a x + b x <;> by_cases hpy : 2 ^ n ≤ a y + b y <;>
    simp [hpx, hpy] <;> module

#verify_clean prefix_inverse_pair
#verify_clean release_as_source_loop
#verify_clean compare_pair
#verify_clean final_carry_overflow
#verify_clean compare_family

end FormalRV.Audit.Gidney2025.HoareCompareSweep
