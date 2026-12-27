import FormalRV.QParamSpecPPM.GateDictionary.SignedProductExchange
import FormalRV.QParamSpecPPM.GateDictionary.AxisProductCommute

/-!
# Soundness of the symbolic Pauli exchange decision

This module proves the symbolic merger's actual exchange decision sound. Distinct-wire witnesses are
evaluated at the current parameter and array environment (`DistinctValid`, `knownDistinct_sound`,
`sameWire_sound`), and an undecidable cross-factor pair is never guessed (`anti`, `factorAnti_sound`).
Signed product exchange handles even numbers of anticommutations as well as factorwise commuting products
(`factor_exchange`, `DataAxis`, `axes_commute`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SymbolicPauliExchange

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.PPM.Prog FormalRV.Descent FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.PauliAlgebra
open FormalRV.QParamSpecPPM.SignedProductExchange

def DistinctValid (ds : DistinctWires) (env : VarEnv) (ae : ArrEnv) : Prop :=
  ∀ p ∈ ds, p.1.eval env ae ≠ p.2.eval env ae

theorem knownDistinct_sound {ds : DistinctWires} {env : VarEnv} {ae : ArrEnv}
    (hd : DistinctValid ds env ae) (a b : GExpr) (h : knownDistinct ds a b = true) :
    a.eval env ae ≠ b.eval env ae := by
  obtain ⟨⟨x,y⟩, hp, hx⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hd _ hp
  · exact Ne.symm (hd _ hp)

/-- Both registers are source data registers. Other register combinations need
their own explicit physical namespace-disjointness contract. -/
theorem sameWire_sound {ds : DistinctWires} {env : VarEnv} {ae : ArrEnv}
    (hd : DistinctValid ds env ae) (a b : PFactorS)
    (ha : a.reg = .q) (hb : b.reg = .q) (v : Bool)
    (h : sameWireD? ds a b = some v) :
    v = (a.qubit.eval env ae == b.qubit.eval env ae) := by
  unfold sameWireD? at h
  rw [ha, hb] at h
  change (if a.qubit == b.qubit then some true
    else if closedE a.qubit && closedE b.qubit then
      some (a.qubit.eval [] [] == b.qubit.eval [] [])
    else if knownDistinct ds a.qubit b.qubit then some false else none) = some v at h
  cases he : a.qubit == b.qubit with
  | true =>
    have heq : a.qubit = b.qubit := beq_iff_eq.mp he
    simpa only [he, ite_true, Option.some.injEq, heq, beq_self_eq_true] using! h.symm
  | false =>
    simp only [he, Bool.false_eq_true, ite_false] at h
    cases hc : closedE a.qubit && closedE b.qubit with
    | true =>
      have hclosed : closedE a.qubit = true ∧ closedE b.qubit = true := by
        simpa only [Bool.and_eq_true] using! hc
      have hca := hclosed.1
      have hcb := hclosed.2
      have hA := closedE_eval a.qubit hca env ae
      have hB := closedE_eval b.qubit hcb env ae
      simpa only [hc, ite_true, Option.some.injEq, hA, hB] using! h.symm
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h
      cases hk : knownDistinct ds a.qubit b.qubit with
      | false => simp only [hk, Bool.false_eq_true, ite_false] at h; contradiction
      | true =>
        have hn := knownDistinct_sound hd a.qubit b.qubit hk
        simpa only [hk, ite_true, Option.some.injEq, beq_eq_false_iff_ne.mpr hn] using! h.symm

def anti (env : VarEnv) (ae : ArrEnv) (a b : PFactorS) : Bool :=
  if a.kind == b.kind then false else a.qubit.eval env ae == b.qubit.eval env ae

theorem factorAnti_sound {ds : DistinctWires} {env : VarEnv} {ae : ArrEnv}
    (hd : DistinctValid ds env ae) (a b : PFactorS)
    (ha : a.reg = .q) (hb : b.reg = .q) (v : Bool)
    (h : factorAntiD? ds a b = some v) : v = anti env ae a b := by
  cases hk : a.kind == b.kind with
  | true => simpa only [factorAntiD?, hk, ite_true, Option.some.injEq, anti] using! h.symm
  | false =>
    simp only [factorAntiD?, hk, Bool.false_eq_true, ite_false] at h
    simpa only [anti, hk, Bool.false_eq_true, ite_false] using! sameWire_sound hd a b ha hb v h

theorem pauli_anticommutes (a b : PKind) (h : a ≠ b) :
    GateDictionary.pauliMatrix a * GateDictionary.pauliMatrix b =
      -(GateDictionary.pauliMatrix b * GateDictionary.pauliMatrix a) := by
  cases a <;> cases b <;> try contradiction
  all_goals simp only [GateDictionary.pauliMatrix]
  · exact σx_mul_σy_eq_neg
  · exact σx_mul_σz_eq_neg
  · rw [σx_mul_σy_eq_neg]; exact (neg_neg _).symm
  · exact σy_mul_σz_eq_neg
  · rw [σx_mul_σz_eq_neg]; exact (neg_neg _).symm
  · rw [σy_mul_σz_eq_neg]; exact (neg_neg _).symm

def wire (env : VarEnv) (ae : ArrEnv) (off : Nat) (a : PFactorS) : Nat :=
  a.reg.offset off + a.qubit.eval env ae

noncomputable def matrix (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (a : PFactorS) : Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ :=
  pad_u dim (wire env ae off a) (GateDictionary.pauliMatrix a.kind)

theorem factor_exchange (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (a b : PFactorS) (ha : a.reg = .q) (hb : b.reg = .q) :
    matrix dim env ae off a * matrix dim env ae off b =
      twist (anti env ae a b) (matrix dim env ae off b * matrix dim env ae off a) := by
  by_cases hk : a.kind = b.kind
  · simp only [anti, hk, beq_self_eq_true, ite_true, twist, Bool.false_eq_true, ite_false, matrix]
    exact AxisProductCommute.same_kind _ _ _ _
  · have hk' : (a.kind == b.kind) = false := beq_eq_false_iff_ne.mpr hk
    simp only [anti, hk', Bool.false_eq_true, ite_false]
    by_cases hq : a.qubit.eval env ae = b.qubit.eval env ae
    · have hw : wire env ae off a = wire env ae off b := by simp only [wire, ha, hb, hq]
      simp only [hq, beq_self_eq_true, twist, ite_true, matrix, hw]
      rw [pad_u_mul_pad_u, pad_u_mul_pad_u, pauli_anticommutes _ _ hk, pad_u_neg]
    · have hq' : (a.qubit.eval env ae == b.qubit.eval env ae) = false :=
        beq_eq_false_iff_ne.mpr hq
      simp only [hq', twist, Bool.false_eq_true, ite_false, matrix]
      exact pad_u_disjoint_comm' _ _ _ _ _ (by simp only [wire, ha, hb, PReg.offset]; omega)

structure DataAxis (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (P : List PFactorS) : Prop where
  quantum : ∀ f ∈ P, f.reg = .q
  distinct : (P.map (wire env ae off)).Nodup
  bounded : ∀ f ∈ P, wire env ae off f < dim

/-- The actual optional symbolic parity checker implies matrix commutation for
arbitrary valid source axes, including even anticommutation across overlapping axes. -/
theorem axes_commute (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (ds : DistinctWires) (hd : DistinctValid ds env ae) :
    RotMergeSoundness.AxesCommute ds (DataAxis dim env ae off) dim env ae off := by
  intro r s hr hs hc
  have hp : commutesD? ds r.axis s.axis = some true := by
    simpa only [commutesDExact, beq_iff_eq] using! hc
  have ht := checked_products (factorAntiD? ds) (anti env ae) r.axis s.axis
    (fun f hf g hg v hv => factorAnti_sound hd f g (hr.quantum f hf) (hs.quantum g hg) v hv) hp
  have he := products (matrix dim env ae off) (matrix dim env ae off) (anti env ae)
    r.axis s.axis (fun f hf g hg => factor_exchange dim env ae off f g
      (hr.quantum f hf) (hs.quantum g hg))
  rw [ht] at he
  simp only [twist, Bool.false_eq_true, ite_false] at he
  have hx := GateDictionary.rotSym_axis_dictionary dim env ae off r hr.distinct hr.bounded
  have hy := GateDictionary.rotSym_axis_dictionary dim env ae off s hs.distinct hs.bounded
  have h : Dictionary.revPerm dim *
      (axisMat dim (r.eval env ae off).axis * axisMat dim (s.eval env ae off).axis) *
        Dictionary.revPerm dim = Dictionary.revPerm dim *
      (axisMat dim (s.eval env ae off).axis * axisMat dim (r.eval env ae off).axis) *
        Dictionary.revPerm dim := by
    rw [← Dictionary.revPerm_conj_mul, ← Dictionary.revPerm_conj_mul, hx, hy]
    exact he
  have hh := congrArg (fun N => Dictionary.revPerm dim * N * Dictionary.revPerm dim) h
  simpa only [Dictionary.revPerm_conj_conj] using! hh

#verify_clean knownDistinct_sound
#verify_clean factorAnti_sound
#verify_clean factor_exchange
#verify_clean axes_commute

end FormalRV.QParamSpecPPM.SymbolicPauliExchange
