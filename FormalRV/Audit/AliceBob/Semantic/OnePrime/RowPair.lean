import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowCols
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimePair

/-!
# The `abOnePrime` row's columns over its amplitude table

This module reads the `abOnePrime` row's two columns as functions of the amplitude table `α`, which
is what the row on a pair of its members takes (`ab_op_pair` of `RowFinal`): the row's `requires`
reads no amplitude table (`abrow_amp_free`, `hr_amp`), the `ensures` leaves exactly this prime's
records `oR` unnamed at every table (`out_rest`), and the two columns are the family columns of the
input labels `L0` and of the output labels `outLabel` over the member encoding `oEnc` (`in_col`,
`out_col`). It follows the lemmas of Gidney2025's `OnePrimeRow/OnePrimePair` that precede its pair
row, whose records `oR`, member encoding `oEnc` and lemma `holds_ampC` on amplitude-free
requirements are used as they are.

The lemmas read this unit's `requires` through `ABNum`, `op_p` and `op_trunc_pos`; neither of the
two bounds that `ABNum` weakens (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`) enters.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Core
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareOnePrimeCoherent (famCol)

/-- the row's `requires` reads no amplitude table -/
theorem abrow_amp_free : Subst.okP gDefs [] [] [] abrow.requires = true := by decide

/-- the row's `requires` holds alike at every amplitude table -/
theorem hr_amp (F : Nat) (c : Ctx) (v : String → Nat)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs (unitFuel F v) (ampC c α) abrow.requires :=
  (holds_ampC _ c α _ abrow_amp_free).mpr hr

/-- the `ensures` leaves exactly this prime's records unnamed -/
theorem out_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) (α : ℕ → ℂ) :
    restWires (v "dim") (Ket.wires gDefs (unitFuel F v) (ampC c α) (ofam oOut)) = oR v := by
  have N := unit_num F c v hv hr
  have h2 := unitFuel_two F v
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  have htr := op_trunc_pos _ h2 c v hv hr
  have g := N.geo
  have := g.rb_top; have := g.recTop_dim
  have hb' := one_prime_band v g; have hrb := rb_ge' v g
  unfold restWires oR
  refine List.filter_congr (fun q hq ↦ ?_)
  rw [List.mem_range] at hq
  simp only [decide_eq_decide]
  constructor
  · intro hno
    by_contra hin
    apply hno
    refine OnePrimeFramed.ofam_wires_of _ _ v hva htr oOut q ?_
    exact (OnePrimeFramed.oOut_mem _ (ampC c α) v hva N (0, 0, 0) (by omega) q).mpr
        ⟨hq, fun h ↦ hin (Or.inl h),
      fun h ↦ hin (Or.inr h)⟩
  · intro hin hm
    obtain ⟨x, hx⟩ := OnePrimeFramed.ofam_wires_sub _ _ oOut q hm
    have := ((OnePrimeFramed.oOut_mem _ (ampC c α) v hva N x (by omega) q).mp hx).2
    rcases hin with h | h
    · exact this.1 h
    · exact this.2 h

/-- the `assumes` family column -/
theorem in_col (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) (α : ℕ → ℂ) :
    Ket.toVec gDefs (unitFuel F v) (ampC c α) (v "dim") (ofam oIn) =
      famCol (v "dim") (OS v) (oEnc v) (L0 TB v (dAf TB v)) α := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [ofam_vector _ _ v hva oIn oIn_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [OnePrimeFramed.in_basis _ (ampC c α) TB v hva hT N x (by have := fuel_room F v; omega)
    ((mem_OS v x).mp hx).1, ← L0_eq TB v N hp x]
  simp only [oamp, oEnc, ampC_lookup]

/-- the `ensures` family column -/
theorem out_col (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) (α : ℕ → ℂ) :
    Ket.toVec gDefs (unitFuel F v) (ampC c α) (v "dim") (ofam oOut) =
      famCol (v "dim") (OS v) (oEnc v) (outLabel TB v) α := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [ofam_vector _ _ v hva oOut oOut_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [OnePrimeFramed.out_basis _ (ampC c α) TB v hva hT (by omega) N x (fuel_room F v)
      ((mem_OS v x).mp hx).1
    (op_trunc_pos _ (unitFuel_two F v) c v hv hr)]
  simp only [oamp, oEnc, ampC_lookup, outLabel]

#verify_clean abrow_amp_free
#verify_clean hr_amp
#verify_clean out_rest
#verify_clean in_col
#verify_clean out_col

end FormalRV.Audit.AliceBob.Semantic.OnePrime
