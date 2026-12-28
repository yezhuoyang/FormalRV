import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowBlock
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall2
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Rel2

/-!
# The `abOnePrime` row's columns are the master family

This module shows that, under the `abOnePrime` row's `requires` at the unit's fuel `unitFuel`, the
row's two columns are the master family of the unit's body: the `assumes` column is the family of
input labels `L0` (`in_density`) and names every wire (`in_names_all`), and the `ensures` column is
the family of output labels `outLabel` (`out_density`). `L0_eq` shows that the input label clears
the given records it names, `unit_num` reads the `requires` as the scalar facts `ABNum`, and
`fuel_room` bounds the unit's fuel from below. It follows the lemmas of Gidney2025's
`OnePrimeRow/OnePrimeRowFinal` that precede its row (`L0_eq`, `unit_num`, `fuel_room`, `in_density`,
`out_density`, `in_names_all`).

The row's columns are Gidney2025's (`abrow_assumes_ofam`, `abrow_ensures_ofam`), so the family
`ofam`, its members `OS`, amplitudes `oamp`, labels `L0`, `outLabel` and member-by-member vector
`ofam_vector` are used as they are. The lemmas here read this unit's `requires` through `ABNum`,
`op_p` and `op_trunc_pos`; neither of the two bounds that `ABNum` weakens (`W3a*w3 ≤ cl + 1`,
`ell ≤ W4*w4`) enters.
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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open HoareLoop3Coherent (givenW)

/-- the input label clears the given records it names -/
theorem L0_eq (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i"))
    (x : Nat × Nat × Nat) :
    L0 TB v (dAf TB v) x = oneLab v [] x.1 x.2.1 (dAf TB v x.2.1) x.2.2 0 0 := by
  funext q
  unfold L0 oneLab
  by_cases hq : q ∈ givenW (w3v TB v)
  · have g := N.geo
    have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
    have := g.help_addr; have := g.addr_top; have := g.top_cb; have := g.rb_top
    have hb := one_prime_band v g; have hrb := rb_ge' v g
    have h3 : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
    have h4 : cb4 v ≤ v "cb" + pW v := by unfold pW cb4 cb3 cb2; omega
    have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
    have hbd := w3_given4 TB v N hp q hq
    simp only [hq, Nat.zero_testBit, List.not_mem_nil, ↓reduceIte]
    rcases hbd with h | h <;> simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · simp only [hq, List.not_mem_nil, ↓reduceIte]

/-- the scalar facts of the unit's `requires`, at the unit's fuel -/
theorem unit_num (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) : ABNum v :=
  ab_num (unitFuel F v - 1) c v hv (by
    rw [Nat.sub_add_cancel (by have := unitFuel_two F v; omega)]; exact hr)

/-- the unit's fuel covers the value functions the row's columns call -/
theorem fuel_room (F : Nat) (v : String → Nat) :
    2 * v "i" + v "W1" + v "w1" + v "w4" + 21 ≤ unitFuel F v := by
  unfold unitFuel opFuel ovh; omega

/-- the `assumes` column is the master family before the body -/
theorem in_density (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) :
    Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oIn) *
        (Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oIn))ᴴ =
      superOf (v "dim") (OS v) (oamp c v) (L0 TB v (dAf TB v)) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  rw [ofam_vector _ c v hv oIn oIn_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  rw [L0_eq TB v N hp x]
  exact OnePrimeFramed.in_basis _ c TB v hv hT N x (by have := fuel_room F v; omega)
      ((mem_OS v x).mp hx).1

/-- the `ensures` column is the master family after the body -/
theorem out_density (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) :
    Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oOut) *
        (Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oOut))ᴴ =
      superOf (v "dim") (OS v) (oamp c v) (outLabel TB v) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  rw [ofam_vector _ c v hv oOut oOut_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact OnePrimeFramed.out_basis _ c TB v hv hT (by omega) N x (fuel_room F v)
      ((mem_OS v x).mp hx).1
    (op_trunc_pos _ (unitFuel_two F v) c v hv hr)

/-- the `assumes` names every wire -/
theorem in_names_all (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) :
    restWires (v "dim") (Ket.wires gDefs (unitFuel F v) c (ofam oIn)) = [] := by
  have N := unit_num F c v hv hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (OnePrimeFramed.ofam_wires_of _ c v hv (op_trunc_pos _ (unitFuel_two F v) c v hv hr) oIn
      q
    (OnePrimeFramed.oIn_covers _ c v hv N (0, 0, 0) (by have := unitFuel_two F v; omega) q hlt))

#verify_clean L0_eq
#verify_clean unit_num
#verify_clean in_density
#verify_clean out_density
#verify_clean in_names_all

end FormalRV.Audit.AliceBob.Semantic.OnePrime
