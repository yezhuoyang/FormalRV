import FormalRV.QParamSpec.GateLocality

/-!
# Classical gate action from a basis row's cell step

A `CellStep` on a gate command says every state supported on the `L` cells lands on the `M` cells. This
module reads that fact at the pure basis state the `L` cells name: with the gate local to those cells and
`M` naming the same wires, `applyNat_eq_of_cellStep` gives the equation `Gate.applyNat g (cells L) =
cells M`. The helpers `cellsFn`, `cellsFn_meets` and `cellStep_meets'` build that basis state. This lets
a basis row feed the reverse bridge in `BasisToCoherent` for a coherent row about the same gate.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail FormalRV.Arithmetic

/-- the basis state a cell list names (seed `false` everywhere else) -/
def cellsFn (L : List (Nat × Bool)) : BasisFn :=
  L.foldl (fun g p => setAt g p.1 p.2) (fun _ => false)

theorem cellsFn_meets (L : List (Nat × Bool)) (hcons : Consistent L) :
    ∀ p ∈ L, cellsFn L p.1 = p.2 := fun p hp =>
  foldl_setAt_eq L _ p.1 p.2 ⟨p, hp, rfl⟩ (fun q hq hqp => hcons q hq p hp hqp)

theorem cellsFn_off (L : List (Nat × Bool)) (q : Nat) (hq : ¬ ∃ p ∈ L, p.1 = q) :
    cellsFn L q = false :=
  foldl_setAt_notMem L _ q (fun p hp he => hq ⟨p, hp, he⟩)

/-- a cell step on a pair channel, read at the basis state its `L` cells name -/
theorem cellStep_meets' {dim : Nat} {C : BaseCom dim} {π : BasisFn → BasisFn}
    (hpair : IsPairChannel dim C π) {L M : List (Nat × Bool)} (h : CellStep dim C L M)
    (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim) (g0 : BasisFn)
    (hg0 : ∀ p ∈ L, g0 p.1 = p.2) : ∀ p ∈ M, π g0 p.1 = p.2 := by
  have hout := h (pureOf dim g0) (satCells_pure_of_meets dim L hL g0 hg0)
  rw [hpair.pure] at hout
  exact meets_of_satCells_pure dim M hM _ hout

/-- **The classical action from the cell step.**  With the gate local to the `L` wires and `M`
naming exactly those wires, the named basis state maps to the named basis state. -/
theorem applyNat_eq_of_cellStep {dim : Nat} (g : Gate) (hwt : Gate.WellTyped dim g)
    (L M : List (Nat × Bool)) (h : CellStep dim (gateCom dim g) L M)
    (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hcons : Consistent L) (hconsM : Consistent M)
    (hgIn : gIn (fun q => ∃ p ∈ L, p.1 = q) g)
    (hwires : ∀ q, (∃ p ∈ L, p.1 = q) ↔ (∃ p ∈ M, p.1 = q)) :
    Gate.applyNat g (cellsFn L) = cellsFn M := by
  funext q
  by_cases hq : ∃ p ∈ M, p.1 = q
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [cellStep_meets' (IsPairChannel.gateCom dim g hwt) h hL hM (cellsFn L)
      (cellsFn_meets L hcons) p hp, cellsFn_meets M hconsM p hp]
  · have hqL : ¬ ∃ p ∈ L, p.1 = q := fun hl => hq ((hwires q).mp hl)
    rw [(WindowLocal.ofGIn _ g hgIn).2 (cellsFn L) q hqL, cellsFn_off L q hqL, cellsFn_off M q hq]

end FormalRV.QParamSpec.Hoare
