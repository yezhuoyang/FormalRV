import FormalRV.Resource.Runtime.Compose
import FormalRV.Resource.Runtime.LongestPath

/-!
# Runtime certificates: the formula corrections, as theorems

The proposed layer formula `B = min_s Σ_j max_{v ∈ L_j} τ(v)` prices a *synchronized*
execution: each layer starts when the previous one has finished. It is a valid bound (a barrier
chain of layer units, `layered_bound`), but it is not the earliest-start makespan, and it must
not be conflated with it (`barrier_is_not_asynchronous`). The minimum ranges only over
certificates of the same program (`Certifies`), so a schedule that leaves out the expensive
alternative of a branch is not a candidate (`static_branch_worst_case`), and the bound of a
static schedule is a `min_s max_outcome` (`minmax_ge_maxmin`, strict on the two-branch example).
A zero-duration event still orders its successors; a record is not read before its writer
finishes; a factory's carried offset cannot be forgotten at a unit boundary; the best bound is
defined only for a nonempty set of certified bounds.
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime.Regressions

open FormalRV.Resource.Runtime

/-- A certificate of a program: exactly its events, in program order, and valid. -/
def Certifies (c : Contract) (ready : List ℕ) (events : List Event) (ts : List Timed) : Prop :=
  ts.map Timed.ev = events ∧ Valid c ready ts

/-! ## §1. Barrier layers are not the asynchronous makespan

Services (`twoChainContract`, `LongestPath`): ideal, a 10-tick service and a 1-tick service; no caps,
no factories. -/

def a₁ : Event := { quantum := [0], service := 1 }
def a₂ : Event := { quantum := [0], service := 2 }
def b₁ : Event := { quantum := [1], service := 2 }
def b₂ : Event := { quantum := [1], service := 1 }

/-- Two independent chains: wire 0 takes (10, 1), wire 1 takes (1, 10). -/
def chains : List Event := [a₁, a₂, b₁, b₂]

/-- Asynchronous starts: each chain runs on its own. -/
def asyncCert : List Timed := [⟨a₁, 0, 0⟩, ⟨a₂, 10, 0⟩, ⟨b₁, 0, 0⟩, ⟨b₂, 1, 0⟩]

/-- Two synchronized layers {a₁, b₁}, {a₂, b₂}: the second starts after the slowest of the first. -/
def layeredCert : List Timed := [⟨a₁, 0, 0⟩, ⟨a₂, 10, 0⟩, ⟨b₁, 0, 0⟩, ⟨b₂, 10, 0⟩]

theorem valid_of_checks {c : Contract} {ts : List Timed} (_hnone : c.factory = none)
    (hd : ∀ a ∈ ts, c.declares a.ev) (hdeps : DepsOK c ts) (hcap : capAtStarts c ts = true)
    (hreq : requests c ts = []) : Valid c [] ts :=
  ⟨hd, hdeps, capOK_of_capAtStarts hcap, by rw [hreq]; exact ⟨by simp, List.Pairwise.nil⟩,
   fun _ => hreq⟩

theorem async_certifies : Certifies twoChainContract [] chains asyncCert :=
  ⟨rfl, valid_of_checks rfl (by decide) (by decide) (by decide) (by decide)⟩

theorem layered_certifies : Certifies twoChainContract [] chains layeredCert :=
  ⟨rfl, valid_of_checks rfl (by decide) (by decide) (by decide) (by decide)⟩

theorem async_makespan : makespan twoChainContract asyncCert = 11 := by decide
theorem layered_makespan : makespan twoChainContract layeredCert = 20 := by decide

/-- No certificate of the two chains beats 11: chain 0 alone takes 10 + 1. -/
theorem chains_lower_bound {ts : List Timed} (h : Certifies twoChainContract [] chains ts) :
    11 ≤ makespan twoChainContract ts := by
  obtain ⟨hev, hv⟩ := h
  have hlen : ts.length = 4 := by simpa [chains] using! congrArg List.length hev
  have h₁ : ts[0].ev = a₁ := by
    have := List.getElem_of_eq hev (by simp [hlen] : 0 < (ts.map Timed.ev).length)
    simpa [chains] using! this
  have h₂ : ts[1].ev = a₂ := by
    have := List.getElem_of_eq hev (by simp [hlen] : 1 < (ts.map Timed.ev).length)
    simpa [chains] using! this
  have hconf : ts[0].ev.Conflicts ts[1].ev := by rw [h₁, h₂]; decide
  have hdep := (List.pairwise_iff_getElem.mp hv.deps) 0 1 (by omega) (by omega) (by omega) hconf
  have h1lt : 1 < ts.length := by omega
  have hfin := finish_le_makespan twoChainContract (List.getElem_mem h1lt)
  have hd₁ : twoChainContract.dur ts[0].ev = 10 := by rw [h₁]; rfl
  have hd₂ : twoChainContract.dur ts[1].ev = 1 := by rw [h₂]; rfl
  simp only [finish, hd₁, hd₂] at hdep hfin
  omega

/-- **The barrier formula is not the asynchronous makespan.** Both are valid certificates of
the same program; the synchronized layers take 20 ticks, the asynchronous optimum 11. -/
theorem barrier_is_not_asynchronous :
    makespan twoChainContract asyncCert = 11 ∧ makespan twoChainContract layeredCert = 20 ∧
      (∀ ts, Certifies twoChainContract [] chains ts → 11 ≤ makespan twoChainContract ts) :=
  ⟨async_makespan, layered_makespan, fun _ h => chains_lower_bound h⟩

/-! ## §2. The layered formula is a barrier chain -/

/-- A layer as a unit: every event starts at the layer's start. -/
def layerUnit (layer : List Event) : List Timed := layer.map (fun e => ⟨e, 0, 0⟩)

/-- The width of a layer: its slowest event. -/
def width (c : Contract) (layer : List Event) : ℕ := (layer.map c.dur).foldr max 0

theorem makespan_layerUnit (c : Contract) (layer : List Event) :
    makespan c (layerUnit layer) = width c layer := by
  simp [makespan, layerUnit, width, List.map_map, Function.comp_def, finish]

/-- **The proposed formula, made sound.** Events listed layer by layer, no two events of a
layer in conflict, and each capped service within its cap in every layer: starting each layer
when the previous one has finished is a valid schedule of length `Σ_j max_{v∈L_j} τ(v)`. It is
an upper bound; `barrier_is_not_asynchronous` shows it is not the earliest-start makespan. -/
theorem layered_bound (c : Contract) (hnone : c.factory = none) :
    ∀ (layers : List (List Event)),
      (∀ L ∈ layers, ∀ e ∈ L, c.declares e) →
      (∀ L ∈ layers, L.Pairwise (fun a b => ¬ a.Conflicts b)) →
      (∀ L ∈ layers, capAtStarts c (layerUnit L) = true) →
      (∀ L ∈ layers, ∀ e ∈ L, c.ccz e = false) →
      ChainOK c [] (layers.map (fun L => (layerUnit L, width c L, []))) ∧
        chainTicks (layers.map (fun L => (layerUnit L, width c L, []))) =
          (layers.map (width c)).sum
  | [], _, _, _, _ => ⟨trivial, rfl⟩
  | L :: rest, hd, hpw, hcap, hccz => by
    obtain ⟨hok, hsum⟩ := layered_bound c hnone rest (fun L' h => hd L' (by simp [h]))
      (fun L' h => hpw L' (by simp [h])) (fun L' h => hcap L' (by simp [h]))
      (fun L' h => hccz L' (by simp [h]))
    have hreq : requests c (layerUnit L) = [] := by
      rw [requests, List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      simp [hccz L (by simp) e he]
    have hvalid : Valid c [] (layerUnit L) := by
      refine ⟨fun a ha => ?_, ?_, capOK_of_capAtStarts (hcap L (by simp)), ?_, fun _ => hreq⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        exact hd L (by simp) e he
      · unfold DepsOK layerUnit
        rw [List.pairwise_map]
        exact (hpw L (by simp)).imp (fun hn hc => absurd hc hn)
      · rw [hreq]; exact ⟨by simp, List.Pairwise.nil⟩
    refine ⟨⟨hvalid, le_of_eq (makespan_layerUnit c L), ⟨rfl, fun f => by simp, ?_⟩, hok⟩, ?_⟩
    · rw [hreq]; simp
    · simp only [List.map_cons, chainTicks, List.sum_cons, hsum]

/-! ## §3. Branches: the minimum is over certificates of the same program -/

/-- A measurement writes record 0; two guarded alternatives on separate wires read it. -/
def branchContract : Contract :=
  { tickNs := 1, services := [Contract.ideal, { ticks := 1 }, { ticks := 100 }], factory := none }

def meas : Event := { quantum := [0], writes := [0], service := 0 }
def cheap : Event := { quantum := [1], reads := [0], service := 1 }
def costly : Event := { quantum := [2], reads := [0], service := 2 }

/-- Both alternatives are reserved: the certificate covers every event of the program. -/
def branchProgram : List Event := [meas, cheap, costly]

theorem reserved_certifies :
    Certifies branchContract [] branchProgram [⟨meas, 0, 0⟩, ⟨cheap, 0, 0⟩, ⟨costly, 0, 0⟩] :=
  ⟨rfl, valid_of_checks rfl (by decide) (by decide) (by decide) (by decide)⟩

/-- **A static schedule pays the worse alternative.** Every certificate of the program, the one
that leaves out the costly alternative included, has makespan at least 100: a schedule that
covers only the cheap alternative (makespan 1) is not a certificate of this program. -/
theorem static_branch_worst_case {ts : List Timed}
    (h : Certifies branchContract [] branchProgram ts) : 100 ≤ makespan branchContract ts := by
  obtain ⟨hev, -⟩ := h
  have hmem : costly ∈ ts.map Timed.ev := by rw [hev]; simp [branchProgram]
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  have := finish_le_makespan branchContract hx
  have hd : branchContract.dur x.ev = 100 := by rw [hxe]; rfl
  simp only [finish, hd] at this
  omega

theorem cheap_only_is_not_a_certificate :
    ¬ Certifies branchContract [] branchProgram [⟨meas, 0, 0⟩, ⟨cheap, 0, 0⟩] := by
  intro h; exact absurd h.1 (by decide)

/-- Static choices are bounded by `min_s max_ω`; `max_ω min_s` may be smaller. -/
theorem minmax_ge_maxmin {S Ω : Type} [Fintype S] [Fintype Ω] [Nonempty S]
    (T : S → Ω → ℕ) :
    (Finset.univ.sup fun ω => Finset.univ.inf' Finset.univ_nonempty fun s => T s ω) ≤
      Finset.univ.inf' Finset.univ_nonempty fun s => Finset.univ.sup fun ω => T s ω := by
  apply Finset.sup_le
  intro ω _
  apply Finset.le_inf'
  intro s _
  exact le_trans (Finset.inf'_le _ (Finset.mem_univ s)) (Finset.le_sup (f := fun ω => T s ω)
    (Finset.mem_univ ω))

/-- Branch costs `(1, 100)` under one static schedule and `(100, 1)` under the other. -/
def branchCosts : Fin 2 → Fin 2 → ℕ := ![![1, 100], ![100, 1]]

/-- The worst case of the best static schedule is 100; choosing per outcome would give 1,
which no static schedule attains. -/
theorem branch_costs_minmax :
    (Finset.univ.inf' Finset.univ_nonempty fun s => Finset.univ.sup fun ω => branchCosts s ω)
      = 100 ∧
    (Finset.univ.sup fun ω => Finset.univ.inf' Finset.univ_nonempty fun s => branchCosts s ω)
      = 1 := by
  decide

/-! ## §4. Orders that must hold even when free -/

def free₀ : Event := { quantum := [0], service := 0 }
def slow₀ : Event := { quantum := [0], service := 1 }

/-- A zero-duration event still orders its successor on the same wire. -/
theorem zero_duration_keeps_order : ¬ DepsOK twoChainContract [⟨free₀, 3, 0⟩, ⟨slow₀, 0, 0⟩] := by
  decide

def measure₅ : Event := { quantum := [0], writes := [5], service := 2 }
def guard₅ : Event := { quantum := [1], reads := [5], service := 0 }

/-- A guard does not read a record before its measurement finishes. -/
theorem premature_consumer_refused :
    ¬ DepsOK twoChainContract [⟨measure₅, 0, 0⟩, ⟨guard₅, 0, 0⟩] ∧
      DepsOK twoChainContract [⟨measure₅, 0, 0⟩, ⟨guard₅, 1, 0⟩] := by
  decide

/-- Missing and duplicated events are not certificates. -/
theorem coverage_refused :
    ¬ Certifies twoChainContract [] chains [⟨a₁, 0, 0⟩, ⟨a₂, 10, 0⟩, ⟨b₁, 0, 0⟩] ∧
      ¬ Certifies twoChainContract [] chains
        [⟨a₁, 0, 0⟩, ⟨a₂, 10, 0⟩, ⟨a₂, 11, 0⟩, ⟨b₁, 0, 0⟩, ⟨b₂, 1, 0⟩] :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩

/-- One factory, one state per 10 ticks; a Toffoli-like 1-tick service draws one state. -/
def oneFactory : Contract :=
  { tickNs := 1, services := [Contract.ideal, { ticks := 1, ccz := true }],
    factory := some { count := 1, period := 10 } }

def draw : Event := { quantum := [0], service := 1 }

/-- A unit that draws at tick 0 cannot hand on a ready factory: the next unit, one tick later,
sees it ready only at offset 9. -/
theorem factory_offset_carried :
    ¬ ExitLE oneFactory [0] [⟨draw, 0, 0⟩] 1 [0] ∧ ExitLE oneFactory [0] [⟨draw, 0, 0⟩] 1 [9] := by
  refine ⟨fun h => ?_, ⟨rfl, fun f => ?_, fun a ha => ?_⟩⟩
  · have := h.2.2 ⟨draw, 0, 0⟩ (by decide)
    simp [oneFactory, Contract.period] at this
  · rcases f with _ | _ | f <;> simp
  · have : a = ⟨draw, 0, 0⟩ := by simpa [requests, oneFactory, Contract.ccz, draw] using! ha
    subst this
    simp [oneFactory, Contract.period]

/-- Two draws one tick apart from one single-slot factory are refused. -/
theorem factory_inventory_refused :
    supplyRun 10 [0] [⟨draw, 0, 0⟩, ⟨draw, 1, 0⟩] = none ∧
      supplyRun 10 [0] [⟨draw, 0, 0⟩, ⟨draw, 10, 0⟩] = some [20] := by
  decide

/-! ## §5. The best bound is over a nonempty set of certified bounds -/

/-- The best of a nonempty finite set of certified bounds; there is none for the empty set. -/
def bestBound (S : Finset ℚ) (h : S.Nonempty) : ℚ := S.min' h

theorem bestBound_mem (S : Finset ℚ) (h : S.Nonempty) : bestBound S h ∈ S := Finset.min'_mem S h

theorem bestBound_le (S : Finset ℚ) (h : S.Nonempty) : ∀ b ∈ S, bestBound S h ≤ b :=
  fun b hb => Finset.min'_le S b hb

/-! These results use only the standard axioms: Lean's `#print axioms`, pinned by `#guard_msgs` (the
resource layer imports no proof gate). -/

/-- info: 'FormalRV.Resource.Runtime.Regressions.barrier_is_not_asynchronous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms barrier_is_not_asynchronous
/-- info: 'FormalRV.Resource.Runtime.Regressions.layered_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_bound
/-- info: 'FormalRV.Resource.Runtime.Regressions.static_branch_worst_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms static_branch_worst_case
/-- info: 'FormalRV.Resource.Runtime.Regressions.minmax_ge_maxmin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms minmax_ge_maxmin
/-- info: 'FormalRV.Resource.Runtime.Regressions.branch_costs_minmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms branch_costs_minmax
/-- info: 'FormalRV.Resource.Runtime.Regressions.zero_duration_keeps_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms zero_duration_keeps_order
/-- info: 'FormalRV.Resource.Runtime.Regressions.premature_consumer_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms premature_consumer_refused
/-- info: 'FormalRV.Resource.Runtime.Regressions.coverage_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coverage_refused
/-- info: 'FormalRV.Resource.Runtime.Regressions.factory_offset_carried' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms factory_offset_carried
/-- info: 'FormalRV.Resource.Runtime.Regressions.factory_inventory_refused' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms factory_inventory_refused
/-- info: 'FormalRV.Resource.Runtime.Regressions.bestBound_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bestBound_mem

end FormalRV.Resource.Runtime.Regressions
