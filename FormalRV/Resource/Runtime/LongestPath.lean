import FormalRV.Resource.Runtime.Schedule

/-!
# The audited runtime of a layer is its longest path

At `.prog`, `.qppm` and `.qec` the running time of each primitive is an assumption of the layer
(`Contract.dur`), and the program's structure fixes the dependencies: program order between
events that share a quantum operand or a record (`Event.Conflicts`). The audited runtime is
the most expensive path through that dependency graph. It is the makespan of the earliest-start
schedule `asap`, which starts every event as soon as every earlier conflicting event has
finished:

* `asap_deps`: the earliest-start schedule keeps every dependency (zero-duration events too);
* `asap_le_start`: every certificate that keeps the dependencies starts every event no earlier;
* `longestPath_le_makespan`: so no such certificate finishes sooner;
* `longestPath_attained`: and `asap` attains it.

Finite limits (concurrency caps, factory pools, batch refills) are not part of this value: they
are assumptions the System layer checks. Without them, `DepsOK` is the whole validity condition.
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime

/-- The largest value of a list, zero when empty. -/
def maxList (l : List ℕ) : ℕ := l.foldr max 0

theorem le_maxList {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [maxList, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem maxList_le {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ≤ m) : maxList l ≤ m := by
  induction l with
  | nil => simp [maxList]
  | cons y ys ih =>
    simp only [maxList, List.foldr_cons] at *
    exact max_le (h y (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- The earliest start of event `i`: the latest finish among the earlier events it conflicts
with, each started at its own earliest start. -/
def asapAt (c : Contract) (es : List Event) (i : ℕ) : ℕ :=
  maxList ((List.range i).attach.map (fun ⟨j, hj⟩ =>
    if h : i < es.length then
      if es[j]'(lt_trans (List.mem_range.mp hj) h) |>.Conflicts (es[i]'h) then
        asapAt c es j + c.dur (es[j]'(lt_trans (List.mem_range.mp hj) h))
      else 0
    else 0))
termination_by i
decreasing_by exact List.mem_range.mp hj

/-- The earliest-start certificate. -/
def asap (c : Contract) (es : List Event) : List Timed :=
  (List.range es.length).attach.map (fun ⟨i, hi⟩ =>
    ⟨es[i]'(List.mem_range.mp hi), asapAt c es i, 0⟩)

@[simp] theorem asap_length (c : Contract) (es : List Event) : (asap c es).length = es.length := by
  simp [asap]

theorem asap_getElem (c : Contract) (es : List Event) (i : ℕ) (hi : i < (asap c es).length) :
    (asap c es)[i] = ⟨es[i]'(by simpa using! hi), asapAt c es i, 0⟩ := by
  simp [asap]

theorem asap_events (c : Contract) (es : List Event) : (asap c es).map Timed.ev = es := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [asap_getElem]

/-- Each earlier conflicting event finishes before the earliest start. -/
theorem asapAt_ge {c : Contract} {es : List Event} {i j : ℕ} (hi : i < es.length) (hji : j < i)
    (hconf : es[j].Conflicts es[i]) : asapAt c es j + c.dur es[j] ≤ asapAt c es i := by
  conv_rhs => rw [asapAt]
  apply le_maxList
  refine List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hji⟩, List.mem_attach _ _, ?_⟩
  simp [hi, hconf]

/-- **The earliest-start schedule keeps every dependency.** -/
theorem asap_deps (c : Contract) (es : List Event) : DepsOK c (asap c es) := by
  rw [DepsOK, List.pairwise_iff_getElem]
  intro j i hj hi hji hconf
  simp only [asap_getElem, finish] at hconf ⊢
  exact asapAt_ge (by simpa using! hi) hji hconf

/-- **Every certificate that keeps the dependencies starts each event no earlier.** -/
theorem asap_le_start {c : Contract} {es : List Event} {ts : List Timed}
    (hev : ts.map Timed.ev = es) (hdeps : DepsOK c ts) :
    ∀ i (hi : i < es.length), asapAt c es i ≤ (ts[i]'(by
      have := congrArg List.length hev; simp at this; omega)).start := by
  have hlen : ts.length = es.length := by simpa using! congrArg List.length hev
  have hgetev : ∀ k (hk : k < ts.length), ts[k].ev = es[k]'(by omega) := by
    intro k hk
    have := List.getElem_of_eq hev (by simp; omega : k < (ts.map Timed.ev).length)
    simpa using! this
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [asapAt]
    apply maxList_le
    intro x hx
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.mp hx
    have hji := List.mem_range.mp hj
    simp only [hi, dite_true]
    split_ifs with hconf
    · have hjl : j < ts.length := by omega
      have hil : i < ts.length := by omega
      have hdep := (List.pairwise_iff_getElem.mp hdeps) j i hjl hil hji
        (by rw [hgetev j hjl, hgetev i hil]; exact hconf)
      have := ih j hji (by omega)
      simp only [finish, hgetev j hjl] at hdep
      omega
    · exact Nat.zero_le _

/-- The longest path of the dependency graph under the layer's durations. -/
def longestPath (c : Contract) (es : List Event) : ℕ := makespan c (asap c es)

/-- **No certificate keeping the dependencies finishes before the longest path.** -/
theorem longestPath_le_makespan {c : Contract} {es : List Event} {ts : List Timed}
    (hev : ts.map Timed.ev = es) (hdeps : DepsOK c ts) : longestPath c es ≤ makespan c ts := by
  have hlen : ts.length = es.length := by simpa using! congrArg List.length hev
  apply makespan_le
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [asap_getElem]
  have hil : i < ts.length := by simpa [hlen] using! hi
  have hev_i : ts[i].ev = es[i]'(by simpa using! hi) := by
    have := List.getElem_of_eq hev (by simp; omega : i < (ts.map Timed.ev).length)
    simpa using! this
  have hs := asap_le_start hev hdeps i (by simpa using! hi)
  have hf := finish_le_makespan c (List.getElem_mem hil)
  simp only [finish] at hf ⊢
  rw [hev_i] at hf
  omega

/-- **The longest path is attained** by the earliest-start certificate. -/
theorem longestPath_attained (c : Contract) (es : List Event) :
    (asap c es).map Timed.ev = es ∧ DepsOK c (asap c es) ∧
      makespan c (asap c es) = longestPath c es :=
  ⟨asap_events c es, asap_deps c es, rfl⟩

/-- The two chains of `Regressions`: wire 0 takes (10, 1), wire 1 takes (1, 10). -/
def twoChainContract : Contract :=
  { tickNs := 1, services := [Contract.ideal, { ticks := 10 }, { ticks := 1 }], factory := none }

def twoChainEvents : List Event :=
  [{ quantum := [0], service := 1 }, { quantum := [0], service := 2 },
   { quantum := [1], service := 2 }, { quantum := [1], service := 1 }]

/-- Its longest path is 11; two synchronized layers would take 20. -/
theorem twoChain_longestPath : longestPath twoChainContract twoChainEvents = 11 := by
  apply le_antisymm
  · -- an explicit certificate keeping the dependencies finishes at 11
    have h := longestPath_le_makespan (c := twoChainContract) (es := twoChainEvents)
      (ts := [⟨twoChainEvents[0], 0, 0⟩, ⟨twoChainEvents[1], 10, 0⟩, ⟨twoChainEvents[2], 0, 0⟩,
        ⟨twoChainEvents[3], 1, 0⟩]) rfl (by decide)
    exact le_trans h (by decide)
  · -- the chain on wire 0: its second event starts after the first's 10 ticks
    have hdeps := asap_deps twoChainContract twoChainEvents
    have hlen : (asap twoChainContract twoChainEvents).length = 4 := by simp [twoChainEvents]
    have hdep := (List.pairwise_iff_getElem.mp hdeps) 0 1 (by omega) (by omega) (by omega)
      (by simp [asap_getElem, twoChainEvents, Event.Conflicts])
    have hfin := finish_le_makespan twoChainContract
      (List.getElem_mem (l := asap twoChainContract twoChainEvents) (n := 1) (by omega))
    simp only [asap_getElem, finish] at hdep hfin
    have h0 : twoChainContract.dur twoChainEvents[0] = 10 := rfl
    have h1 : twoChainContract.dur twoChainEvents[1] = 1 := rfl
    unfold longestPath
    rw [h0] at hdep
    rw [h1] at hfin
    omega

/-! These results use only the standard axioms: Lean's `#print axioms`, pinned by `#guard_msgs` (the
resource layer imports no proof gate). -/

/-- info: 'FormalRV.Resource.Runtime.asap_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asap_deps
/-- info: 'FormalRV.Resource.Runtime.asap_le_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asap_le_start
/-- info: 'FormalRV.Resource.Runtime.longestPath_le_makespan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longestPath_le_makespan
/-- info: 'FormalRV.Resource.Runtime.longestPath_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longestPath_attained
/-- info: 'FormalRV.Resource.Runtime.twoChain_longestPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twoChain_longestPath

end FormalRV.Resource.Runtime
