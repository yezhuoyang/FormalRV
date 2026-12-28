import FormalRV.Resource.Runtime.Schedule

/-!
# Composing runtime certificates

A complete paper program has up to 10⁹ operations, so its certificate is compositional: a
plan of units (a macro call or a run of statements), each checked once per distinct entry
state. The OCaml walker of the layer runtimes
(`compiler/analysis/system_sensitivity/hierarchical_runtime/longest_path.ml`) joins units
without barriers by per-wire ready times and per-record marks (§6, `depsOK_append_frontier`),
reuses one schedule per unit form under translation (`depsOK_shift`) and renaming
(`valid_of_rename`), and skips whole cycles (`iter_skip`). The barrier rules of §2 and §4
bound a sequential composition with carried factory offsets from above:

* `valid_shift`: translating a certificate in time keeps it valid;
* `valid_append_barrier`: a unit started when the previous one has finished, from the
  factories' carried offsets, gives a valid certificate of the concatenation, and its
  makespan adds (`ExitLE` is the carried offset condition);
* `valid_chain`: the same for any finite sequence of units;
* `valid_of_rename`: a unit checked under any renaming of its wires and records (the
  canonical form that equal units share) certifies the original unit;
* `valid_relabel`: factories are interchangeable (the checker sorts their offsets);
* `iter_skip`: skipping whole cycles of a deterministic transition that returns to an
  earlier state gives the same total as running every iteration.

Zero-duration loose statements between units are a unit with `ticks = 0`.
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime

/-! ## §1. Translation in time -/

/-- Delay a certified event by `δ` ticks. -/
def Timed.shift (δ : ℕ) (a : Timed) : Timed := { a with start := a.start + δ }

/-- Delay a certificate by `δ` ticks. -/
def shiftAll (δ : ℕ) (ts : List Timed) : List Timed := ts.map (Timed.shift δ)

@[simp] theorem finish_shift (c : Contract) (δ : ℕ) (a : Timed) :
    finish c (a.shift δ) = finish c a + δ := by
  simp only [finish, Timed.shift]; omega

@[simp] theorem shift_ev (δ : ℕ) (a : Timed) : (a.shift δ).ev = a.ev := rfl
@[simp] theorem shift_fac (δ : ℕ) (a : Timed) : (a.shift δ).fac = a.fac := rfl
@[simp] theorem shift_start (δ : ℕ) (a : Timed) : (a.shift δ).start = a.start + δ := rfl

theorem shiftAll_shiftAll (δ ε : ℕ) (ts : List Timed) :
    shiftAll δ (shiftAll ε ts) = shiftAll (ε + δ) ts := by
  simp only [shiftAll, List.map_map]
  congr 1; funext a; simp [Timed.shift, Nat.add_assoc]

theorem shiftAll_append (δ : ℕ) (l₁ l₂ : List Timed) :
    shiftAll δ (l₁ ++ l₂) = shiftAll δ l₁ ++ shiftAll δ l₂ := List.map_append ..

theorem shiftAll_ev (δ : ℕ) (ts : List Timed) : (shiftAll δ ts).map Timed.ev = ts.map Timed.ev := by
  simp [shiftAll, List.map_map, Function.comp_def]

theorem makespan_shift_le (c : Contract) (δ : ℕ) (ts : List Timed) :
    makespan c (shiftAll δ ts) ≤ δ + makespan c ts :=
  makespan_le (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [finish_shift]
    have := finish_le_makespan c hb
    omega)

theorem requests_shift (c : Contract) (δ : ℕ) (ts : List Timed) :
    requests c (shiftAll δ ts) = shiftAll δ (requests c ts) := by
  simp only [requests, shiftAll, List.filter_map]
  rfl

theorem depsOK_shift {c : Contract} {ts : List Timed} (h : DepsOK c ts) (δ : ℕ) :
    DepsOK c (shiftAll δ ts) := by
  unfold DepsOK shiftAll
  rw [List.pairwise_map]
  exact h.imp (fun hab hc => by
    have := hab hc
    simp only [finish_shift, shift_start]
    omega)

theorem active_shift_length_le (c : Contract) (k : ℕ) (ts : List Timed) (δ time : ℕ) :
    (active c k (shiftAll δ ts) time).length ≤ (active c k ts (time - δ)).length := by
  simp only [active, shiftAll, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ hx
  simp only [Function.comp_apply, decide_eq_true_eq, shift_ev, shift_start,
    finish_shift] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨h1, by omega, by omega⟩

theorem capOK_shift {c : Contract} {ts : List Timed} (h : CapOK c ts) (δ : ℕ) :
    CapOK c (shiftAll δ ts) :=
  fun k cap hcap time => le_trans (active_shift_length_le c k ts δ time) (h k cap hcap _)

/-- A translated certificate stays valid when every factory's entry offset moves with it. -/
theorem valid_shift {c : Contract} {ready ready' : List ℕ} {ts : List Timed}
    (h : Valid c ready ts) (δ : ℕ) (hlen : ready'.length = ready.length)
    (hle : ∀ f, ready'.getD f 0 ≤ ready.getD f 0 + δ) :
    Valid c ready' (shiftAll δ ts) := by
  refine ⟨fun a ha => ?_, depsOK_shift h.deps δ, capOK_shift h.cap δ, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h.declared b hb
  · rw [requests_shift]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hf, hr⟩ := h.supply.1 b hb
      exact ⟨by rw [hlen]; exact hf, by
        simp only [shift_fac, shift_start]; exact le_trans (hle b.fac) (by omega)⟩
    · unfold shiftAll
      rw [List.pairwise_map]
      exact h.supply.2.imp (fun hab hf => by
        simp only [shift_fac, shift_start] at hf ⊢
        rcases hab hf with h1 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  · intro hnone
    rw [requests_shift, h.factories hnone]
    rfl

/-! ## §2. Barrier composition with carried factory offsets -/

/-- The factories' entry offsets `next` for a unit started `T` ticks after this one: every
factory this unit leaves untouched is no later, and every factory it draws from is one period
after its last draw. The offsets of the OCaml checker, ready tick minus makespan and at least 0,
satisfy it. -/
def ExitLE (c : Contract) (ready : List ℕ) (ts : List Timed) (T : ℕ) (next : List ℕ) : Prop :=
  next.length = ready.length ∧ (∀ f, ready.getD f 0 ≤ T + next.getD f 0) ∧
    ∀ a ∈ requests c ts, a.start + c.period ≤ T + next.getD a.fac 0

theorem requests_append (c : Contract) (l₁ l₂ : List Timed) :
    requests c (l₁ ++ l₂) = requests c l₁ ++ requests c l₂ := List.filter_append ..

/-- Dependencies across a barrier: everything of the first unit finishes by `T₁`, everything
of the second starts at or after it. -/
theorem depsOK_append_barrier {c : Contract} {A B : List Timed} {T₁ : ℕ}
    (hA : DepsOK c A) (hB : DepsOK c B) (hfinA : ∀ a ∈ A, finish c a ≤ T₁) :
    DepsOK c (A ++ shiftAll T₁ B) := by
  unfold DepsOK
  rw [List.pairwise_append]
  refine ⟨hA, depsOK_shift hB T₁, fun a ha b hb _ => ?_⟩
  obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hb
  have := hfinA a ha
  simp only [shift_start]
  omega

/-- Capacities across a barrier: the two units never run at the same time. -/
theorem capOK_append_barrier {c : Contract} {A B : List Timed} {T₁ : ℕ}
    (hA : CapOK c A) (hB : CapOK c B) (hfinA : ∀ a ∈ A, finish c a ≤ T₁) :
    CapOK c (A ++ shiftAll T₁ B) := by
  intro k cap hcap time
  simp only [active, List.filter_append, List.length_append]
  by_cases ht : time < T₁
  · have hnil : (shiftAll T₁ B).filter
        (fun a => decide (a.ev.service = k ∧ a.start ≤ time ∧ time < finish c a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp ha
      simp only [decide_eq_true_eq, not_and, not_lt]
      intro _ h
      rw [shift_start] at h; omega
    rw [hnil, List.length_nil, Nat.add_zero]
    exact hA k cap hcap time
  · have hnil : A.filter
        (fun a => decide (a.ev.service = k ∧ a.start ≤ time ∧ time < finish c a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      have := hfinA a ha
      simp only [decide_eq_true_eq, not_and, not_lt]
      intro _ _; omega
    rw [hnil, List.length_nil, Nat.zero_add]
    exact capOK_shift hB T₁ k cap hcap time

/-- **Barrier composition.** Unit `B` starts `T₁` ticks after unit `A`, from the offsets `A`
leaves; the concatenation is valid, its makespan is at most `T₁ + T₂`, and it leaves the
offsets `B` leaves. -/
theorem valid_append_barrier {c : Contract} {s₁ s₂ s₃ : List ℕ} {A B : List Timed}
    {T₁ T₂ : ℕ}
    (hA : Valid c s₁ A) (hmA : makespan c A ≤ T₁) (hxA : ExitLE c s₁ A T₁ s₂)
    (hB : Valid c s₂ B) (hmB : makespan c B ≤ T₂) (hxB : ExitLE c s₂ B T₂ s₃) :
    Valid c s₁ (A ++ shiftAll T₁ B) ∧ makespan c (A ++ shiftAll T₁ B) ≤ T₁ + T₂ ∧
      ExitLE c s₁ (A ++ shiftAll T₁ B) (T₁ + T₂) s₃ := by
  have hB' := valid_shift (ready' := s₂) hB T₁ rfl (fun f => by omega)
  have hfinA : ∀ a ∈ A, finish c a ≤ T₁ := fun a ha => le_trans (finish_le_makespan c ha) hmA
  refine ⟨⟨?_, depsOK_append_barrier hA.deps hB.deps hfinA,
    capOK_append_barrier hA.cap hB.cap hfinA, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hA.declared a h
    · exact hB'.declared a h
  · rw [requests_append, requests_shift]
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_append.mp ha with h | h
      · exact hA.supply.1 a h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        obtain ⟨hf, hr⟩ := hB.supply.1 b hb
        refine ⟨by rw [← hxA.1]; exact hf, ?_⟩
        simp only [shift_fac, shift_start]
        have := hxA.2.1 b.fac
        omega
    · rw [List.pairwise_append]
      refine ⟨hA.supply.2, ?_, fun a ha b hb hf => ?_⟩
      · have := (valid_shift (ready' := s₂) hB T₁ rfl (fun f => by omega)).supply.2
        rwa [requests_shift] at this
      · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        simp only [shift_fac, shift_start] at hf ⊢
        have h1 := hxA.2.2 a ha
        have h2 := (hB.supply.1 b₀ hb₀).2
        rw [hf] at h1
        exact Or.inl (by omega)
  · intro hnone
    rw [requests_append, requests_shift, hA.factories hnone, hB.factories hnone]
    rfl
  · rw [makespan_append]
    exact max_le (le_trans hmA (Nat.le_add_right _ _))
      (le_trans (makespan_shift_le c T₁ B) (by omega))
  · refine ⟨by rw [hxB.1, hxA.1], fun f => ?_, fun a ha => ?_⟩
    · have h1 := hxA.2.1 f; have h2 := hxB.2.1 f; omega
    · rw [requests_append, requests_shift] at ha
      rcases List.mem_append.mp ha with h | h
      · have h1 := hxA.2.2 a h; have h2 := hxB.2.1 a.fac; omega
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        have := hxB.2.2 b hb
        simp only [shift_fac, shift_start]
        omega

/-- A unit of a plan: its certificate (relative to its own start), its ticks and the factory
offsets it leaves to the next unit. -/
abbrev PlanUnit := List Timed × ℕ × List ℕ

/-- A chain of units joined by barriers: each unit is delayed by the ticks before it. -/
def chain : List PlanUnit → List Timed
  | [] => []
  | (ts, T, _) :: rest => ts ++ shiftAll T (chain rest)

/-- Total ticks of a chain. -/
def chainTicks : List PlanUnit → ℕ
  | [] => 0
  | (_, T, _) :: rest => T + chainTicks rest

/-- The offsets a chain leaves. -/
def chainExit : List ℕ → List PlanUnit → List ℕ
  | s, [] => s
  | _, (_, _, s') :: rest => chainExit s' rest

/-- Each unit checked from the offsets the previous one leaves, within its ticks. -/
def ChainOK (c : Contract) : List ℕ → List PlanUnit → Prop
  | _, [] => True
  | s, (ts, T, s') :: rest =>
      Valid c s ts ∧ makespan c ts ≤ T ∧ ExitLE c s ts T s' ∧ ChainOK c s' rest

/-- The empty program is valid from any offsets, with makespan 0. -/
theorem valid_nil (c : Contract) (s : List ℕ) : Valid c s [] :=
  ⟨by simp, List.Pairwise.nil, fun k cap _ time => by simp [active],
   ⟨by simp [requests], by simp [requests]⟩, fun _ => rfl⟩

/-- **Barrier chains.** A chain checked unit by unit is a valid certificate of the whole
plan, within the sum of the units' ticks, leaving the last unit's offsets. -/
theorem valid_chain {c : Contract} :
    ∀ (us : List PlanUnit) (s : List ℕ), ChainOK c s us →
      Valid c s (chain us) ∧ makespan c (chain us) ≤ chainTicks us ∧
        ExitLE c s (chain us) (chainTicks us) (chainExit s us)
  | [], s, _ => ⟨valid_nil c s, by simp [chain, chainTicks],
      ⟨rfl, fun f => by simp [chainTicks, chainExit], by simp [chain, requests]⟩⟩
  | (ts, T, s') :: rest, s, ⟨hv, hm, hx, hrest⟩ => by
    obtain ⟨hv', hm', hx'⟩ := valid_chain rest s' hrest
    exact valid_append_barrier hv hm hx hv' hm' hx'

/-! ## §3. Renaming: canonical units certify their instances

Two units equal up to a renaming of wires and records share one checked schedule. A
certificate of the renamed unit certifies the original: renaming can only add conflicts
(merge operands), never remove one. -/

/-- Rename an event's wires and records. -/
def Event.rename (fq fr : ℕ → ℕ) (e : Event) : Event :=
  { e with quantum := e.quantum.map fq, reads := e.reads.map fr, writes := e.writes.map fr }

def Timed.rename (fq fr : ℕ → ℕ) (a : Timed) : Timed := { a with ev := a.ev.rename fq fr }

theorem conflicts_rename {fq fr : ℕ → ℕ} {a b : Event} (h : a.Conflicts b) :
    (a.rename fq fr).Conflicts (b.rename fq fr) := by
  simp only [Event.rename, Event.Conflicts, List.mem_map] at *
  rcases h with ⟨q, ha, hb⟩ | ⟨r, ha, hb | hb⟩ | ⟨r, ha, hb⟩
  · exact Or.inl ⟨fq q, ⟨q, ha, rfl⟩, ⟨q, hb, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨fr r, ⟨r, ha, rfl⟩, Or.inl ⟨r, hb, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨fr r, ⟨r, ha, rfl⟩, Or.inr ⟨r, hb, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨fr r, ⟨r, ha, rfl⟩, ⟨r, hb, rfl⟩⟩)

theorem makespan_rename (c : Contract) (fq fr : ℕ → ℕ) (ts : List Timed) :
    makespan c (ts.map (Timed.rename fq fr)) = makespan c ts := by
  simp only [makespan, List.map_map]
  rfl

/-- **A canonical unit certifies its instance**, for any renaming of wires and records. -/
theorem valid_of_rename {c : Contract} {s : List ℕ} {ts : List Timed} {fq fr : ℕ → ℕ}
    (h : Valid c s (ts.map (Timed.rename fq fr))) : Valid c s ts := by
  have hreq : requests c (ts.map (Timed.rename fq fr)) =
      (requests c ts).map (Timed.rename fq fr) := by
    simp only [requests, List.filter_map]; rfl
  refine ⟨fun a ha => h.declared (a.rename fq fr) (List.mem_map.mpr ⟨a, ha, rfl⟩),
    ?_, ?_, ?_, ?_⟩
  · have := h.deps
    unfold DepsOK at this ⊢
    rw [List.pairwise_map] at this
    exact this.imp (fun hab hc => hab (conflicts_rename hc))
  · intro k cap hcap time
    refine le_trans (le_of_eq ?_) (h.cap k cap hcap time)
    simp only [active, List.filter_map, List.length_map]
    rfl
  · have := h.supply
    rw [hreq] at this
    refine ⟨fun a ha => this.1 (a.rename fq fr) (List.mem_map.mpr ⟨a, ha, rfl⟩), ?_⟩
    have h2 := this.2
    rw [List.pairwise_map] at h2
    exact h2
  · intro hn
    have := h.factories hn
    rw [hreq] at this
    exact List.map_eq_nil_iff.mp this

/-! ## §4. Factories are interchangeable

The checker keeps factory offsets sorted. A certificate checked against the original offsets,
with its factory choices permuted, is a certificate against the permuted offsets. -/

def Timed.relabel (σ : ℕ → ℕ) (a : Timed) : Timed := { a with fac := σ a.fac }

theorem valid_relabel {c : Contract} {s s' : List ℕ} {ts : List Timed} {σ : ℕ → ℕ}
    (hσ : ∀ f g, f < s.length → g < s.length → σ f = σ g → f = g)
    (hσlt : ∀ f, f < s.length → σ f < s'.length)
    (hoff : ∀ f, f < s.length → s'.getD (σ f) 0 ≤ s.getD f 0)
    (h : Valid c s ts) : Valid c s' (ts.map (Timed.relabel σ)) := by
  have hreq : requests c (ts.map (Timed.relabel σ)) = (requests c ts).map (Timed.relabel σ) := by
    simp only [requests, List.filter_map]; rfl
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h.declared b hb
  · unfold DepsOK
    rw [List.pairwise_map]
    exact h.deps
  · intro k cap hcap time
    refine le_trans (le_of_eq ?_) (h.cap k cap hcap time)
    simp only [active, List.filter_map, List.length_map]
    rfl
  · rw [hreq]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hf, hr⟩ := h.supply.1 b hb
      exact ⟨hσlt _ hf, le_trans (hoff _ hf) hr⟩
    · rw [List.pairwise_map]
      have hmem : ∀ a ∈ requests c ts, a.fac < s.length := fun a ha => (h.supply.1 a ha).1
      exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab hf =>
        hab (hσ _ _ (hmem a ha) (hmem b hb) hf)) h.supply.2
  · intro hn
    rw [hreq, h.factories hn]
    rfl

/-! ## §5. Repetition: skipping whole cycles of a deterministic transition

A loop body's transition is a function of its entry offsets (the checker memoizes it per
unit and offsets). When the offsets recur after `L` iterations, the next iterations repeat
the same ticks; skipping `k` whole cycles gives exactly the explicit total. -/

section Iterate
variable {S : Type} (step : S → ℕ × S)

/-- Run `n` iterations: total ticks and final state. -/
def iter : ℕ → S → ℕ × S
  | 0, s => (0, s)
  | n + 1, s => ((step s).1 + (iter n (step s).2).1, (iter n (step s).2).2)

theorem iter_add (m n : ℕ) (s : S) :
    iter step (m + n) s = ((iter step m s).1 + (iter step n (iter step m s).2).1,
      (iter step n (iter step m s).2).2) := by
  induction m generalizing s with
  | zero => simp [iter]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [iter, ih]
    ext <;> simp [Nat.add_assoc]

/-- A state that recurs after `L` iterations repeats every cycle. -/
theorem iter_cycles {L T : ℕ} {s : S} (h : iter step L s = (T, s)) (k : ℕ) :
    iter step (k * L) s = (k * T, s) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [show (k + 1) * L = k * L + L by ring, iter_add, ih]
    simp only [h, Prod.mk.injEq, and_true]
    ring

/-- **Cycle skipping**, as `Compose.repeat` does it: if the state after `before` iterations
recurs `L` iterations later with `T` more ticks, then `k` more cycles add `k * T` and end in
the same state. -/
theorem iter_skip {before L old T : ℕ} {s₀ s : S}
    (hb : iter step before s₀ = (old, s)) (hL : iter step L s = (T, s)) (k : ℕ) :
    iter step (before + k * L) s₀ = (old + k * T, s) := by
  rw [iter_add, hb]
  simp only [iter_cycles step hL k]

end Iterate

/-! ## §6. Frontier composition: units without barriers

The checker of record (`hierarchical_runtime/longest_path.ml`) composes a unit `B` after the
units `A` without a barrier: each event of `B` starts no earlier than the ticks at which its
wires are free after `A`; an event that reads a record no earlier event of `B` wrote waits for
that record's write mark (the latest finish of a write of it in `A`); one that writes such a
record waits for that record's access mark (the latest finish of any access to it in `A`). An
access to a record an earlier event of `B` wrote follows that writer. Every conflict between
`A` and `B` is then ordered. The marks are per record; one mark for every record (the
constant functions) is the special case `depsOK_append_frontier_uniform`. -/

/-- What a unit's entry sees of the units before it: the tick at which each wire is free, and
for each record the latest finish of a write of it and of any access to it. -/
structure Frontier where
  wire : ℕ → ℕ
  writeMark : ℕ → ℕ
  accessMark : ℕ → ℕ

/-- `F` is at or after every finish in `A` it summarises. -/
def Covers (c : Contract) (F : Frontier) (A : List Timed) : Prop :=
  ∀ a ∈ A, (∀ q ∈ a.ev.quantum, finish c a ≤ F.wire q) ∧
    (∀ r ∈ a.ev.writes, finish c a ≤ F.writeMark r) ∧
    (∀ r, r ∈ a.ev.reads ∨ r ∈ a.ev.writes → finish c a ≤ F.accessMark r)

/-- `B` waits for `F` as the checker requires: its wires always; a record's write mark for a
read of it when no earlier event of `B` wrote it; its access mark for a write of such a record. -/
def Respects (F : Frontier) (B : List Timed) : Prop :=
  ∀ (i : ℕ) (h : i < B.length),
    (∀ q ∈ B[i].ev.quantum, F.wire q ≤ B[i].start) ∧
    (∀ r ∈ B[i].ev.reads, (¬ ∃ (j : ℕ) (hj : j < i), r ∈ (B[j]'(by omega)).ev.writes) →
      F.writeMark r ≤ B[i].start) ∧
    (∀ r ∈ B[i].ev.writes, (¬ ∃ (j : ℕ) (hj : j < i), r ∈ (B[j]'(by omega)).ev.writes) →
      F.accessMark r ≤ B[i].start)

theorem start_le_finish (c : Contract) (a : Timed) : a.start ≤ finish c a := by
  unfold finish; omega

/-- Every writer of a record in `B` starts after that record's access mark. -/
theorem respects_writer {c : Contract} {F : Frontier} {B : List Timed} (hB : DepsOK c B)
    (hres : Respects F B) :
    ∀ (i : ℕ) (h : i < B.length) (r : ℕ), r ∈ B[i].ev.writes → F.accessMark r ≤ B[i].start := by
  have hpw := List.pairwise_iff_getElem.mp hB
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h r hr
    by_cases hw : ∃ (j : ℕ) (hj : j < i), r ∈ (B[j]'(by omega)).ev.writes
    · obtain ⟨j, hj, hrj⟩ := hw
      have h1 := ih j hj (by omega) r hrj
      have h2 := hpw j i (by omega) h hj (Or.inr (Or.inl ⟨r, hrj, Or.inr hr⟩))
      have h3 := start_le_finish c (B[j]'(by omega))
      omega
    · exact (hres i h).2.2 r hr hw

/-- Every reader of a record in `B` starts after that record's write mark. -/
theorem respects_reader {c : Contract} {F : Frontier} {B : List Timed} (hB : DepsOK c B)
    (hres : Respects F B) (hmarks : ∀ r, F.writeMark r ≤ F.accessMark r) :
    ∀ (i : ℕ) (h : i < B.length) (r : ℕ), r ∈ B[i].ev.reads → F.writeMark r ≤ B[i].start := by
  have hpw := List.pairwise_iff_getElem.mp hB
  intro i h r hr
  by_cases hw : ∃ (j : ℕ) (hj : j < i), r ∈ (B[j]'(by omega)).ev.writes
  · obtain ⟨j, hj, hrj⟩ := hw
    have h1 := respects_writer hB hres j (by omega) r hrj
    have h2 := hpw j i (by omega) h hj (Or.inr (Or.inl ⟨r, hrj, Or.inl hr⟩))
    have h3 := start_le_finish c (B[j]'(by omega))
    have h4 := hmarks r
    omega
  · exact (hres i h).2.1 r hr hw

/-- **Frontier composition.** Units composed by their frontier, with no barrier, form a
dependency-respecting certificate. -/
theorem depsOK_append_frontier {c : Contract} {F : Frontier} {A B : List Timed}
    (hA : DepsOK c A) (hB : DepsOK c B) (hcov : Covers c F A) (hres : Respects F B)
    (hmarks : ∀ r, F.writeMark r ≤ F.accessMark r) : DepsOK c (A ++ B) := by
  unfold DepsOK
  rw [List.pairwise_append]
  refine ⟨hA, hB, fun a ha b hb hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨hq, hwm, ham⟩ := hcov a ha
  rcases hc with ⟨q, hqa, hqb⟩ | ⟨r, hra, hrb | hrb⟩ | ⟨r, hra, hrb⟩
  · exact le_trans (hq q hqa) ((hres i hi).1 q hqb)
  · exact le_trans (hwm r hra) (respects_reader hB hres hmarks i hi r hrb)
  · exact le_trans (ham r (Or.inr hra)) (respects_writer hB hres i hi r hrb)
  · exact le_trans (ham r (Or.inl hra)) (respects_writer hB hres i hi r hrb)

/-- The same with one write mark and one access mark for every record. -/
theorem depsOK_append_frontier_uniform {c : Contract} {wire : ℕ → ℕ} {wm am : ℕ}
    {A B : List Timed} (hA : DepsOK c A) (hB : DepsOK c B)
    (hcov : Covers c ⟨wire, fun _ => wm, fun _ => am⟩ A)
    (hres : Respects ⟨wire, fun _ => wm, fun _ => am⟩ B) (hmarks : wm ≤ am) :
    DepsOK c (A ++ B) :=
  depsOK_append_frontier hA hB hcov hres (fun _ => hmarks)

/-! These results use only the standard axioms: Lean's `#print axioms`, pinned by `#guard_msgs` (the
resource layer imports no proof gate). -/

/-- info: 'FormalRV.Resource.Runtime.depsOK_append_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms depsOK_append_frontier
/-- info: 'FormalRV.Resource.Runtime.depsOK_append_frontier_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms depsOK_append_frontier_uniform
/-- info: 'FormalRV.Resource.Runtime.valid_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_shift
/-- info: 'FormalRV.Resource.Runtime.valid_append_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_append_barrier
/-- info: 'FormalRV.Resource.Runtime.valid_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_chain
/-- info: 'FormalRV.Resource.Runtime.valid_of_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_of_rename
/-- info: 'FormalRV.Resource.Runtime.valid_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_relabel
/-- info: 'FormalRV.Resource.Runtime.iter_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iter_skip

end FormalRV.Resource.Runtime
