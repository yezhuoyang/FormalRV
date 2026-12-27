import FormalRV.QParamSpec.Hoare
import FormalRV.Compile.Passes.Link.Check
import FormalRV.Compile.Passes.Link.WireAlgebra
import FormalRV.QParamPPM.Instrument

/-!
# One branch of the instrument inside the channel's state

The channel meaning of a `.qppm` program keeps every measurement outcome on a record wire, so its
state is a sum over outcome histories; the instrument meaning keeps the histories apart, as a list
of branches.  `RelB st s τ` says that the piece `τ` of the channel's state is the branch `s`: the
wires that carry logical wires read as `s.quantum`, the record wires hold `s.records`, and every
wire the program has not used yet is clean.

`Sim st st' C f` says that the command `C` and the step `f` keep this decomposition: from a piece
related to a branch, `f` runs without error and the state after `C` is the sum of pieces related,
one by one, to the branches `f` returns.  `Sim.seq` composes two steps, `Sim.guard` puts one under
a recorded outcome.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView

variable (L : Layout)

/-- The channel wires that carry logical wires: the data, and each `anc[j]` on its resource
wire. -/
def Carries (st : LinkSt) (ω : Wiring L.lw L.dim) : Prop :=
  ∀ (e : Fin L.dim) (w : Fin L.lw), ω.src e = some w ↔
    (e.val = w.val ∧ w.val < L.dc) ∨
      ∃ j k, st.pm j = some k ∧ w.val = L.dc + j ∧ e.val = L.ab + k

/-- **The piece `τ` of the channel's state is the branch `s`.** -/
structure RelB (st : LinkSt) (s : State (Density L.lw)) (τ : DensityMat L.dim) : Prop where
  wires : ∃ ω : Wiring L.lw L.dim, Carries L st ω ∧ ω.clean s.quantum = ω.view (rv L.dim τ)
  parity : SuppAt L.dim L.ma false τ
  sites : ∀ k, st.site ≤ k → L.ab + k < L.mb → SuppAt L.dim (L.ab + k) false τ
  slots : ∀ k, st.slot ≤ k → L.mb + k < L.ma → SuppAt L.dim (L.mb + k) false τ
  crec : ∀ i, L.dc ≤ i → i < L.D → SuppAt L.dim i (s.records .c i) τ
  cfresh : ∀ i, L.dc ≤ i → i < L.D → i ∉ st.wr → s.records .c i = false
  mrec : ∀ k w, st.rm k = some w → SuppAt L.dim (L.mb + w) (s.records .m k) τ

/-- **The command and the step keep the decomposition into branches**: for every branch `s`, a Hoare
triple on the command.  From a piece of the state that is `s`, it ends in a sum of pieces, one for
each branch the step makes of `s`. -/
def Sim (st st' : LinkSt) (C : BaseCom L.dim) (f : Step (Density L.lw)) : Prop :=
  ∀ s, FormalRV.QParamSpec.Hoare.Triple (RelB L st s) C fun τ' ↦
    ∃ S ps, f s = .ok S ∧ List.Forall₂ (RelB L st') S ps ∧ τ' = ps.sum

variable {L}

/-! ## Forgetting bindings -/

theorem killSrcs_src_iff {m m2 : Nat} (ω : Wiring m m2) (ws : List (Fin m)) (e : Fin m2)
    (w : Fin m) : (ω.killSrcs ws).src e = some w ↔ ω.src e = some w ∧ w ∉ ws := by
  rw [ω.killSrcs_src]
  cases ω.src e with
  | none => simp
  | some v =>
    simp only [Option.some.injEq]
    constructor
    · intro h
      split at h
      · simp at h
      · rename_i hk
        cases Option.some.inj h
        exact ⟨rfl, hk⟩
    · rintro ⟨rfl, hk⟩
      rw [ite_eq_right hk]

theorem carries_weaken {st st' : LinkSt} {ω : Wiring L.lw L.dim} (hω : Carries L st ω)
    (hpm : ∀ j k, st'.pm j = some k → st.pm j = some k) (q : Density L.lw)
    (R : Matrix (Fin (2 ^ L.dim)) (Fin (2 ^ L.dim)) ℂ) (h : ω.clean q = ω.view R) :
    ∃ ω' : Wiring L.lw L.dim, Carries L st' ω' ∧ ω'.clean q = ω'.view R := by
  classical
  let keep : Fin L.lw → Prop := fun w ↦ w.val < L.dc ∨ ∃ j k, st'.pm j = some k ∧ w.val = L.dc + j
  let ws := (List.finRange L.lw).filter fun w ↦ decide (¬ keep w)
  have hws : ∀ w, w ∈ ws ↔ ¬ keep w := fun w ↦ by simp [ws]
  have hsrc : ∀ e w, (ω.killSrcs ws).src e = some w ↔ ω.src e = some w ∧ keep w := fun e w ↦ by
    rw [killSrcs_src_iff, hws, not_not]
  refine ⟨ω.killSrcs ws, fun e w ↦ ?_, ?_⟩
  · rw [hsrc, hω]
    constructor
    · rintro ⟨h1 | ⟨j, k, hj, hw, he⟩, hk⟩
      · exact .inl h1
      · rcases hk with hk | ⟨j', k', hj', hw'⟩
        · omega
        · have hjj : j' = j := by omega
          subst hjj
          have := hpm _ _ hj'
          rw [hj] at this
          cases Option.some.inj this
          exact .inr ⟨j', k, hj', hw, he⟩
    · rintro (h1 | ⟨j, k, hj, hw, he⟩)
      · exact ⟨.inl h1, .inl h1.2⟩
      · exact ⟨.inr ⟨j, k, hpm j k hj, hw, he⟩, .inr ⟨j, k, hj, hw⟩⟩
  · rw [← ω.resets_view, ← h]
    simp only [Wiring.clean, ← FormalRV.Compile.Passes.Fusion.resets_append]
    refine FormalRV.Compile.Passes.Fusion.resets_congr (fun w ↦ ?_) q
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
      decide_eq_false_iff_not, hws]
    constructor
    · intro hl
      by_cases hk : keep w
      · exact .inr fun ⟨e, he⟩ ↦ hl ⟨e, (hsrc e w).mpr ⟨he, hk⟩⟩
      · exact .inl hk
    · rintro (hk | hl) ⟨e, he⟩
      · exact hk ((hsrc e w).mp he).2
      · exact hl ⟨e, ((hsrc e w).mp he).1⟩

/-- A branch stays the branch when the walk forgets bindings and gives up fresh wires. -/
theorem RelB.weaken {st st' : LinkSt} {s : State (Density L.lw)} {τ : DensityMat L.dim}
    (h : RelB L st s τ) (hpm : ∀ j k, st'.pm j = some k → st.pm j = some k)
    (hrm : ∀ k w, st'.rm k = some w → st.rm k = some w) (hsite : st.site ≤ st'.site)
    (hslot : st.slot ≤ st'.slot) (hwr : ∀ i ∈ st.wr, i ∈ st'.wr) : RelB L st' s τ := by
  obtain ⟨ω, hω, hq⟩ := h.wires
  exact ⟨carries_weaken hω hpm _ _ hq, h.parity, fun k hk ↦ h.sites k (hsite.trans hk),
    fun k hk ↦ h.slots k (hslot.trans hk), h.crec,
    fun i h1 h2 hi ↦ h.cfresh i h1 h2 fun hw ↦ hi (hwr i hw), fun k w hk ↦ h.mrec k w (hrm k w hk)⟩

/-! ## Composition -/

theorem Sim.collect {st st' : LinkSt} {C : BaseCom L.dim} {f : Step (Density L.lw)}
    (h : Sim L st st' C f) : ∀ {S : List (State (Density L.lw))} {ps : List (DensityMat L.dim)},
      List.Forall₂ (RelB L st) S ps →
        ∃ T qs, Instrument.collect f S = .ok T ∧ List.Forall₂ (RelB L st') T qs ∧
          c_eval C ps.sum = qs.sum
  | [], [], .nil => ⟨[], [], rfl, .nil, by simp [c_eval_zero]⟩
  | s :: S, p :: ps, .cons h1 h2 => by
      obtain ⟨T1, q1, e1, r1, c1⟩ := h s p h1
      obtain ⟨T2, q2, e2, r2, c2⟩ := h.collect h2
      refine ⟨T1 ++ T2, q1 ++ q2, ?_, List.rel_append r1 r2, ?_⟩
      · simp only [Instrument.collect, e1, e2]
      · rw [List.sum_cons, c_eval_add, c1, c2, List.sum_append]

/-- **Two steps.** -/
theorem Sim.seq {st st₁ st₂ : LinkSt} {A B : BaseCom L.dim} {f g : Step (Density L.lw)}
    (hf : Sim L st st₁ A f) (hg : Sim L st₁ st₂ B g) :
    Sim L st st₂ (Com.useq A B) (fun s ↦ follow (f s) g) := by
  intro s τ h
  obtain ⟨S, ps, e1, r1, c1⟩ := hf s τ h
  obtain ⟨T, qs, e2, r2, c2⟩ := hg.collect r1
  exact ⟨T, qs, by simp only [follow, e1, e2], r2, by rw [c_eval_useq, c1, c2]⟩

theorem Sim.skip (st : LinkSt) : Sim L st st Com.cskip pureStep := fun s τ h ↦
  ⟨[s], [τ], rfl, .cons h .nil, by simp [c_eval_skip]⟩

/-- Two commands that agree on every piece of a branch are interchangeable. -/
theorem Sim.congr {st st' : LinkSt} {A B : BaseCom L.dim} {f : Step (Density L.lw)}
    (h : Sim L st st' A f) (hc : ∀ s τ, RelB L st s τ → c_eval B τ = c_eval A τ) :
    Sim L st st' B f := by
  intro s τ hs
  obtain ⟨S, ps, h1, h2, h3⟩ := h s τ hs
  exact ⟨S, ps, h1, h2, (hc s τ hs).trans h3⟩

/-- **A step under a recorded outcome.**  The record wire holds the branch's own outcome, so the
channel's measurement of that wire selects the same alternative as the instrument's `when`. -/
theorem Sim.guard {st st' : LinkSt} {C : BaseCom L.dim} {f : Step (Density L.lw)}
    (hf : Sim L st st' C f) (hg : Grows st st') {r : CReg} {g w : Nat}
    (hw : guardWire L st r g = some w) :
    Sim L st (st.join st') (Com.meas w C Com.cskip)
      (fun s ↦ if s.records r g then f s else pureStep s) := by
  intro s τ h
  have hs : SuppAt L.dim w (s.records r g) τ := by
    cases r with
    | c =>
      simp only [guardWire] at hw
      split at hw
      · rename_i hi
        cases Option.some.inj hw
        exact h.crec g hi.1 hi.2
      · simp at hw
    | m =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact h.mrec g v hv
  have hcom : c_eval (Com.meas w C Com.cskip) τ =
      c_eval C (conjBy (BaseUCom.proj w L.dim true) τ) + conjBy (BaseUCom.proj w L.dim false) τ :=
    rfl
  rw [hcom]
  cases hb : s.records r g with
  | true =>
    rw [hb] at hs
    obtain ⟨S, ps, h1, h2, h3⟩ := hf s τ h
    refine ⟨S, ps, by simpa [hb] using! h1, ?_, ?_⟩
    · refine h2.imp fun a b hab ↦ hab.weaken (fun j k hj ↦ ?_) (fun k v hk ↦ ?_) le_rfl le_rfl
        fun i hi ↦ hi
      · simp only [LinkSt.join] at hj
        split at hj
        · rename_i e; rw [e]; exact hj
        · simp at hj
      · simp only [LinkSt.join] at hk
        split at hk
        · rename_i e; rw [e]; exact hk
        · simp at hk
    · rw [suppAt_conjBy_eq hs, suppAt_conjBy_kill_tf hs, add_zero, h3]
  | false =>
    rw [hb] at hs
    refine ⟨[s], [τ], by simp [pureStep, hb], .cons ?_ .nil, ?_⟩
    · refine h.weaken (fun j k hj ↦ ?_) (fun k v hk ↦ ?_) hg.site hg.slot hg.wr
      · simp only [LinkSt.join] at hj
        split at hj
        · exact hj
        · simp at hj
      · simp only [LinkSt.join] at hk
        split at hk
        · exact hk
        · simp at hk
    · rw [suppAt_conjBy_kill_ft hs, c_eval_zero, suppAt_conjBy_eq hs]
      simp

#verify_clean RelB.weaken
#verify_clean Sim.seq
#verify_clean Sim.guard

end FormalRV.Compile.Passes.Link
