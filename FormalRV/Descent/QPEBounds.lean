/-
  FormalRV.Descent.QPEBounds
  ──────────────────────────
  **THE PARAMETRIC AXIS BOUND FOR `qpeRots`** — the side condition of `lowerShorQPE_denote`,
  proved once for all parameters instead of `by decide` at one small size.

  `lowerShorQPE_denote` (PauliRotation/…/GadgetLowering.lean:203) needs

      hb : ∀ r ∈ qpeRots (k+1) (gateRots oracleG),
             sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n

  and the repo's only instance (`LoweredInstances.shor15Lowered`) discharges it `by decide` at
  `n = 7`.  That does not scale: the real vanilla-Shor oracle compiles to a `Gate` of width 41 with
  T-count 2646, and `qpeRots` over it has thousands of rotations.

  This module proves the bound **inductively over the ladder's own structure**, mirroring
  `GadgetLowering`'s `kinds_*` family arm for arm (`kinds_csDag` / `kinds_swap` / `kinds_bitRev` /
  `kinds_ladderLow` / `kinds_hLayer` / `kinds_aqft2` / `kinds_qpe`), which does exactly this for the
  Pauli-KIND side condition.  The oracle's own bound is the pre-existing `gateRots_bounded`.

  `GateBridge`'s `hGate_bounded` / `cnotGate_bounded` are `private`, so the two base cases are
  reproved here; they are four lines each.
-/
import FormalRV.PauliRotation.Compiler.QFTLadder
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.QPEBounds

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Framework (Gate)

/-- The property being propagated. -/
abbrev Bounded (n : Nat) (r : Rot) : Prop :=
  sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n

/-! ## §1. Base cases (reproved: the `GateBridge` versions are `private`). -/

theorem hGate_bnd (q n : Nat) (hq : q < n) : ∀ r ∈ (hGate q).flatten, Bounded n r := by
  intro r hr
  simp only [hGate, rot1, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [PauliProduct.width]; omega⟩

theorem cnotGate_bnd (c t n : Nat) (h : c ≠ t) (hc : c < n) (ht : t < n) :
    ∀ r ∈ (cnotGate c t).flatten, Bounded n r := by
  intro r hr
  simp only [cnotGate, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases Nat.lt_or_ge c t with hct | hct
  · rcases hr with rfl | rfl | rfl <;>
      exact ⟨by simp [mk2, hct, sortedStrict], by simp [mk2, hct, PauliProduct.width]; omega⟩
  · have hct' : t < c := by omega
    have hnlt : ¬ c < t := by omega
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨by simp [mk2, hnlt, sortedStrict]; try omega,
             by simp [mk2, hnlt, PauliProduct.width]; omega⟩

/-- `csDagRots t` touches wires `t` and `t+1` only. -/
theorem csDag_bnd (t n : Nat) (ht : t + 1 < n) : ∀ r ∈ csDagRots t, Bounded n r := by
  intro r hr
  simp only [csDagRots, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h <;> subst h <;>
    exact ⟨by simp [sortedStrict], by simp [PauliProduct.width]; omega⟩

/-! ## §2. The ladder, inductively (mirrors `kinds_*` arm for arm). -/

theorem swapRots_bnd (i j n : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    ∀ r ∈ swapRots i j, Bounded n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact cnotGate_bnd i j n hij hi hj r h'
    · exact cnotGate_bnd j i n (Ne.symm hij) hj hi r h'
  · exact cnotGate_bnd i j n hij hi hj r h

theorem bitRev_bnd (k n : Nat) (hk : k ≤ n) : ∀ r ∈ bitRevRots k, Bounded n r := by
  intro r hr
  obtain ⟨i, hi, hri⟩ := List.mem_flatMap.mp hr
  have hik : i < k / 2 := by simpa using List.mem_range.mp hi
  have h1 : i < n := by omega
  have h2 : k - 1 - i < n := by omega
  have hne : i ≠ k - 1 - i := by omega
  exact swapRots_bnd i (k - 1 - i) n hne h1 h2 r hri

theorem ladderLow_bnd : ∀ (t n : Nat), t < n → ∀ r ∈ aqftLadderLow t, Bounded n r
  | 0, _, _, r, hr => by cases hr
  | t + 1, n, htn, r, hr => by
      rcases List.mem_append.mp hr with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact csDag_bnd t n htn r h'
        · exact hGate_bnd t n (by omega) r h'
      · exact ladderLow_bnd t n (by omega) r h

theorem hLayer_bnd (k n : Nat) (hk : k ≤ n) : ∀ r ∈ hLayerRots k, Bounded n r := by
  intro r hr
  obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
  have : q < k := by simpa using List.mem_range.mp hq
  exact hGate_bnd q n (by omega) r hrq

theorem aqft2_bnd : ∀ (k n : Nat), k ≤ n → ∀ r ∈ aqft2Rots k, Bounded n r
  | 0, _, _, r, hr => by cases hr
  | k + 1, n, hkn, r, hr => by
      rcases List.mem_append.mp hr with h | h
      · exact bitRev_bnd (k + 1) n hkn r h
      · rcases List.mem_append.mp h with h' | h'
        · exact hGate_bnd k n (by omega) r h'
        · exact ladderLow_bnd k n (by omega) r h'

/-! ## §3. THE ASSEMBLY — the side condition `lowerShorQPE_denote` needs, parametrically. -/

/-- **★★ `qpeRots` IS AXIS-BOUNDED**, given only that the oracle is.  This is the parametric
replacement for the `by decide` in `LoweredInstances.shor15Lowered`, and it is what lets the
full-Shor lowering be applied at a real oracle width instead of `n = 7`. -/
theorem qpeRots_bnd (k n : Nat) (hk : k ≤ n) (oracle : List Rot)
    (horacle : ∀ r ∈ oracle, Bounded n r) :
    ∀ r ∈ qpeRots k oracle, Bounded n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hLayer_bnd k n hk r h
  · rcases List.mem_append.mp h with h' | h'
    · exact horacle r h'
    · exact aqft2_bnd k n hk r h'

/-- Specialised to a `Gate` oracle: the oracle's own bound is `gateRots_bounded`. -/
theorem qpeRots_gate_bnd (k n : Nat) (hk : k ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    ∀ r ∈ qpeRots k (gateRots g), Bounded n r :=
  qpeRots_bnd k n hk (gateRots g)
    (fun r hr => ⟨(gateRots_bounded g hops r hr).1,
      Nat.le_trans (gateRots_bounded g hops r hr).2 hw⟩)

#verify_clean FormalRV.Descent.QPEBounds.hGate_bnd
#verify_clean FormalRV.Descent.QPEBounds.cnotGate_bnd
#verify_clean FormalRV.Descent.QPEBounds.csDag_bnd
#verify_clean FormalRV.Descent.QPEBounds.swapRots_bnd
#verify_clean FormalRV.Descent.QPEBounds.bitRev_bnd
#verify_clean FormalRV.Descent.QPEBounds.ladderLow_bnd
#verify_clean FormalRV.Descent.QPEBounds.hLayer_bnd
#verify_clean FormalRV.Descent.QPEBounds.aqft2_bnd
#verify_clean FormalRV.Descent.QPEBounds.qpeRots_bnd
#verify_clean FormalRV.Descent.QPEBounds.qpeRots_gate_bnd

end FormalRV.Descent.QPEBounds
