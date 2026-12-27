import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.QParamSpecPPM.Semantics.CleanLowering

/-!
# The `H` loop: `n` compiled PPM `H` cells encapsulate `n` Hadamards

This module proves that a loop `for 0 ≤ i < n:` of compiled PPM `H` cells lowers `n` Hadamards up
to the folded junk, on inputs clean on the shared ladder ancilla and every record
(`hLoop_lowers`, and `hLoop_lowers_affine` for the `.prog` layout `H` on `off + k`).  The wire
hypotheses are collected in `LoopWires`.

No reasoning is done about the `2^(9n)` measurement branches of `n` compiled Hadamards.  The `H`
cell is proved once (`hCell_encapsulates`: three quarter-rotations on clean ancillas are `H_Q` up
to a resource-local junk), and this file folds that fact along a loop with the generic fold rule
`encapsulatesGateOn_foldl_from_skip`.  The fold rule's obligations are discharged from wire
arithmetic alone:

| obligation | discharged by |
|---|---|
| each trip encapsulates its gate | `hCell_encapsulates`, at trip `k`'s wires |
| trip `k`'s junk commutes with trip `j`'s gate | `qrJunk_commutes_onWire`: `Q j` is none of `k`'s ancillas/records |
| trip `k` leaves trip `j`'s clean set clean | `qrJunk_keeps_clean` ×3 and `cleanOn_conjBy_pad`: `k`'s wires miss `j`'s records, and `M` is untouched by the junk |

The ladder ancilla `M` is shared by every trip.  That is why the fold rule carries the strong
preservation hypothesis (`CleanOn (W k) ρ → CleanOn (W j) ρ → CleanOn (W j) (c_eval (F k) ρ)`):
trip `k` returns `M` clean only when it found `M` clean, which is what `hCell_encapsulates` says.

The wires are abstract functions of the trip index (`Q i`, `A i k`, `R i m`, shared `M`) so that
one theorem serves the program loop (`Q i = off + i`), the `nparH` gadget loop
(`Q i = off + base + i`) and any relabelling the emitter chooses.  The hypotheses are three list
statements — in range, no duplicates within a trip, disjoint across trips — each of which is an
`omega` at any concrete affine instantiation.

The trip body is also abstract (`F k`, with `c_eval (F k) = c_eval (hCellF … k)` pointwise),
because the artifact's body is one flat right-nested chain of fifteen leaves while the proved
cell is grouped by rotation — `c_eval` cannot tell them apart, `rw` can.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.HLoopEncapsulation

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk
open Matrix

/-! ## §1 The wires of a trip -/

/-- Trip `i`'s nine record slots: `R i 0 … R i 8`, three per rotation `(rr, r0, r1)`. -/
def hCellRec (R : Nat → Nat → Nat) (i : Nat) : List Nat :=
  [R i 0, R i 1, R i 2, R i 3, R i 4, R i 5, R i 6, R i 7, R i 8]

/-- Trip `i`'s private non-data wires: three rotation ancillas and nine records, in the order
`hCell_encapsulates` reads them. -/
def hCellPriv (A R : Nat → Nat → Nat) (i : Nat) : List Nat :=
  [A i 0, R i 0, R i 1, R i 2, A i 1, R i 3, R i 4, R i 5, A i 2, R i 6, R i 7, R i 8]

/-- Trip `i`'s fourteen wires — `hCell_encapsulates`'s list, verbatim: data, shared ladder
ancilla, then the private twelve. -/
def hCellWires (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat) (i : Nat) : List Nat :=
  Q i :: M :: hCellPriv A R i

/-- The wires trip `i` must find clean: the shared ancilla and its own records.  Not the
rotation ancillas — each is reset by its own `mzInto`. -/
def hCellClean (M : Nat) (R : Nat → Nat → Nat) (i : Nat) : List Nat :=
  M :: hCellRec R i

/-- The loop's clean set: `M` and every trip's records. -/
def hLoopClean (M : Nat) (R : Nat → Nat → Nat) (n : Nat) : List Nat :=
  M :: (List.range n).flatMap (hCellRec R)

/-- Trip `i`'s body, grouped by rotation. -/
noncomputable def hCellF (dim : Nat) (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat)
    (i : Nat) : BaseCom dim :=
  hCellComC dim (Q i) M (A i 0) (R i 0) (R i 1) (R i 2) (A i 1) (R i 3) (R i 4) (R i 5)
    (A i 2) (R i 6) (R i 7) (R i 8)

/-- Trip `i`'s junk — `hCellJunk`, bracketed as the sequence rule produces it. -/
noncomputable def hCellJ (dim : Nat) (A R : Nat → Nat → Nat) (i : Nat) :
    DensityMat dim → DensityMat dim :=
  hCellJunk dim (A i 0) (R i 0) (R i 1) (R i 2) (A i 1) (R i 3) (R i 4) (R i 5)
    (A i 2) (R i 6) (R i 7) (R i 8)

/-! ## §2 Wire arithmetic, once -/

/-- From one trip's `Nodup`: the data wire and the ladder ancilla miss every private wire, and
miss each other. -/
theorem head_facts {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat} {k : Nat}
    (hnd : (hCellWires Q M A R k).Nodup) :
    (∀ v ∈ hCellPriv A R k, Q k ≠ v) ∧ (∀ v ∈ hCellPriv A R k, M ≠ v) ∧ Q k ≠ M := by
  rw [hCellWires, List.nodup_cons, List.nodup_cons] at hnd
  obtain ⟨hQ, hM, _⟩ := hnd
  refine ⟨fun v hv h => hQ ?_, fun v hv h => hM ?_, fun h => hQ ?_⟩
  · rw [h]; exact List.mem_cons_of_mem _ hv
  · rw [h]; exact hv
  · rw [h]; simp

theorem mem_priv_of_mem_rec {A R : Nat → Nat → Nat} {j w : Nat} (h : w ∈ hCellRec R j) :
    w ∈ hCellPriv A R j := by
  simp only [hCellRec, hCellPriv, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]

theorem mem_wires_of_mem_clean {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat} {j w : Nat}
    (h : w ∈ hCellClean M R j) : w ∈ hCellWires Q M A R j := by
  rcases List.mem_cons.1 h with h | h
  · rw [h]; simp [hCellWires]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_priv_of_mem_rec h))

/-- The section's standing hypotheses, bundled so the three obligations below can share them. -/
structure LoopWires (dim n : Nat) (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat) : Prop where
  lt   : ∀ i < n, ∀ w ∈ hCellWires Q M A R i, w < dim
  nd   : ∀ i < n, (hCellWires Q M A R i).Nodup
  disj : ∀ i < n, ∀ j < n, i ≠ j →
           ∀ w ∈ Q i :: hCellPriv A R i, ∀ w' ∈ Q j :: hCellPriv A R j, w ≠ w'

namespace LoopWires

variable {dim n : Nat} {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat}

/-- Trip `j`'s data wire misses every private wire of trip `k` — the same trip or another. -/
theorem data_misses_priv (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n) :
    ∀ v ∈ hCellPriv A R k, Q j ≠ v := by
  intro v hv
  by_cases hkj : k = j
  · subst hkj; exact (head_facts (H.nd k hk)).1 v hv
  · exact H.disj j hj k hk (Ne.symm hkj) (Q j) (by simp) v (List.mem_cons_of_mem _ hv)

/-- Every wire trip `j` must find clean is in range and misses every private wire of a different
trip `k`. -/
theorem clean_misses_priv (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n)
    (hjk : j ≠ k) : ∀ w ∈ hCellClean M R j, w < dim ∧ ∀ v ∈ hCellPriv A R k, w ≠ v := by
  intro w hw
  refine ⟨H.lt j hj w (mem_wires_of_mem_clean hw), ?_⟩
  rcases List.mem_cons.1 hw with h | h
  · rw [h]; exact (head_facts (H.nd k hk)).2.1
  · intro v hv
    exact H.disj j hj k hk hjk w (List.mem_cons_of_mem _ (mem_priv_of_mem_rec h))
      v (List.mem_cons_of_mem _ hv)

/-- Trip `k`'s data wire misses every wire a different trip `j` must find clean. -/
theorem data_misses_clean (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n)
    (hjk : j ≠ k) : ∀ w ∈ hCellClean M R j, Q k ≠ w := by
  intro w hw
  rcases List.mem_cons.1 hw with h | h
  · rw [h]; exact (head_facts (H.nd k hk)).2.2
  · exact H.disj k hk j hj (Ne.symm hjk) (Q k) (by simp) w
      (List.mem_cons_of_mem _ (mem_priv_of_mem_rec h))

end LoopWires

/-! ## §3 The three fold obligations -/

/-- **(leaf)** Trip `k` encapsulates `H (Q k)` — `hCell_encapsulates` at trip `k`'s wires. -/
theorem hCellF_encapsulates {dim n : Nat} {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n Q M A R) {k : Nat} (hk : k < n) :
    EncapsulatesGateOn (hCellClean M R k) (hCellF dim Q M A R k) (BaseUCom.H (Q k))
      (hCellJ dim A R k) :=
  hCell_encapsulates dim (Q k) M (A k 0) (R k 0) (R k 1) (R k 2) (A k 1) (R k 3) (R k 4) (R k 5)
    (A k 2) (R k 6) (R k 7) (R k 8) (H.lt k hk) (H.nd k hk)

/-- **(transparency)** Trip `k`'s junk commutes with trip `j`'s gate: `H (Q j)` is a one-wire
gate on a wire none of `k`'s junk touches. -/
theorem hCellJ_commutes {dim n : Nat} {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n) :
    JunkCommutesWith (hCellJ dim A R k) (Com.embedU (BaseUCom.H (Q j) : BaseUCom dim)) := by
  have hQj : Q j < dim := H.lt j hj (Q j) (by simp [hCellWires])
  have hs := H.data_misses_priv hk hj
  simp only [hCellPriv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
             forall_eq] at hs
  obtain ⟨hA0, hR0, hR1, hR2, hA1, hR3, hR4, hR5, hA2, hR6, hR7, hR8⟩ := hs
  unfold hCellJ hCellJunk
  refine junkCommutesWith_comp ?_ (junkCommutesWith_comp ?_ ?_)
  · exact qrJunk_commutes_onWire hQj hA0 hR0 hR1 hR2 (onWire_H dim (Q j))
  · exact qrJunk_commutes_onWire hQj hA1 hR3 hR4 hR5 (onWire_H dim (Q j))
  · exact qrJunk_commutes_onWire hQj hA2 hR6 hR7 hR8 (onWire_H dim (Q j))

/-- **(preservation)** Trip `k`, on an input clean on its wires, leaves a different trip `j`'s
clean set clean.  This is where the shared `M` is paid for: the trip is rewritten to
`junk ∘ H_(Q k)` by the leaf — which needs `M` clean on entry — and the junk then provably
touches only `k`'s own ancillas and records. -/
theorem hCellF_preserves {dim n : Nat} {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n) (hjk : j ≠ k)
    (ρ : DensityMat dim) (hρk : CleanOn dim (hCellClean M R k) ρ)
    (hρj : CleanOn dim (hCellClean M R j) ρ) :
    CleanOn dim (hCellClean M R j) (c_eval (hCellF dim Q M A R k) ρ) := by
  rw [hCellF_encapsulates H hk ρ hρk, c_eval_embedU_conj, uc_eval_H_eq]
  have hsep := H.clean_misses_priv hk hj hjk
  have hQ := H.data_misses_clean hk hj hjk
  have hr : ∀ m, R k m ∈ hCellPriv A R k → R k m < dim := fun m hm =>
    H.lt k hk (R k m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  unfold hCellJ hCellJunk
  simp only [Function.comp]
  refine qrJunk_keeps_clean (hr 7 (by simp [hCellPriv])) ?_ _
    (qrJunk_keeps_clean (hr 4 (by simp [hCellPriv])) ?_ _
      (qrJunk_keeps_clean (hr 1 (by simp [hCellPriv])) ?_ _
        (cleanOn_conjBy_pad hMatrix hQ hρj)))
  all_goals
    intro w hw
    obtain ⟨hwd, hwp⟩ := hsep w hw
    exact ⟨hwd, hwp _ (by simp [hCellPriv]), hwp _ (by simp [hCellPriv]),
      hwp _ (by simp [hCellPriv]), hwp _ (by simp [hCellPriv])⟩

/-! ## §4 The loop -/

/-- **`n` compiled `H` cells lower `n` Hadamards, up to the folded junk, on inputs clean
on `M` and every record.**

The trip bodies `F k` are whatever the artifact lowers to, tied to the proved cell only through
`c_eval`; the wires are any functions satisfying `LoopWires`. -/
theorem hLoop_lowers (dim n : Nat) (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat)
    (H : LoopWires dim n Q M A R)
    (F : Nat → BaseCom dim)
    (hF : ∀ k < n, ∀ ρ, c_eval (F k) ρ = c_eval (hCellF dim Q M A R k) ρ) :
    LowersUpToJunkOn (hLoopClean M R n)
      ((List.range n).foldl (fun acc k => Com.useq acc (F k)) Com.cskip)
      ((List.range n).foldl (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (Q k))))
        Com.cskip)
      (junkFoldL (hCellJ dim A R) (List.range n) id) := by
  refine encapsulatesGateOn_foldl_from_skip F (fun k => BaseUCom.H (Q k)) (hCellJ dim A R)
    (hCellClean M R) (List.range n) List.nodup_range ?_ ?_ ?_ (hLoopClean M R n) ?_
  · intro k hk
    rw [List.mem_range] at hk
    intro ρ hρ
    rw [hF k hk ρ]
    exact hCellF_encapsulates H hk ρ hρ
  · intro k hk j hj
    rw [List.mem_range] at hk hj
    exact hCellJ_commutes H hk hj
  · intro k hk j hj hjk ρ hρk hρj
    rw [List.mem_range] at hk hj
    rw [hF k hk ρ]
    exact hCellF_preserves H hk hj hjk ρ hρk hρj
  · intro j hj w hw
    rcases List.mem_cons.1 hw with h | h
    · rw [h]; simp [hLoopClean]
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, h⟩)

/-- The same, with the source loop written as the `.prog` rail writes it: `H` on `off + k`. -/
theorem hLoop_lowers_affine (dim n off : Nat) (M : Nat) (A R : Nat → Nat → Nat)
    (H : LoopWires dim n (fun i => off + i) M A R)
    (F : Nat → BaseCom dim)
    (hF : ∀ k < n, ∀ ρ, c_eval (F k) ρ = c_eval (hCellF dim (fun i => off + i) M A R k) ρ) :
    LowersUpToJunkOn (hLoopClean M R n)
      ((List.range n).foldl (fun acc k => Com.useq acc (F k)) Com.cskip)
      ((List.range n).foldl (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + k))))
        Com.cskip)
      (junkFoldL (hCellJ dim A R) (List.range n) id) :=
  hLoop_lowers dim n (fun i => off + i) M A R H F hF

end FormalRV.QParamPPM.HLoopEncapsulation
