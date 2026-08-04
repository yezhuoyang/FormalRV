/-
  FormalRV.QEC.Semantics.SupportSplit
  ───────────────────────────────────
  **M1 — SUPPORT EXTRACTION BECOMES A FUNCTION.**

  `CliffordGadget` and `MagicTeleport` verify what a gadget measures GIVEN three support lists.
  Every instance so far wrote those lists by hand and checked them against `encSupp` with `decide`.
  That is a verified semantics without a compiler, and it is exactly what "the proof must be
  independent of the program" forbids.

  This module makes the split a function of the operator:

      splitSupp : List Pauli → List Nat × List Nat × List Nat

  and proves, ∀ operator, that the gadget built from it measures that operator back — no
  enumeration, no `decide`, nothing about Shor.

  The three obligations the gadget characterization asks for (`Nodup`, pairwise disjoint, in
  range) all become theorems about `splitSupp`, and the round-trip

      the gadget's reading at every position = the operator's letter there

  is `splitSupp_roundtrip`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.MagicTeleport
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.SS

open FormalRV.Framework.PauliSem
open FormalRV.Framework.CliffordConj
open FormalRV.QEC
open FormalRV.QEC.Sym
open FormalRV.QEC.Semantics.CG
open FormalRV.QEC.Semantics.MT

/-! ## §1. ★ THE SPLIT.

Defined by filtering `range`, so membership is `List.mem_filter` and duplicate-freedom is
`List.nodup_range.filter` — the three obligations the gadget asks for become one-liners. -/

/-- Indices where the operator reads `X`. -/
def xOnly (l : List Pauli) : List Nat :=
  (List.range l.length).filter (fun i => decide (l.getD i Pauli.I = Pauli.X))

/-- Indices where it reads `Z`. -/
def zOnly (l : List Pauli) : List Nat :=
  (List.range l.length).filter (fun i => decide (l.getD i Pauli.I = Pauli.Z))

/-- Indices where it reads `Y` — the overlap of the X- and Z-supports. -/
def yBoth (l : List Pauli) : List Nat :=
  (List.range l.length).filter (fun i => decide (l.getD i Pauli.I = Pauli.Y))

/-- **THE SPLIT**, as a function of the operator. -/
def splitSupp (l : List Pauli) : List Nat × List Nat × List Nat := (xOnly l, zOnly l, yBoth l)

/-! ## §2. ★ MEMBERSHIP IS EXACTLY THE LETTER. -/

theorem mem_xOnly (l : List Pauli) (i : Nat) :
    i ∈ xOnly l ↔ (i < l.length ∧ l.getD i Pauli.I = Pauli.X) := by
  simp [xOnly, List.mem_filter, List.mem_range]

theorem mem_zOnly (l : List Pauli) (i : Nat) :
    i ∈ zOnly l ↔ (i < l.length ∧ l.getD i Pauli.I = Pauli.Z) := by
  simp [zOnly, List.mem_filter, List.mem_range]

theorem mem_yBoth (l : List Pauli) (i : Nat) :
    i ∈ yBoth l ↔ (i < l.length ∧ l.getD i Pauli.I = Pauli.Y) := by
  simp [yBoth, List.mem_filter, List.mem_range]

/-! ## §3. ★★ THE GADGET'S THREE OBLIGATIONS, AS THEOREMS. -/

theorem splitSupp_disjoint_xz (l : List Pauli) (i : Nat) (hi : i ∈ xOnly l) : i ∉ zOnly l := by
  intro hz
  have h1 := ((mem_xOnly l i).mp hi).2
  have h2 := ((mem_zOnly l i).mp hz).2
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem splitSupp_disjoint_xy (l : List Pauli) (i : Nat) (hi : i ∈ xOnly l) : i ∉ yBoth l := by
  intro hy
  have h1 := ((mem_xOnly l i).mp hi).2
  have h2 := ((mem_yBoth l i).mp hy).2
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem splitSupp_disjoint_zy (l : List Pauli) (j : Nat) (hj : j ∈ zOnly l) : j ∉ yBoth l := by
  intro hy
  have h1 := ((mem_zOnly l j).mp hj).2
  have h2 := ((mem_yBoth l j).mp hy).2
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem xOnly_lt (l : List Pauli) (i : Nat) (hi : i ∈ xOnly l) : i < l.length :=
  ((mem_xOnly l i).mp hi).1

theorem zOnly_lt (l : List Pauli) (j : Nat) (hj : j ∈ zOnly l) : j < l.length :=
  ((mem_zOnly l j).mp hj).1

theorem yBoth_lt (l : List Pauli) (k : Nat) (hk : k ∈ yBoth l) : k < l.length :=
  ((mem_yBoth l k).mp hk).1

theorem xOnly_nodup (l : List Pauli) : (xOnly l).Nodup := List.nodup_range.filter _
theorem zOnly_nodup (l : List Pauli) : (zOnly l).Nodup := List.nodup_range.filter _
theorem yBoth_nodup (l : List Pauli) : (yBoth l).Nodup := List.nodup_range.filter _

/-! ## §4. ★★★ THE ROUND-TRIP.

The gadget built from `splitSupp l`, run on the canonical input, reads back exactly `l`. -/

/-- The canonical input on `n` data qubits with the ancilla at index `n`. -/
def ancAt (n : Nat) : PauliString :=
  ⟨Phase.plus, (List.range (n + 1)).map (fun i => if i = n then Pauli.X else Pauli.I)⟩

theorem ancAt_len (n : Nat) : (ancAt n).ops.length = n + 1 := by simp [ancAt]

theorem ancAt_anc (n : Nat) : (ancAt n).ops.getD n Pauli.I = Pauli.X := by
  simp [ancAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : n < n + 1)]

theorem ancAt_data (n j : Nat) (hj : j < n) : (ancAt n).ops.getD j Pauli.I = Pauli.I := by
  have hjn : j ≠ n := by omega
  simp [ancAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : j < n + 1), hjn]

/-- **★★★ M1 — THE GADGET BUILT BY `splitSupp` MEASURES THE OPERATOR IT WAS BUILT FROM.**

For every operator `l` on `n` data qubits, the compiled circuit's conjugated observable reads
`l`'s letter at every data position and `X` on the ancilla.  ∀-quantified in the operator, no
enumeration, no `decide`, and nothing about any particular program. -/
theorem splitSupp_roundtrip (l : List Pauli) (n : Nat) (hn : l.length = n) :
    ∀ j < n, (pauliMeasConj (xOnly l) (zOnly l) (yBoth l) n (ancAt n)).ops.getD
        j Pauli.I = l.getD j Pauli.I := by
  have hlen : (ancAt n).ops.length = n + 1 := ancAt_len n
  have hrx : ∀ i ∈ xOnly l, i < (ancAt n).ops.length := by
    intro i hi; rw [hlen]; have := xOnly_lt l i hi; omega
  have hrz : ∀ i ∈ zOnly l, i < (ancAt n).ops.length := by
    intro i hi; rw [hlen]; have := zOnly_lt l i hi; omega
  have hry : ∀ i ∈ yBoth l, i < (ancAt n).ops.length := by
    intro i hi; rw [hlen]; have := yBoth_lt l i hi; omega
  have hax : n ∉ xOnly l := by
    intro h; have := xOnly_lt l n h; omega
  have haz : n ∉ zOnly l := by
    intro h; have := zOnly_lt l n h; omega
  have hay : n ∉ yBoth l := by
    intro h; have := yBoth_lt l n h; omega
  obtain ⟨hX, hZ, hY, _⟩ :=
    pauliMeas_characterization (xOnly l) (zOnly l) (yBoth l) n (ancAt n)
      (by rw [hlen]; omega) hax haz hay
      (xOnly_nodup l) (zOnly_nodup l) (yBoth_nodup l)
      (splitSupp_disjoint_xz l) (splitSupp_disjoint_xy l) (splitSupp_disjoint_zy l)
      (ancAt_anc n) hrx hrz hry
      (fun i hi => ancAt_data n i (by have := xOnly_lt l i hi; omega))
      (fun i hi => ancAt_data n i (by have := zOnly_lt l i hi; omega))
      (fun i hi => ancAt_data n i (by have := yBoth_lt l i hi; omega))
  intro j hj
  cases hl : l.getD j Pauli.I with
  | I =>
      -- an identity position is in no support, so the gadget leaves it alone
      have hjx : j ∉ xOnly l := by
        intro h; have hq := ((mem_xOnly l j).mp h).2; rw [hl] at hq; exact absurd hq (by decide)
      have hjz : j ∉ zOnly l := by
        intro h; have hq := ((mem_zOnly l j).mp h).2; rw [hl] at hq; exact absurd hq (by decide)
      have hjy : j ∉ yBoth l := by
        intro h; have hq := ((mem_yBoth l j).mp h).2; rw [hl] at hq; exact absurd hq (by decide)
      have hjn : j ≠ n := by omega
      show (cyFold _ n (czFold _ n (xMeasGadgetConj _ n (ancAt n)))).ops.getD j Pauli.I = _
      rw [cyFold_untouched _ n j hjn _ hjy]
      show (czFold _ n (xMeasGadgetConj _ n (ancAt n))).ops.getD j Pauli.I = _
      rw [czFold_untouched _ n j hjn _ hjz]
      obtain ⟨_, _, hxU⟩ :=
        xMeasGadget_characterization (xOnly l) n (ancAt n) (by rw [hlen]; omega) hax
          (xOnly_nodup l) (ancAt_anc n) hrx
          (fun i hi => ancAt_data n i (by have := xOnly_lt l i hi; omega))
      rw [hxU j hjn hjx, ancAt_data n j hj]
  | X =>
      have hjx : j ∈ xOnly l := (mem_xOnly l j).mpr ⟨by omega, hl⟩
      exact hX j hjx
  | Y =>
      have hjy : j ∈ yBoth l := (mem_yBoth l j).mpr ⟨by omega, hl⟩
      exact hY j hjy
  | Z =>
      have hjz : j ∈ zOnly l := (mem_zOnly l j).mpr ⟨by omega, hl⟩
      exact hZ j hjz

/-! ## §5. ★ NON-VACUITY. -/

/-- **★ THE SPLIT IS ATTRIBUTABLE**, on a mixed operator carrying all three letters. -/
theorem splitSupp_example :
    splitSupp [Pauli.Y, Pauli.X, Pauli.I, Pauli.Z] = ([1], [3], [0]) := by decide

/-- ...and it is not the constant empty split. -/
theorem splitSupp_not_trivial :
    splitSupp [Pauli.Y, Pauli.X, Pauli.I, Pauli.Z] ≠ ([], [], []) := by decide

/-! ## §6. THE GATE. -/

#verify_clean mem_xOnly
#verify_clean mem_zOnly
#verify_clean mem_yBoth
#verify_clean splitSupp_disjoint_xz
#verify_clean splitSupp_disjoint_xy
#verify_clean splitSupp_disjoint_zy
#verify_clean xOnly_nodup
#verify_clean zOnly_nodup
#verify_clean yBoth_nodup
#verify_clean ancAt_anc
#verify_clean ancAt_data
#verify_clean splitSupp_roundtrip
#verify_clean splitSupp_example
#verify_clean splitSupp_not_trivial

end FormalRV.QEC.Semantics.SS
