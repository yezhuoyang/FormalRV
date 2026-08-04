/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Flatten
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  The FLATTENING infrastructure for a **∀-`d`** `LowersToReader`.

  ## Why this exists — the one hard prerequisite

  `QROM/Shipped/Lowering.lean`'s `LowersToReader env aenv prog c := eflat (toEGate env aenv prog)
  = eflat c.impl` says "the frozen program IS the reader" (`SegCfg.impl = unaryQROMAt …`).  Every
  other QROM obligation is already generic in it:

  * `denote_eq_reader_of_lowersToReader` (`Shipped/Lowering.lean:90`),
  * `functionalCorrect_of_lowersToReader` (`Shipped/Functional.lean:63`),
  * `restoresBorrowed_of_lowersToReader` / `resetSafe_of_lowersToReader` (`Shipped/Workspace.lean:72,93`),

  and the reader's own semantics `functionalCorrect_reader` (`QROM/Functional.lean:66`) is ∀-`SegCfg`
  while `toffoli_unaryQROMAt` (`MeasUncomputeAt.lean:114`) is ∀-`d`.  **The single thing pinned to
  one configuration is `LowersToReader` itself** — `segProg_lowersToReader` is `by decide` at
  `d = 3`, and GE2021 runs at `w ≈ 10`.  Discharge it ∀-`d` and the whole QROM column, plus the
  per-window Toffoli constant every fold theorem in `Fold/` and `Modexp/` carries as a hypothesis,
  becomes unconditional.

  ## Why it is tractable: the two recursions are IDENTICAL

  Program (`unaryQROMSeg`, `GidneyPrograms.lean:149-182`), node arm at `d ≠ 0`:

      CCX ctrl (addrBase+d-1) (ancBase+d-1) ⨾ rec(d-1, ctrl:=ancBase+d-1, base+2^(d-1))
        ⨾ CX ctrl (ancBase+d-1) ⨾ rec(d-1, ctrl:=ancBase+d-1, base)
        ⨾ CX ctrl (ancBase+d-1) ⨾ mz (ancBase+d-1)

  Circuit (`unaryQROMAt`, `MeasUncomputeAt.lean:71-82`), at `d+1`: the SAME six factors, in the
  same order, differing only in `seq` ASSOCIATION — which `eflat` erases
  (`eflat (.seq a b) = eflat a ++ eflat b`).  That is exactly why `LowersToReader` was stated
  through `eflat` rather than as a term equality.

  ## What is proved HERE, and what remains

  This module supplies the **leaf** half — the base case of that induction — and the cascade
  flattening it needs.  The leaf is the fiddly half: the program emits its word CNOTs by iterating
  `j = 0 … W-1` and using index `W-1-j` (descending), while the repo's `cx_gates_from_indices`
  emits its list BACK TO FRONT and `wordCnotsAt` builds that list ASCENDING by `filterMap`.  Three
  different orderings that have to be shown to agree.

  They do, and the bridge is `EGateFlatten.range_map_desc` (`(range W).map (W-1-·) = (range W).reverse`):
  once both sides are expressed over the REVERSED range, the equality is one list induction
  (`flatMap_filterMap_cx`).

  ⚠ **Still open, and not hidden:** the NODE induction on `d`, and the fuel lemma relating
  `Circ.instantiate` at fuel `≥ 6d+5` to the structural recursion.  Neither is started here.  What
  is here is the base case and the reusable list machinery — the part that had no precedent.
-/
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
import FormalRV.Arithmetic.UnaryLookup.UnaryLookupDefinitions
import FormalRV.Arithmetic.Windowed.WindowedCircuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.WindowedCircuit (wordCnotsAt)

set_option autoImplicit false

/-! ## §1. The repo's CNOT cascade, flattened

`cx_gates_from_indices ctrl (t :: ts) = seq (cx_gates_from_indices ctrl ts) (CX ctrl t)`
(`UnaryLookupDefinitions.lean:160-162`) — it emits the index list BACK TO FRONT.  Flattened, that
is exactly the reversed list. -/

/-- **The cascade IS its reversed index list.**  No such lemma existed; `gcount_cx_gates_from_indices`
counts it and `cx_gates_from_indices_wt` types it, but nothing said what it emits. -/
theorem gflat_cx_gates_from_indices (ctrl : Nat) :
    ∀ xs : List Nat,
      gflat (cx_gates_from_indices ctrl xs) = xs.reverse.map (fun t => Gate.CX ctrl t) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons t ts ih =>
      show gflat (cx_gates_from_indices ctrl ts) ++ gflat (Gate.CX ctrl t) = _
      rw [ih, List.reverse_cons, List.map_append]
      rfl

/-! ## §2. The list identity underneath the leaf

The program's per-`j` emission is `if bit then [one CNOT] else []` — a `flatMap`.  The repo's is a
`filterMap` followed by a `map`.  Over the SAME list they agree. -/

/-- **`flatMap`-of-guard = `map`-of-`filterMap`.**  Stated over an arbitrary list so it applies to
the reversed range without a second induction. -/
theorem flatMap_filterMap_cx (ctrl : Nat) (pos : Nat → Nat) (Tv : Nat) :
    ∀ l : List Nat,
      l.flatMap (fun j => if Tv.testBit j then [Sum.inl (Gate.CX ctrl (pos j))]
                          else ([] : List (Gate ⊕ Nat)))
        = ((l.filterMap (fun j => if Tv.testBit j then some (pos j) else none)).map
            (fun t => Gate.CX ctrl t)).map Sum.inl := by
  intro l
  induction l with
  | nil => rfl
  | cons j js ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      by_cases h : Tv.testBit j
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h]
        rfl

/-! ## §3. ★ THE LEAF CASE

The program's leaf loop, flattened, IS the reader's leaf.  Stated over the abstract emission so it
is independent of how the caller spells the position map — `posSeg` instantiates it. -/

/-- **★ The QROM leaf lowering, at every width.**

Left: the frozen program's leaf, flattened — `j` ascending over `[0, W)`, emitting at index
`W-1-j`, a CNOT exactly when that bit of the table word is set.
Right: the reader's leaf, flattened — `cx_gates_from_indices` over `wordCnotsAt`.

The two orderings agree, and this is the base case of the ∀-`d` induction. -/
theorem qrom_leaf_flat (ctrl W : Nat) (pos : Nat → Nat) (Tv : Nat) :
    (List.range W).flatMap (fun k =>
        if Tv.testBit (W - 1 - k) then [Sum.inl (Gate.CX ctrl (pos (W - 1 - k)))]
        else ([] : List (Gate ⊕ Nat)))
      = eflat (EGate.base (cx_gates_from_indices ctrl (wordCnotsAt pos W Tv))) := by
  -- RIGHT: unfold the reader's leaf to a reversed `filterMap`.
  show _ = (gflat (cx_gates_from_indices ctrl (wordCnotsAt pos W Tv))).map Sum.inl
  rw [gflat_cx_gates_from_indices]
  show _ = (((wordCnotsAt pos W Tv).reverse).map (fun t => Gate.CX ctrl t)).map Sum.inl
  -- LEFT: the descending reindex IS `List.reverse`.
  have hleft : (List.range W).flatMap (fun k =>
        if Tv.testBit (W - 1 - k) then [Sum.inl (Gate.CX ctrl (pos (W - 1 - k)))]
        else ([] : List (Gate ⊕ Nat)))
      = ((List.range W).map (fun j => W - 1 - j)).flatMap (fun j =>
          if Tv.testBit j then [Sum.inl (Gate.CX ctrl (pos j))]
          else ([] : List (Gate ⊕ Nat))) := by
    rw [List.flatMap_map]
  rw [hleft, range_map_desc, flatMap_filterMap_cx, List.filterMap_reverse]
  rfl

/-! ## §4. ANTI-VACUITY — the leaf really emits, and the ORDER is load-bearing -/

/-- **The leaf is not the empty list.**  At `W = 3`, `Tv = 5 = 0b101`, the reader's leaf emits two
CNOTs — so §3 is an equality between non-empty lists. -/
theorem qrom_leaf_nonempty :
    (eflat (EGate.base (cx_gates_from_indices 9 (wordCnotsAt (fun j => 10 + j) 3 5)))).length
      = 2 := by decide

/-- **★ The ORDER is load-bearing, not incidental.**  The reader emits DESCENDING — bit 2 before
bit 0 — which is why the program's `W-1-j` reindex is required and why `range_map_desc` is the
bridge.  A naive ascending transcription would produce the reversed list and §3 would be false. -/
theorem qrom_leaf_is_descending :
    eflat (EGate.base (cx_gates_from_indices 9 (wordCnotsAt (fun j => 10 + j) 3 5)))
      = [Sum.inl (Gate.CX 9 12), Sum.inl (Gate.CX 9 10)] := by decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.gflat_cx_gates_from_indices
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.flatMap_filterMap_cx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.qrom_leaf_flat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.qrom_leaf_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.qrom_leaf_is_descending
