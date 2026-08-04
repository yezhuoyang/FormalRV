/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.WellTyped
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★ **`Gate.WellTyped` FOR THE CORRECTED QROM READER, FROM WIRE BOUNDS.**

  ## What this closes

  `QROM/CoherentReader.qromXCoh_channel` and `qromXCoh_channel_parametric` are the semantic-correctness
  theorems for the corrected QRAM read — coherence-transparent on an arbitrary finite superposition of
  clean-ancilla branches, at every depth, layout and control.  Their own header says so:

      "The only hypotheses left are `Gate.WellTyped` per leaf — wire-bound facts about the ambient
       `dim`, which is where and only where `dim` enters."

  That `hwt` is stated as well-typedness of two FOLDS, so a caller could not discharge it without
  redoing an induction.  This module does the induction once, so the obligation becomes plain WIRE
  BOUNDS — `ctrl < dim`, each word position `< dim`, and `ctrl` distinct from each — which is what a
  layout column already proves.

  ⚠ **SCOPE, corrected — read §4's own note before citing this module.**  The discharge is PER
  CONTROL (`hwt_of_bounds`).  It does NOT remove `hwt` from `qromXCoh_channel` outright: that theorem
  needs the obligation for a FAMILY of controls, because the reader's recursion introduces
  `ancBase + j`.  A first version of §4 claimed the outright removal via `∀ ctrl, ctrl < dim`, which is
  UNSATISFIABLE and therefore vacuous; `no_universal_control_bound` now sits here to prevent that.

  ## The three rungs

  §1  `wellTyped_foldl_seq` — a `Gate.seq` fold is well-typed iff every cell is (plus `0 < dim` for
      the `Gate.I` seed).  Generic; nothing QROM-specific.
  §2  `leafCell_wellTyped` — each leaf cell is `CX ctrl (posSeg …)` or `Gate.I`, so wire bounds suffice.
  §3  `cx_gates_from_indices_wellTyped` — the word-CNOT cascade, by induction on the index list.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.CoherentReader
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader (leafCell)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)

set_option autoImplicit false

/-! ## §1. THE FOLD RULE -/

/-- Well-typedness is preserved by appending a well-typed cell, along any accumulator. -/
theorem wellTyped_foldl_seq_acc (dim : Nat) (f : Nat → Gate) (l : List Nat) :
    ∀ acc : Gate, Gate.WellTyped dim acc → (∀ k ∈ l, Gate.WellTyped dim (f k)) →
      Gate.WellTyped dim (l.foldl (fun a k => Gate.seq a (f k)) acc) := by
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons k l ih =>
      intro acc hacc hcells
      exact ih (Gate.seq acc (f k))
        ⟨hacc, hcells k (List.mem_cons_self ..)⟩
        (fun j hj => hcells j (List.mem_cons_of_mem k hj))

/-- **★★★ A `Gate.seq` FOLD FROM `Gate.I` IS WELL-TYPED WHEN EVERY CELL IS.**

Generic — this is the rung every fold-shaped `Gate` term in the repo needs and none had. -/
theorem wellTyped_foldl_seq (dim : Nat) (hd : 0 < dim) (f : Nat → Gate) (l : List Nat)
    (hcells : ∀ k ∈ l, Gate.WellTyped dim (f k)) :
    Gate.WellTyped dim (l.foldl (fun a k => Gate.seq a (f k)) Gate.I) :=
  wellTyped_foldl_seq_acc dim f l Gate.I hd hcells

/-! ## §2. THE LEAF CELLS -/

/-- **★★★ EACH LEAF CELL IS WELL-TYPED FROM WIRE BOUNDS ALONE.**

`leafCell` is `CX ctrl (posSeg …)` when the table bit is set and `Gate.I` otherwise, so the only facts
needed are that both wires are in range and distinct. -/
theorem leafCell_wellTyped (dim : Nat) (hd : 0 < dim)
    (W posBase posStride segLen segStride tOff ctrl base : Nat)
    (env : VarEnv) (aenv : ArrEnv) (k : Nat)
    (hctrl : ctrl < dim)
    (hpos : posSeg posBase segStride posStride segLen (W - 1 - (0 + k)) < dim)
    (hne : ctrl ≠ posSeg posBase segStride posStride segLen (W - 1 - (0 + k))) :
    Gate.WellTyped dim
      (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k) := by
  show Gate.WellTyped dim (if _ then _ else _)
  by_cases h : ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv).testBit (W - 1 - (0 + k))
  · rw [if_pos h]; exact ⟨hctrl, hpos, hne⟩
  · rw [if_neg h]; exact hd

/-- **★★★★ …HENCE THE WHOLE LEAF FOLD IS WELL-TYPED.**

This is the FIRST conjunct of `CoherentReader`'s `hwt`, discharged from wire bounds. -/
theorem leafFold_wellTyped (dim : Nat) (hd : 0 < dim)
    (W posBase posStride segLen segStride tOff ctrl base : Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hctrl : ctrl < dim)
    (hpos : ∀ k ∈ List.range W,
      posSeg posBase segStride posStride segLen (W - 1 - (0 + k)) < dim)
    (hne : ∀ k ∈ List.range W,
      ctrl ≠ posSeg posBase segStride posStride segLen (W - 1 - (0 + k))) :
    Gate.WellTyped dim ((List.range W).foldl
      (fun a k => Gate.seq a (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
      Gate.I) :=
  wellTyped_foldl_seq dim hd _ _ (fun k hk =>
    leafCell_wellTyped dim hd W posBase posStride segLen segStride tOff ctrl base env aenv k
      hctrl (hpos k hk) (hne k hk))

/-! ## §3. THE WORD-CNOT CASCADE -/

/-- **★★★ THE CX CASCADE IS WELL-TYPED FROM WIRE BOUNDS.**

`cx_gates_from_indices ctrl xs` is a right fold of `CX ctrl t` over `xs` seeded at `Gate.I`
(`UnaryLookupDefinitions.lean:160-162`).  This is the SECOND conjunct of `CoherentReader`'s `hwt`. -/
theorem cx_gates_from_indices_wellTyped (dim ctrl : Nat) (hd : 0 < dim) (hctrl : ctrl < dim) :
    ∀ (xs : List Nat), (∀ t ∈ xs, t < dim ∧ ctrl ≠ t) →
      Gate.WellTyped dim (FormalRV.BQAlgo.cx_gates_from_indices ctrl xs)
  | [], _ => hd
  | t :: xs, h =>
      ⟨cx_gates_from_indices_wellTyped dim ctrl hd hctrl xs
          (fun u hu => h u (List.mem_cons_of_mem t hu)),
       hctrl, (h t (List.mem_cons_self ..)).1, (h t (List.mem_cons_self ..)).2⟩

/-- Membership in `wordCnotsAt` is exactly "some in-range word position". -/
theorem mem_wordCnotsAt (pos : Nat → Nat) (W Tv t : Nat)
    (h : t ∈ FormalRV.Shor.WindowedCircuit.wordCnotsAt pos W Tv) :
    ∃ j, j < W ∧ t = pos j := by
  simp only [FormalRV.Shor.WindowedCircuit.wordCnotsAt, List.mem_filterMap,
    List.mem_range] at h
  obtain ⟨j, hj, hval⟩ := h
  refine ⟨j, hj, ?_⟩
  by_cases hb : Tv.testBit j
  · rw [if_pos hb] at hval; exact (Option.some_inj.mp hval).symm
  · rw [if_neg hb] at hval; exact absurd hval (by simp)

/-- **★★★★ …HENCE THE WORD CASCADE IS WELL-TYPED FROM POSITION BOUNDS.** -/
theorem wordCascade_wellTyped (dim ctrl : Nat) (hd : 0 < dim) (hctrl : ctrl < dim)
    (pos : Nat → Nat) (W Tv : Nat)
    (hpos : ∀ j, j < W → pos j < dim) (hne : ∀ j, j < W → ctrl ≠ pos j) :
    Gate.WellTyped dim (FormalRV.BQAlgo.cx_gates_from_indices ctrl
      (FormalRV.Shor.WindowedCircuit.wordCnotsAt pos W Tv)) :=
  cx_gates_from_indices_wellTyped dim ctrl hd hctrl _ (fun t ht => by
    obtain ⟨j, hj, rfl⟩ := mem_wordCnotsAt pos W Tv t ht
    exact ⟨hpos j hj, hne j hj⟩)

/-! ## §4. ★★★★ `hwt` FROM WIRE BOUNDS — PER CONTROL

  ## ⚠★★★★★ A CORRECTION, recorded because the first version of this section was VACUOUS

An earlier `qromXCoh_channel_of_bounds` here took `hctrl : ∀ ctrl : Nat, ctrl < dim` and claimed to
have removed `CoherentReader`'s `hwt`.  **That hypothesis is unsatisfiable** — instantiate at
`ctrl := dim` — so the theorem was vacuous and proved nothing at all.  `#verify_clean` accepted it,
because axiom-checking cannot see vacuity.  §4b below now makes that failure impossible to reintroduce.

**Why the ∀-control form is not available, and never was.**  `CoherentReader.qromXCoh_toBaseCom_c_equiv`
(`:286`) recurses with `ih (ancBase + d) …` (`:307-308`), so its `hleaf` is genuinely needed for a
FAMILY of controls — the caller's `ctrl` together with `ancBase + j` for `j < d`.  Its `hleaf` is
stated `∀ ctrl base`, and for an out-of-range `ctrl` the leaf gate `CX ctrl _` is simply NOT
well-typed.  So no amount of layout information discharges the `∀`-form; the honest object is the
per-control discharge below, which a caller applies at each control the recursion actually reaches.

⇒ What §1–§3 genuinely buy is real and is stated in §4a: the two `Gate.WellTyped` FOLD obligations,
which a caller previously had to re-derive by induction, are now one lemma application each. -/

/-- **★★★★ BOTH CONJUNCTS OF `CoherentReader`'s `hwt`, AT ONE CONTROL, FROM WIRE BOUNDS.**

This is the honest form: for a control that is actually in range, and word positions that are in range
and distinct from it, both `Gate.WellTyped` obligations follow.  ⇒ A caller instantiates this at each
control the QROM recursion reaches — the given `ctrl`, and `ancBase + j` for `j < d` — instead of
redoing two inductions. -/
theorem hwt_of_bounds (dim : Nat) (hd : 0 < dim)
    (W posBase posStride segLen segStride tOff ctrl base : Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hctrl : ctrl < dim)
    (hposR : ∀ j, j < W → posSeg posBase segStride posStride segLen j < dim)
    (hneR : ∀ j, j < W → ctrl ≠ posSeg posBase segStride posStride segLen j)
    (hshift : ∀ k ∈ List.range W, W - 1 - (0 + k) < W) :
    Gate.WellTyped dim ((List.range W).foldl
        (fun a k => Gate.seq a
          (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
        Gate.I)
    ∧ Gate.WellTyped dim (FormalRV.BQAlgo.cx_gates_from_indices ctrl
        (FormalRV.Shor.WindowedCircuit.wordCnotsAt
          (posSeg posBase segStride posStride segLen) W
          ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv))) :=
  ⟨leafFold_wellTyped dim hd W posBase posStride segLen segStride tOff ctrl base env aenv
      hctrl (fun k hk => hposR _ (hshift k hk)) (fun k hk => hneR _ (hshift k hk)),
   wordCascade_wellTyped dim ctrl hd hctrl _ W _ hposR hneR⟩

/-- ⚠★★★★★ **THE TRIPWIRE — `∀ ctrl : Nat, ctrl < dim` IS FALSE, ALWAYS.**

Stated as a theorem so that reintroducing the vacuous hypothesis is a contradiction sitting in the
same file, not a subtlety a reader has to notice.  ⇒ Any future "I removed the last hypothesis"
claim about the QROM capstone must exhibit a control FAMILY, not a universal bound. -/
theorem no_universal_control_bound (dim : Nat) : ¬ (∀ ctrl : Nat, ctrl < dim) := by
  intro h
  exact absurd (h dim) (Nat.lt_irrefl dim)

/-- ⚠★★ **…and the per-control hypothesis IS satisfiable**, so §4a is not vacuous in turn:
at `dim = 8`, `ctrl = 0`, positions `posSeg 2 9 2 3 j ∈ {2,4,6}` for `j < 3`, every bound holds. -/
theorem hwt_of_bounds_is_inhabited :
    (0 : Nat) < 8 ∧ (∀ j, j < 3 → posSeg 2 9 2 3 j < 8)
      ∧ (∀ j, j < 3 → (0 : Nat) ≠ posSeg 2 9 2 3 j) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j hj; interval_cases j <;> decide
  · intro j hj; interval_cases j <;> decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.wellTyped_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.leafCell_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.leafFold_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.cx_gates_from_indices_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.mem_wordCnotsAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.wordCascade_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.hwt_of_bounds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.no_universal_control_bound
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped.hwt_of_bounds_is_inhabited

end FormalRV.Shor.ProgramAdapters.GE2021QROMWellTyped
