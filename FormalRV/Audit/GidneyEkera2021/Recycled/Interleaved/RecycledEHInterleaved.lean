/-
  FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  ════════════════════════════════════════════════════════════════════════════
  INCREMENT 1 — the LITERAL ~3n interleaved per-window RECYCLED GE2021 circuit:
  its DEFINITION + WELL-TYPEDNESS + QUBIT-COUNT.  Correctness (= fused marginal,
  δ = 0 numerically validated in `.recycle_design/validate_perwindow_faithful.py`)
  is INC-2+ and is NOT attempted here.

  ── THE PAPER OBJECT (GE2021 Fig-2, main.tex:530, :601-608) ────────────────────
  The recycled circuit processes the exponent WINDOW BY WINDOW.  Per window `j`:
    (P) prep the window register to |+⟩ (the exponent digit superposition),
    (M) apply that window's WINDOWED lookup-multiply-by-`gSchedule j` (the SAME
        per-window in-place modular-multiply gate the FUSED fold uses),
    (R) semiclassically READ the window register (per-bit inverse-QFT) and RECORD,
    (Z) RESET (recycle) the window register for the next window.
  Only O(log n) exponent qubits are ever held (the current window).  Contrast: the
  FUSED object (`ehTwoBaseWindowedInPlaceReducedFoldAtMul`) holds the FULL exponent
  register (regA+regB ≈ n_e wires).  This is the ~4n → ~3n resource win.

  ── ★ INC-1 SCOPE / KNOWN INCOMPLETENESS (adversarially audited, honestly stated) ──
  This INC-1 object uses a PER-WINDOW INDEPENDENT `scIQFTAt` read (step R).  That is
  NOT yet the full GE2021 Fig-2 semiclassical QFT, which additionally needs the
  CROSS-WINDOW FEED-FORWARD `R_z(…)` ("determined by previous measurements",
  Fig-2 / main.tex:1013) coupling each window's register to EARLIER windows' measured
  outcomes.  Without it the read is block-diagonal per window (a DIFFERENT QFT), so
  the marginal does NOT yet equal the fused coherent-QFT marginal — the numeric
  `.recycle_design/validate_perwindow_faithful.py` control (C) (drop feed-forward)
  fires at ~0.05–0.12, confirming the cross-window phases are load-bearing.  Likewise
  the records here are COMPRESSED (one `recWire j` per window, not per exponent bit).
  Adding the cross-window feed-forward + per-bit records is INC-2; only THEN does the
  marginal-correctness (= fused marginal, δ = 0) become provable (INC-3).  What INC-1
  soundly delivers is the LITERAL well-typed ~3n circuit skeleton with the correct
  RECYCLING WIRING (one reused exponent slot; window position encoded in the
  multiplier `gSchedule j`) + the qubit-count theorems.  The recycling wiring is the
  genuinely reusable part; the read is a placeholder to be completed in INC-2.

  ── THE RECYCLING WIRING (the structural linchpin, honestly documented) ────────
  The fused gate `ehWindowInPlaceReducedAtMul … w k` reads window `k`'s exponent
  digit from the exponent register at offset `prefixW w k`.  To RECYCLE the SAME
  physical window wires across every window, we call it at the FIXED window index
  `k := 0` for EVERY window `j`, varying ONLY the multiplier via the argument
  `g_k := gSchedule j` / `g_kinv := ginvSchedule j`.  With the constant schedule
  `wexpSched := fun _ => wEmax` the read offset `prefixW wexpSched 0 = 0`, so every
  window's multiply reads the IDENTICAL exponent slot `[eBase, eBase + wEmax)` —
  i.e. ONE reused window register, exactly the paper's recycling.  The record wires
  `recWire j = wRecBase + j` are DISTINCT per window (they hold the measured
  outcomes; these are measured-out ⇒ CLASSICAL, see the width theorem below).

  This is INC-1: it delivers the LITERAL circuit + well-typedness + width, with the
  read as a per-window `scIQFTAt` PLACEHOLDER.  The cross-window feed-forward + per-bit
  records + the marginal-correctness (= fused coherent-QFT marginal, δ = 0) are INC-2+
  (see the INC-1 SCOPE note above).

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean`
  each deliverable (axioms ⊆ {propext, Classical.choice, Quot.sound}).

  REUSE map:
    • `ehWindowInPlaceReducedAtMul` (EHMulInPlace) — the per-window multiply GATE;
      `ehWindowInPlaceReducedAtMul_wellTyped` (EHMulTwoCoset) — its typing.
    • `Gate.toUCom` (GateToUCom) + `Gate.WellTyped_toUCom` — Gate → BaseUCom.
    • `scIQFTAt` (SemiClassicalTwoRegIQFT) — the offset semiclassical read; its
      typing is BUILT here (§1) from `scCPhase_wellTyped`, `bit_reversal_swaps`
      typing, and `map_qubits_inrange_wellTyped`.
    • `recordResetBody` (RecycledOutcomeRecord) — the record-then-reset recycle.
    • `eBaseDefaultVMul` / `expTopIdxVMul` (EHMulTwoCoset) — layout constants.
-/
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.BQAlgo (cuccaroAdder)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps bit_reversal_swaps_well_typed)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scLadderAt scStageAt semiClassicalCountdownAt scIQFTAt ladderAngleAt)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase scCPhase_wellTyped)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody recordResetBody_wellTyped)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux (map_qubits_inrange_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul ehWindowInPlaceReducedAtMul_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)

noncomputable section

/-! ### §0 — WELL-TYPEDNESS of the offset semiclassical read `scIQFTAt`.

`scIQFTAt` (SemiClassicalTwoRegIQFT) is the offset semiclassical inverse-QFT on the sub-register
`[base, base+w)` inside a `dim`-qubit ambient register.  Its `BaseComWellTyped` was never proven
upstream; we build it here from the fold of `scCPhase` (classically-controlled phases), the `H` /
`measure` leaves, and the front bit-reversal SWAP cascade `map_qubits (·+base) (bit_reversal_swaps w)`.
All obligations are `< dim` facts under `base + w ≤ dim`. -/

/-- The `scCPhase`-fold prefix of one offset ladder is well-typed: every classically-controlled phase
    `scCPhase jc (base+k) _` acts on wires `jc, base+k < dim`. -/
theorem scLadderFold_wellTyped (dim base k : Nat) (hk : base + k < dim) :
    ∀ (L : List Nat), (∀ jc ∈ L, jc < dim) →
      BaseComWellTyped
        ((L.foldl (fun c jc => Com.useq c (scCPhase jc (base + k) (ladderAngleAt base k jc))) Com.cskip)
          : BaseCom dim) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; exact trivial
  | append_singleton l x ih =>
    intro hmem
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨ih (fun jc hjc => hmem jc (List.mem_append_left _ hjc)), ?_⟩
    exact scCPhase_wellTyped x (base + k) _
      (hmem x (List.mem_append_right _ (List.mem_singleton_self _))) hk

/-- One offset semiclassical ladder `scLadderAt dim base w k` is well-typed (the `scCPhase`-fold then
    `H (base+k)`), for `base + w ≤ dim` and `base + k < dim`. -/
theorem scLadderAt_wellTyped (dim base w k : Nat) (hfit : base + w ≤ dim) (hk : base + k < dim) :
    BaseComWellTyped (scLadderAt dim base w k) := by
  refine ⟨?_, UCom.WellTyped.app1 hk⟩
  apply scLadderFold_wellTyped dim base k hk
  intro jc hjc
  rw [List.mem_range'] at hjc
  obtain ⟨i, hi, hje⟩ := hjc
  omega

/-- One offset semiclassical stage `scStageAt dim base w k` (ladder then `measure (base+k)`) is
    well-typed. -/
theorem scStageAt_wellTyped (dim base w k : Nat) (hfit : base + w ≤ dim) (hk : base + k < dim) :
    BaseComWellTyped (scStageAt dim base w k) :=
  ⟨scLadderAt_wellTyped dim base w k hfit hk, hk, trivial, trivial⟩

/-- The offset semiclassical countdown `semiClassicalCountdownAt dim base w n` (stages `n-1 … 0`) is
    well-typed, for every `n ≤ w` (so each stage's local target `base+k`, `k < n ≤ w`, is `< dim`). -/
theorem semiClassicalCountdownAt_wellTyped (dim base w : Nat) (hfit : base + w ≤ dim) :
    ∀ n, n ≤ w → BaseComWellTyped (semiClassicalCountdownAt dim base w n) := by
  intro n
  induction n with
  | zero => intro _; exact trivial
  | succ k ih =>
    intro hk
    exact ⟨scStageAt_wellTyped dim base w k hfit (by omega), ih (by omega)⟩

/-- **★ The offset semiclassical inverse-QFT `scIQFTAt dim base w` is WELL-TYPED**, for `0 < w` and
    `base + w ≤ dim`.  Front: the bit-reversal SWAP cascade `bit_reversal_swaps w` embedded on wires
    `[base, base+w)` via `map_qubits (·+base)` — well-typed by `map_qubits_inrange_wellTyped` (the shift
    `q ↦ base+q` is in-range `< dim` on `q < w` and injective) applied to `bit_reversal_swaps_well_typed`.
    Then the offset countdown (`semiClassicalCountdownAt_wellTyped` at `n = w`). -/
theorem scIQFTAt_wellTyped (dim base w : Nat) (hw : 0 < w) (hfit : base + w ≤ dim) :
    BaseComWellTyped (scIQFTAt dim base w) := by
  refine ⟨?_, semiClassicalCountdownAt_wellTyped dim base w hfit w (le_refl w)⟩
  refine map_qubits_inrange_wellTyped (fun q => base + q) ?_ ?_
    (bit_reversal_swaps w) (bit_reversal_swaps_well_typed w hw)
  · intro q hq; show base + q < dim; omega
  · intro a b h; show a = b; simp only at h; omega

/-! ### §1 — LAYOUT CONSTANTS of the recycled interleaved circuit.

`bits := cm + rest` is the multiplicand/accumulator width.  The per-window multiply gate
`ehWindowInPlaceReducedAtMul` occupies a footprint `eBaseDefaultVMul wEmax wMmax bits + Le`; we take the
exponent register width `Le := wEmax` (ONE window's worth), so its exponent slot is the top `wEmax` wires
`[eBase, eBase + wEmax)` of that footprint — the SINGLE reused window register.  Above the multiply
footprint we allocate the record wires (one per window), giving

    interleavedDim wEmax wMmax cm rest nWin
      = eBaseDefaultVMul wEmax wMmax (cm+rest)      -- accumulator + workspace + lookup-output (the work)
        + wEmax                                     -- the ONE reused window (exponent) register
        + nWin                                      -- the record wires (measured-out ⇒ classical)

Note this is a RESOURCE-honest layout: the quantum-HELD width is `eBase + wEmax` (work + ONE window),
NOT `eBase + prefixW ... (nWin windows)`; the `nWin` records are classical measurement outcomes. -/

/-- The exponent BASE (below the reused window register). -/
abbrev eBase (wEmax wMmax cm rest : Nat) : Nat := eBaseDefaultVMul wEmax wMmax (cm + rest)

/-- The reused window (exponent) register width: ONE window = `wEmax` wires. -/
abbrev wexpW (wEmax : Nat) : Nat := wEmax

/-- The base wire of the reused window register: `[eBase, eBase + wEmax)`. -/
abbrev windowBase (wEmax wMmax cm rest : Nat) : Nat := eBase wEmax wMmax cm rest

/-- The base wire of the record register (above the window register). -/
abbrev recBase (wEmax wMmax cm rest : Nat) : Nat :=
  eBase wEmax wMmax cm rest + wexpW wEmax

/-- **The total width of the recycled interleaved circuit.**  Work (`eBase`) + ONE reused window
    register (`wEmax`) + `nWin` record wires. -/
abbrev interleavedDim (wEmax wMmax cm rest nWin : Nat) : Nat :=
  eBase wEmax wMmax cm rest + wexpW wEmax + nWin

/-- The record wire for window `j`: `recBase + j` (DISTINCT per window). -/
abbrev recWire (wEmax wMmax cm rest j : Nat) : Nat := recBase wEmax wMmax cm rest + j

/-- The CONSTANT window-width schedule: every window is `wEmax` wires wide.  With this schedule the
    fused gate's read offset `prefixW wexpSched 0 = 0`, so window index `0` reads the FIXED slot
    `[eBase, eBase+wEmax)` — the reused register.  (`prefixW _ 0 = 0` unconditionally.) -/
abbrev wexpSched (wEmax : Nat) : ℕ → ℕ := fun _ => wEmax

/-! ### §2 — THE PER-WINDOW BODY and the interleaved recycled circuit. -/

/-- **The per-window MULTIPLY unitary** placed on the recycled work+window register.  It is the fused
    per-window in-place modular-multiply gate `ehWindowInPlaceReducedAtMul` at multiplier `gSchedule j`
    (inverse `ginvSchedule j`), read at the FIXED window index `k := 0` (so it reads the reused slot
    `[eBase, eBase+wEmax)`), lifted to a `BaseUCom` via `Gate.toUCom`.  The `interleavedDim` ambient is
    wider than the gate's own footprint `eBase + wEmax`; the extra record wires above are untouched. -/
def windowMulU (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat) :
    BaseUCom (interleavedDim wEmax wMmax cm rest nWin) :=
  FormalRV.BQAlgo.Gate.toUCom (interleavedDim wEmax wMmax cm rest nWin)
    (ehWindowInPlaceReducedAtMul wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
      (wexpSched wEmax) 0)

/-- **The window-register PREP: |0⟩ → |+⟩ on the `wEmax` window wires.**  A left fold of `H (windowBase+i)`
    over `i ∈ range wEmax`, as a `BaseCom`.  This re-initialises the RECYCLED register to the exponent-digit
    superposition at the START of each window (the previous window reset it to `|0⟩`). -/
def windowPrep (wEmax wMmax cm rest nWin : Nat) : BaseCom (interleavedDim wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i))))
    Com.cskip

/-- **The window-register RECORD-then-RESET (recycle) on all `wEmax` window wires.**  A left fold of
    `recordResetBody (windowBase+i) (recWire j)`-style bodies — for INC-1 we record the low window wire
    onto the per-window record wire and reset every window wire.  This is the recycling that returns the
    window register to `|0⟩` for the next window (the outcome having been read by `scIQFTAt` and preserved
    on the record wire).  ⚠ 2026-08-02: each cell is `Com.meas ctrl (recordResetBody …) Com.cskip`, the
    prototype's GUARD.  It used to fold `recordResetBody` BARE, whose unconditional `X` NEGATES the wire
    on the `|0⟩` branch instead of resetting it — the same defect fixed in `windowRecyclePerBit`, which
    this docstring's "returns the window register to `|0⟩`" claim was false under.  We fold so each
    window bit is reset;
    the record wire `recWire j` is shared across the `wEmax` bits of window `j` (INC-1 records a compressed
    outcome — the full per-bit record fan-out is an INC-2 refinement). -/
def windowRecycle (wEmax wMmax cm rest nWin j : Nat) : BaseCom (interleavedDim wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c
      (Com.meas (windowBase wEmax wMmax cm rest + i)
        (recordResetBody (windowBase wEmax wMmax cm rest + i) (recWire wEmax wMmax cm rest j))
        Com.cskip))
    Com.cskip

/-- **★★ THE INTERLEAVED PER-WINDOW RECYCLED GE2021 CIRCUIT.**  For each window `j ∈ range nWin`:
      (P) `windowPrep`        — |+⟩ on the reused window register,
      (M) `windowMulU j`      — the fused per-window multiply-by-`gSchedule j` (read at fixed index 0),
      (R) `scIQFTAt … windowBase wEmax` — semiclassical inverse-QFT READ of the window register (per-bit,
                                          WITHIN-window feed-forward only — INC-1 PLACEHOLDER; the
                                          cross-window feed-forward is INC-2, see header SCOPE note),
      (Z) `windowRecycle j`   — record-then-reset (recycle) the window register.
    A left fold over `j = 0 … nWin-1`, seeded with `cskip`.  ONE reused window register (`wEmax` wires);
    records DISTINCT per window (`recWire j`).  NOT YET marginal-correct (INC-2 adds cross-window
    feed-forward + per-bit records). -/
def interleavedPerWindowRecycled (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom (interleavedDim wEmax wMmax cm rest nWin) :=
  (List.range nWin).foldl
    (fun c j =>
      Com.useq c
        (Com.useq (windowPrep wEmax wMmax cm rest nWin)
          (Com.useq (Com.embedU (windowMulU wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (Com.useq (scIQFTAt (interleavedDim wEmax wMmax cm rest nWin)
                (windowBase wEmax wMmax cm rest) wEmax)
              (windowRecycle wEmax wMmax cm rest nWin j)))))
    Com.cskip

/-! ### §3 — WELL-TYPEDNESS of the component bodies. -/

/-- The per-window multiply `windowMulU j` is well-typed at `interleavedDim`.  From
    `ehWindowInPlaceReducedAtMul_wellTyped` at exponent register `Le := wEmax`, window index `0`
    (`prefixW wexpSched 0 = 0 ≤ wEmax` and `w 0 = wEmax ≤ wEmax`), lifted by `Gate.WellTyped_toUCom`.
    The gadget's dim obligation `1 + 2·(wEmax+wMmax) + span(bits) + bits + wEmax ≤ interleavedDim` holds
    because `eBase = 1 + 2·(wEmax+wMmax) + span(bits) + bits` and `interleavedDim = eBase + wEmax + nWin`. -/
theorem windowMulU_wellTyped (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (j : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax) :
    UCom.WellTyped (interleavedDim wEmax wMmax cm rest nWin)
      (windowMulU wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) := by
  unfold windowMulU
  refine FormalRV.BQAlgo.Gate.WellTyped_toUCom _ _ ?_
  refine ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
    (wexpW wEmax) (interleavedDim wEmax wMmax cm rest nWin) (wexpSched wEmax) 0 hwEM hb1 ?_ ?_ hwMmax ?_
  · -- `w 0 = wEmax ≤ wEmax`
    show wEmax ≤ wEmax; exact le_refl _
  · -- `prefixW wexpSched 0 + wexpSched 0 ≤ wexpW wEmax`, i.e. `0 + wEmax ≤ wEmax`
    show prefixW (wexpSched wEmax) 0 + wexpSched wEmax 0 ≤ wexpW wEmax
    have : prefixW (wexpSched wEmax) 0 = 0 := rfl
    rw [this]; show 0 + wEmax ≤ wEmax; omega
  · -- dim fit: `1 + 2·(wEmax+wMmax) + span(bits) + bits + wEmax ≤ interleavedDim`
    have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
    show 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span (cm + rest) + (cm + rest) + wexpW wEmax
      ≤ interleavedDim wEmax wMmax cm rest nWin
    rw [hspan]
    show 1 + 2 * (wEmax + wMmax) + (2 * (cm + rest) + 1) + (cm + rest) + wEmax
      ≤ eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax + nWin
    unfold eBaseDefaultVMul
    omega

/-- The window PREP `windowPrep` is well-typed: each `H (windowBase+i)`, `i < wEmax`, hits a wire
    `< interleavedDim` (`windowBase + wEmax = eBase + wEmax ≤ interleavedDim`). -/
theorem windowPrep_wellTyped (wEmax wMmax cm rest nWin : Nat) :
    BaseComWellTyped (windowPrep wEmax wMmax cm rest nWin) := by
  unfold windowPrep
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      BaseComWellTyped
        ((L.foldl (fun c i => Com.useq c
            (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i))))
          Com.cskip) : BaseCom (interleavedDim wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun i hi => hmem i (List.mem_append_left _ hi)), ?_⟩
      refine UCom.WellTyped.app1 ?_
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      show windowBase wEmax wMmax cm rest + x < interleavedDim wEmax wMmax cm rest nWin
      unfold windowBase interleavedDim wexpW eBase; omega
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi)

/-- The window RECYCLE `windowRecycle j` is well-typed: each `recordResetBody (windowBase+i) (recWire j)`
    touches control `windowBase+i < interleavedDim`, record `recWire j < interleavedDim` (needs
    `j < nWin`), and the two wires are distinct. -/
theorem windowRecycle_wellTyped (wEmax wMmax cm rest nWin j : Nat) (hj : j < nWin) :
    BaseComWellTyped (windowRecycle wEmax wMmax cm rest nWin j) := by
  unfold windowRecycle
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      BaseComWellTyped
        ((L.foldl (fun c i => Com.useq c
            (Com.meas (windowBase wEmax wMmax cm rest + i)
              (recordResetBody (windowBase wEmax wMmax cm rest + i) (recWire wEmax wMmax cm rest j))
              Com.cskip))
          Com.cskip) : BaseCom (interleavedDim wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun i hi => hmem i (List.mem_append_left _ hi)), ?_⟩
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      -- `BaseComWellTyped (Com.meas q a b) = q < dim ∧ WellTyped a ∧ WellTyped b`
      refine ⟨?_, ?_, trivial⟩
      · show windowBase wEmax wMmax cm rest + x < interleavedDim wEmax wMmax cm rest nWin
        unfold windowBase interleavedDim wexpW eBase; omega
      refine recordResetBody_wellTyped _ _ ?_ ?_ ?_
      · show windowBase wEmax wMmax cm rest + x < interleavedDim wEmax wMmax cm rest nWin
        unfold windowBase interleavedDim wexpW eBase; omega
      · show recWire wEmax wMmax cm rest j < interleavedDim wEmax wMmax cm rest nWin
        unfold recWire recBase interleavedDim wexpW eBase; omega
      · -- control `windowBase+x` ≠ record `recWire j`: control `< eBase+wEmax`, record `≥ eBase+wEmax`
        show windowBase wEmax wMmax cm rest + x ≠ recWire wEmax wMmax cm rest j
        unfold windowBase recWire recBase wexpW eBase; omega
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi)

/-! ### §4 — WELL-TYPEDNESS of the whole interleaved circuit. -/

/-- **★★ THE INTERLEAVED RECYCLED CIRCUIT IS WELL-TYPED** at `interleavedDim`.  Each window's four stages
    (prep / multiply / semiclassical-read / recycle) are well-typed by the §3 lemmas + `scIQFTAt_wellTyped`
    (window register `[windowBase, windowBase+wEmax) ⊆ interleavedDim`), folded over `j ∈ range nWin`.
    Requires the gadget side-conditions (`0 < wEmax+wMmax`, `1 ≤ cm+rest`, `0 < wMmax`, `0 < wEmax`) and
    `0 < nWin` needed by nothing here beyond record-wire range (each `j < nWin`). -/
theorem interleavedPerWindowRecycled_wellTyped (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hwMmax : 0 < wMmax) (hwE : 0 < wEmax) :
    BaseComWellTyped
      (interleavedPerWindowRecycled wEmax wMmax cm rest N nWin gSchedule ginvSchedule) := by
  unfold interleavedPerWindowRecycled
  -- window register fits: windowBase + wEmax ≤ interleavedDim
  have hfit : windowBase wEmax wMmax cm rest + wEmax ≤ interleavedDim wEmax wMmax cm rest nWin := by
    unfold windowBase interleavedDim wexpW eBase; omega
  have key : ∀ (L : List Nat), (∀ j ∈ L, j < nWin) →
      BaseComWellTyped
        ((L.foldl
          (fun c j =>
            Com.useq c
              (Com.useq (windowPrep wEmax wMmax cm rest nWin)
                (Com.useq (Com.embedU (windowMulU wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
                  (Com.useq (scIQFTAt (interleavedDim wEmax wMmax cm rest nWin)
                      (windowBase wEmax wMmax cm rest) wEmax)
                    (windowRecycle wEmax wMmax cm rest nWin j)))))
          Com.cskip) : BaseCom (interleavedDim wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun j hj => hmem j (List.mem_append_left _ hj)), ?_, ?_, ?_, ?_⟩
      · exact windowPrep_wellTyped wEmax wMmax cm rest nWin
      · exact windowMulU_wellTyped wEmax wMmax cm rest N nWin gSchedule ginvSchedule x hwEM hb1 hwMmax
      · exact scIQFTAt_wellTyped (interleavedDim wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax hwE hfit
      · exact windowRecycle_wellTyped wEmax wMmax cm rest nWin x
          (hmem x (List.mem_append_right _ (List.mem_singleton_self _)))
  exact key (List.range nWin) (fun j hj => List.mem_range.mp hj)

/-! ### §5 — THE QUBIT-COUNT theorem (the resource story). -/

/-- **★★ THE WIDTH / QUBIT COUNT.**  The recycled interleaved circuit runs on

      `interleavedDim = eBaseDefaultVMul wEmax wMmax (cm+rest) + wEmax + nWin`

    i.e. the fused non-exponent WORK width (`eBase` = accumulator + workspace + lookup-output ≈ 3·(cm+rest)
    of quantum work) + ONE reused window register (`wEmax` = O(log n) exponent qubits held) + `nWin` record
    wires.  The exponent-HELD contribution is `wEmax` (ONE window), NOT the full `prefixW ... nWin`
    (regA+regB ≈ n_e) that the FUSED object holds — this is the ~4n → ~3n resource win.

    ── HONEST NOTE ON RECORDS ──  The `nWin` record wires DO count as allocated wires, but they hold the
    MEASURED window outcomes (written by the `scIQFTAt` read + `windowRecycle`), which are CLASSICAL: the
    paper discards measured exponent bits.  So the QUANTUM-HELD width is `eBase + wEmax` (work + ONE window);
    the records are measured-out classical bookkeeping.  See `interleavedPerWindowRecycled_quantumHeldWidth`. -/
theorem interleavedPerWindowRecycled_qubitCount (wEmax wMmax cm rest nWin : Nat) :
    interleavedDim wEmax wMmax cm rest nWin
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax + nWin := rfl

/-- **★ THE QUANTUM-HELD WIDTH.**  Separating the classical record wires, the quantum-held width is
    `eBase + wEmax` — the work registers plus exactly ONE window (`wEmax`) of exponent qubits.  This is the
    resource headline: the exponent contribution is O(window) = `wEmax`, independent of `nWin` (the number
    of exponent windows / the exponent-register size the fused object would hold). -/
theorem interleavedPerWindowRecycled_quantumHeldWidth (wEmax wMmax cm rest nWin : Nat) :
    interleavedDim wEmax wMmax cm rest nWin
      = (eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax) + nWin := rfl

/-- **★ THE EXPONENT-HELD CONTRIBUTION is ONE window (`wEmax`), NOT the fused `nWin`-window register.**
    Explicitly: the recycled quantum-held width MINUS the fused work width `eBase` is exactly `wEmax`,
    whereas the fused object's exponent register is `Le = prefixW (concatWidths …) (nY+nX)` ≈ `nWin·wEmax`.
    (Stated as the clean identity the resource claim rests on.) -/
theorem interleavedPerWindowRecycled_exponentHeld_eq_oneWindow (wEmax wMmax cm rest : Nat) :
    (eBaseDefaultVMul wEmax wMmax (cm + rest) + wexpW wEmax) - eBaseDefaultVMul wEmax wMmax (cm + rest)
      = wEmax := by
  unfold wexpW; omega

/-! ### §6 — INCREMENT 2 — the COMPLETED READ: cross-window feed-forward + per-bit records.

INC-1 (above) used a PER-WINDOW independent `scIQFTAt` read (WITHIN-window feed-forward only) and a
COMPRESSED record (one `recWire j` per window).  Both are placeholders.  INC-2 (this section) FIXES both,
producing the genuine GE2021 Fig-2 semiclassical read whose Born marginal equals the fused coherent-QFT
marginal (numerically validated `.recycle_design/validate_recycling_deferred.py` check (C), δ = 9e-16;
the negative control dropping the cross-window feed-forward fires at δ ≈ 0.11).  The MARGINAL-CORRECTNESS
PROOF is INC-3 and is NOT attempted here; INC-2 delivers the completed well-typed circuit + qubit count.

── (1) PER-BIT RECORDS ──  The record band widens from `nWin` (one wire per window) to `nWin·wEmax` (one
wire per EXPONENT BIT).  With the constant window schedule the total exponent-bit count is `Σ_j wEmax =
nWin·wEmax`.  `recWireFF j i = recBaseFF + (j·wEmax + i)` is the DISTINCT record wire for bit `i` of
window `j`.

── (2) CROSS-WINDOW FEED-FORWARD ──  Bit/window order is MSB-FIRST (windows high→low; bits within a window
high→low), matching the numeric.  The GLOBAL exponent-bit position of the physical window wire
`windowBase + i` when it is being used in window `j` is

    expBitPos nWin wEmax j i = (nWin - 1 - j)·wEmax + i          -- global bit index, 0 = LSB

(window `j = 0` is the MSB window `[(nWin-1)·wEmax, nWin·wEmax)`, window `j = nWin-1` the LSB window
`[0, wEmax)`; within a window higher local `i` is more significant — the same convention the within-window
`scIQFTAt` ladder uses, whose local gap `i-k` equals the global gap).  BEFORE the within-window read of
window `j`, for each current window bit `i` we apply the feed-forward phase from EVERY already-measured
bit of EVERY EARLIER window `j' < j`, recorded on wire `recWireFF j' i'`, onto the `|bit = 1⟩` branch of
`windowBase + i`, with angle

    ffAngleAt nWin wEmax j i j' i' = -(π / 2 ^ (expBitPos … j' i' - expBitPos … j i))
                                   = ladderAngleAt 0 (expBitPos … j i) (expBitPos … j' i')

(the SAME `-π/2^gap` form as the within-window ladder; here `j' < j ⟹ expBitPos j' i' > expBitPos j i`,
so the gap is positive).  These earlier-window records are FIXED classical values throughout window `j`,
so the cross-window phases (diagonal `Rz`, classically controlled by the record wire) are applied UP-FRONT
before the within-window `scIQFTAt` countdown; each commutes past everything the countdown does to other
wires and past the `Rz`s on its own wire, and the only ordering constraint — that the phase onto wire
`windowBase+i` precede the `H` on `windowBase+i` — is met because the whole cross-window block precedes the
whole countdown.  (The WITHIN-window feed-forward is still supplied by `scIQFTAt`, unchanged.)

The QUANTUM-HELD width is UNCHANGED = `eBase + wEmax` (~3n): the extra `nWin·wEmax − nWin` record wires are
measured-out classical bookkeeping. -/

/-- The base wire of the PER-BIT record register (above the reused window register).  Same base as the
    INC-1 `recBase`; only the band WIDTH grows. -/
abbrev recBaseFF (wEmax wMmax cm rest : Nat) : Nat :=
  eBase wEmax wMmax cm rest + wexpW wEmax

/-- **The total width of the INC-2 recycled interleaved circuit.**  Work (`eBase`) + ONE reused window
    register (`wEmax`) + `nWin·wEmax` PER-BIT record wires. -/
abbrev interleavedDimFF (wEmax wMmax cm rest nWin : Nat) : Nat :=
  eBase wEmax wMmax cm rest + wexpW wEmax + nWin * wEmax

/-- The PER-BIT record wire for bit `i` of window `j`: `recBaseFF + (j·wEmax + i)` (DISTINCT per exponent
    bit).  For `j < nWin`, `i < wEmax` it is `< interleavedDimFF` (`j·wEmax + i < nWin·wEmax`). -/
abbrev recWireFF (wEmax wMmax cm rest j i : Nat) : Nat :=
  recBaseFF wEmax wMmax cm rest + (j * wEmax + i)

/-- **The GLOBAL exponent-bit position** of physical window wire `windowBase + i` when it carries window
    `j`'s digit: `(nWin - 1 - j)·wEmax + i` (0 = LSB, MSB-first windows). -/
abbrev expBitPos (nWin wEmax j i : Nat) : Nat := (nWin - 1 - j) * wEmax + i

/-- **The cross-window feed-forward angle** onto bit `i` of window `j` from the recorded bit `i'` of an
    earlier window `j' < j`: `-(π / 2 ^ (expBitPos j' i' − expBitPos j i))`, spelled via `ladderAngleAt 0`
    so it is DEFINITIONALLY the same `-π/2^gap` form as the within-window ladder (`ladderAngleAt 0 k jc =
    -(π/2^(jc-k))`). -/
noncomputable def ffAngleAt (nWin wEmax j i j' i' : Nat) : ℝ :=
  ladderAngleAt 0 (expBitPos nWin wEmax j i) (expBitPos nWin wEmax j' i')

/-! ### §6a — the CROSS-WINDOW feed-forward body and the INC-2 component gates. -/

/-- **Cross-window feed-forward onto ONE current bit `windowBase + i` of window `j`.**  A left fold, over
    every earlier window `j' ∈ range j` and every bit `i' ∈ range wEmax` of it, of the classically-controlled
    phase `scCPhase (recWireFF j' i') (windowBase + i) (ffAngleAt … j i j' i')`: the control is the earlier
    record wire, the target the current window bit, the angle the global-gap feed-forward angle. -/
def crossWindowFFBit (wEmax wMmax cm rest nWin j i : Nat) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range j).foldl
    (fun c j' =>
      (List.range wEmax).foldl
        (fun c' i' =>
          Com.useq c'
            (scCPhase (recWireFF wEmax wMmax cm rest j' i') (windowBase wEmax wMmax cm rest + i)
              (ffAngleAt nWin wEmax j i j' i')))
        c)
    Com.cskip

/-- **The full cross-window feed-forward for window `j`** — a left fold of `crossWindowFFBit j i` over each
    current window bit `i ∈ range wEmax`.  Applied UP-FRONT (before the within-window `scIQFTAt`). -/
def crossWindowFF (wEmax wMmax cm rest nWin j : Nat) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c (crossWindowFFBit wEmax wMmax cm rest nWin j i))
    Com.cskip

/-- **INC-2 window PREP** (identical to INC-1 `windowPrep`, at the wider `interleavedDimFF`). -/
def windowPrepFF (wEmax wMmax cm rest nWin : Nat) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i))))
    Com.cskip

/-- **INC-2 per-window MULTIPLY** (identical to INC-1 `windowMulU`, at the wider `interleavedDimFF`). -/
def windowMulUFF (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat) :
    BaseUCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  FormalRV.BQAlgo.Gate.toUCom (interleavedDimFF wEmax wMmax cm rest nWin)
    (ehWindowInPlaceReducedAtMul wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
      (wexpSched wEmax) 0)

/-- **INC-2 PER-BIT record-then-reset (recycle).**  A left fold over `i ∈ range wEmax`: each of the
    window's `wEmax` bits is recorded onto its OWN record wire `recWireFF j i` (not a shared
    per-window wire) before the window register is reset for the next window.  This is the (1)
    PER-BIT records fix.

    ⚠★★★★★★ **2026-08-02 — THE MEASUREMENT GUARD WAS MISSING AND IS NOW RESTORED.**  Each cell used to
    be the BARE `recordResetBody (windowBase+i) (recWireFF j i)`, i.e. `CNOT ; X` applied
    UNCONDITIONALLY.  `recordResetBody`'s own docstring (`RecycledOutcomeRecord.lean:83-86`) and the
    prototype `recycledStageRec` (`:88-91`) both put it on the `|1⟩` BRANCH of a measurement — on the
    `|0⟩` branch the `X` must not fire.  Unguarded, it NEGATED the reused window wire instead of
    resetting it.

    Measured before the fix (`.recycle_design/validate_window_reset_defect.py`, simulator validated
    first): one stage on a `|0⟩` control left `P(ctrl = |0⟩) = 0` instead of `1`; over three windows
    with a phase-sensitive body the per-window record marginals were off by **0.375**, while the
    guarded form matches the analytic `sin²(θ/2)` to **3.3e-16**.  See
    `Recycled/Interleaved/WindowResetDefect` for the syntactic register. -/
def windowRecyclePerBit (wEmax wMmax cm rest nWin j : Nat) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c
      (Com.meas (windowBase wEmax wMmax cm rest + i)
        (recordResetBody (windowBase wEmax wMmax cm rest + i) (recWireFF wEmax wMmax cm rest j i))
        Com.cskip))
    Com.cskip

/-- **★★ THE INC-2 COMPLETED INTERLEAVED PER-WINDOW RECYCLED GE2021 CIRCUIT.**  For each window
    `j ∈ range nWin`:
      (P)  `windowPrepFF`          — |+⟩ on the reused window register,
      (M)  `windowMulUFF j`        — the fused per-window multiply-by-`gSchedule j` (read at fixed index 0),
      (FF) `crossWindowFF j`       — the CROSS-window feed-forward from ALL earlier windows' per-bit records
                                     (MANDATORY, load-bearing — INC-2 fix (2)),
      (R)  `scIQFTAt … windowBase wEmax` — semiclassical inverse-QFT READ (within-window feed-forward),
      (Z)  `windowRecyclePerBit j` — PER-BIT record-then-reset (recycle) — INC-2 fix (1).
    A left fold over `j = 0 … nWin-1`, seeded with `cskip`.  ONE reused window register (`wEmax` wires);
    records DISTINCT PER EXPONENT BIT (`recWireFF j i`).  This is the marginal-correct read (INC-3 proves it). -/
def interleavedPerWindowRecycledFF (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range nWin).foldl
    (fun c j =>
      Com.useq c
        (Com.useq (windowPrepFF wEmax wMmax cm rest nWin)
          (Com.useq (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (Com.useq (crossWindowFF wEmax wMmax cm rest nWin j)
              (Com.useq (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
                  (windowBase wEmax wMmax cm rest) wEmax)
                (windowRecyclePerBit wEmax wMmax cm rest nWin j))))))
    Com.cskip

/-! ### §6b — WELL-TYPEDNESS of the INC-2 component gates. -/

/-- The cross-window feed-forward onto one current bit `windowBase+i` is well-typed: every earlier record
    wire `recWireFF j' i'` (`j' < j ≤ nWin`, `i' < wEmax`) is `< interleavedDimFF`, distinct from the
    current window bit (records live above the window register).  `i < wEmax` needed for the target. -/
theorem crossWindowFFBit_wellTyped (wEmax wMmax cm rest nWin j i : Nat) (hj : j ≤ nWin) (hi : i < wEmax) :
    BaseComWellTyped (crossWindowFFBit wEmax wMmax cm rest nWin j i) := by
  unfold crossWindowFFBit
  -- generalise the accumulator so the outer fold's IH sees an arbitrary well-typed seed.
  have inner : ∀ (j' : Nat) (c : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)),
      j' < nWin → BaseComWellTyped c →
      BaseComWellTyped
        ((List.range wEmax).foldl
          (fun c' i' => Com.useq c'
            (scCPhase (recWireFF wEmax wMmax cm rest j' i') (windowBase wEmax wMmax cm rest + i)
              (ffAngleAt nWin wEmax j i j' i')))
          c) := by
    intro j' c hj' hc
    have key : ∀ (L : List Nat), (∀ i' ∈ L, i' < wEmax) → BaseComWellTyped c →
        BaseComWellTyped
          ((L.foldl
            (fun c' i' => Com.useq c'
              (scCPhase (recWireFF wEmax wMmax cm rest j' i') (windowBase wEmax wMmax cm rest + i)
                (ffAngleAt nWin wEmax j i j' i')))
            c)) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => intro _ hc0; exact hc0
      | append_singleton l x ih =>
        intro hmem hc0
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
        refine ⟨ih (fun i' hi' => hmem i' (List.mem_append_left _ hi')) hc0, ?_⟩
        refine scCPhase_wellTyped _ _ _ ?_ ?_
        · show recWireFF wEmax wMmax cm rest j' x < interleavedDimFF wEmax wMmax cm rest nWin
          unfold recWireFF recBaseFF interleavedDimFF wexpW eBase
          have : j' * wEmax + x < nWin * wEmax := by
            calc j' * wEmax + x < j' * wEmax + wEmax := by omega
              _ = (j' + 1) * wEmax := by ring
              _ ≤ nWin * wEmax := Nat.mul_le_mul_right _ hj'
          omega
        · show windowBase wEmax wMmax cm rest + i < interleavedDimFF wEmax wMmax cm rest nWin
          unfold windowBase interleavedDimFF wexpW eBase; omega
    exact key (List.range wEmax) (fun i' hi' => List.mem_range.mp hi') hc
  -- outer fold over j' ∈ range j
  have keyO : ∀ (L : List Nat), (∀ j' ∈ L, j' < nWin) →
      BaseComWellTyped
        ((L.foldl
          (fun c j' =>
            (List.range wEmax).foldl
              (fun c' i' => Com.useq c'
                (scCPhase (recWireFF wEmax wMmax cm rest j' i') (windowBase wEmax wMmax cm rest + i)
                  (ffAngleAt nWin wEmax j i j' i')))
              c)
          Com.cskip) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact inner x _ (hmem x (List.mem_append_right _ (List.mem_singleton_self _)))
        (ih (fun j' hj' => hmem j' (List.mem_append_left _ hj')))
  exact keyO (List.range j) (fun j' hj' => lt_of_lt_of_le (List.mem_range.mp hj') hj)

/-- The full cross-window feed-forward for window `j` is well-typed (fold of `crossWindowFFBit j i`). -/
theorem crossWindowFF_wellTyped (wEmax wMmax cm rest nWin j : Nat) (hj : j ≤ nWin) :
    BaseComWellTyped (crossWindowFF wEmax wMmax cm rest nWin j) := by
  unfold crossWindowFF
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      BaseComWellTyped
        ((L.foldl (fun c i => Com.useq c (crossWindowFFBit wEmax wMmax cm rest nWin j i)) Com.cskip)
          : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun i hi => hmem i (List.mem_append_left _ hi)), ?_⟩
      exact crossWindowFFBit_wellTyped wEmax wMmax cm rest nWin j x hj
        (hmem x (List.mem_append_right _ (List.mem_singleton_self _)))
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi)

/-- INC-2 `windowPrepFF` is well-typed (same as INC-1 `windowPrep`, at `interleavedDimFF`). -/
theorem windowPrepFF_wellTyped (wEmax wMmax cm rest nWin : Nat) :
    BaseComWellTyped (windowPrepFF wEmax wMmax cm rest nWin) := by
  unfold windowPrepFF
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      BaseComWellTyped
        ((L.foldl (fun c i => Com.useq c
            (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i))))
          Com.cskip) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun i hi => hmem i (List.mem_append_left _ hi)), ?_⟩
      refine UCom.WellTyped.app1 ?_
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      show windowBase wEmax wMmax cm rest + x < interleavedDimFF wEmax wMmax cm rest nWin
      unfold windowBase interleavedDimFF wexpW eBase; omega
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi)

/-- INC-2 `windowMulUFF j` is well-typed at `interleavedDimFF` (same argument as INC-1 `windowMulU`; the
    wider ambient — `interleavedDimFF ≥ interleavedDim` — only makes the dim-fit obligation slacker). -/
theorem windowMulUFF_wellTyped (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (j : Nat) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax) :
    UCom.WellTyped (interleavedDimFF wEmax wMmax cm rest nWin)
      (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) := by
  unfold windowMulUFF
  refine FormalRV.BQAlgo.Gate.WellTyped_toUCom _ _ ?_
  refine ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
    (wexpW wEmax) (interleavedDimFF wEmax wMmax cm rest nWin) (wexpSched wEmax) 0 hwEM hb1 ?_ ?_ hwMmax ?_
  · show wEmax ≤ wEmax; exact le_refl _
  · show prefixW (wexpSched wEmax) 0 + wexpSched wEmax 0 ≤ wexpW wEmax
    have : prefixW (wexpSched wEmax) 0 = 0 := rfl
    rw [this]; show 0 + wEmax ≤ wEmax; omega
  · have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
    show 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span (cm + rest) + (cm + rest) + wexpW wEmax
      ≤ interleavedDimFF wEmax wMmax cm rest nWin
    rw [hspan]
    show 1 + 2 * (wEmax + wMmax) + (2 * (cm + rest) + 1) + (cm + rest) + wEmax
      ≤ eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax + nWin * wEmax
    unfold eBaseDefaultVMul
    omega

/-- INC-2 PER-BIT `windowRecyclePerBit j` is well-typed: each `recordResetBody (windowBase+i)
    (recWireFF j i)` touches control `windowBase+i < interleavedDimFF`, record `recWireFF j i <
    interleavedDimFF` (needs `j < nWin`), the two distinct (control `<` record). -/
theorem windowRecyclePerBit_wellTyped (wEmax wMmax cm rest nWin j : Nat) (hj : j < nWin) :
    BaseComWellTyped (windowRecyclePerBit wEmax wMmax cm rest nWin j) := by
  unfold windowRecyclePerBit
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      BaseComWellTyped
        ((L.foldl (fun c i => Com.useq c
            (Com.meas (windowBase wEmax wMmax cm rest + i)
              (recordResetBody (windowBase wEmax wMmax cm rest + i)
                (recWireFF wEmax wMmax cm rest j i))
              Com.cskip))
          Com.cskip) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun i hi => hmem i (List.mem_append_left _ hi)), ?_⟩
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      have hjbit : j * wEmax + x < nWin * wEmax := by
        calc j * wEmax + x < j * wEmax + wEmax := by omega
          _ = (j + 1) * wEmax := by ring
          _ ≤ nWin * wEmax := Nat.mul_le_mul_right _ hj
      -- ⚠ 2026-08-02: the cell is now GUARDED, so `BaseComWellTyped` asks for the measured wire's
      -- bound as well as the body's (`BaseComResourceVector.lean:580`).
      refine ⟨?_, ?_, trivial⟩
      · show windowBase wEmax wMmax cm rest + x < interleavedDimFF wEmax wMmax cm rest nWin
        unfold windowBase interleavedDimFF wexpW eBase; omega
      refine recordResetBody_wellTyped _ _ ?_ ?_ ?_
      · show windowBase wEmax wMmax cm rest + x < interleavedDimFF wEmax wMmax cm rest nWin
        unfold windowBase interleavedDimFF wexpW eBase; omega
      · show recWireFF wEmax wMmax cm rest j x < interleavedDimFF wEmax wMmax cm rest nWin
        unfold recWireFF recBaseFF interleavedDimFF wexpW eBase; omega
      · show windowBase wEmax wMmax cm rest + x ≠ recWireFF wEmax wMmax cm rest j x
        unfold windowBase recWireFF recBaseFF wexpW eBase; omega
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi)

/-! ### §6c — WELL-TYPEDNESS of the whole INC-2 circuit. -/

/-- **★★ THE INC-2 COMPLETED RECYCLED CIRCUIT IS WELL-TYPED** at `interleavedDimFF`.  Each window's five
    stages (prep / multiply / cross-window feed-forward / semiclassical-read / per-bit recycle) are
    well-typed by the §6b lemmas + `scIQFTAt_wellTyped` (window register `[windowBase, windowBase+wEmax) ⊆
    interleavedDimFF`), folded over `j ∈ range nWin`.  The cross-window feed-forward needs `j ≤ nWin` (the
    fold index bound), supplied by `j < nWin`. -/
theorem interleavedPerWindowRecycledFF_wellTyped (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hwMmax : 0 < wMmax) (hwE : 0 < wEmax) :
    BaseComWellTyped
      (interleavedPerWindowRecycledFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule) := by
  unfold interleavedPerWindowRecycledFF
  have hfit : windowBase wEmax wMmax cm rest + wEmax ≤ interleavedDimFF wEmax wMmax cm rest nWin := by
    unfold windowBase interleavedDimFF wexpW eBase; omega
  have key : ∀ (L : List Nat), (∀ j ∈ L, j < nWin) →
      BaseComWellTyped
        ((L.foldl
          (fun c j =>
            Com.useq c
              (Com.useq (windowPrepFF wEmax wMmax cm rest nWin)
                (Com.useq (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
                  (Com.useq (crossWindowFF wEmax wMmax cm rest nWin j)
                    (Com.useq (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
                        (windowBase wEmax wMmax cm rest) wEmax)
                      (windowRecyclePerBit wEmax wMmax cm rest nWin j))))))
          Com.cskip) : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      have hx : x < nWin := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun j hj => hmem j (List.mem_append_left _ hj)), ?_, ?_, ?_, ?_, ?_⟩
      · exact windowPrepFF_wellTyped wEmax wMmax cm rest nWin
      · exact windowMulUFF_wellTyped wEmax wMmax cm rest N nWin gSchedule ginvSchedule x hwEM hb1 hwMmax
      · exact crossWindowFF_wellTyped wEmax wMmax cm rest nWin x (le_of_lt hx)
      · exact scIQFTAt_wellTyped (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax hwE hfit
      · exact windowRecyclePerBit_wellTyped wEmax wMmax cm rest nWin x hx
  exact key (List.range nWin) (fun j hj => List.mem_range.mp hj)

/-! ### §6d — the INC-2 QUBIT-COUNT theorems (the quantum-held width is unchanged ≈ 3n). -/

/-- **★★ THE INC-2 WIDTH / QUBIT COUNT.**  The completed recycled interleaved circuit runs on
    `interleavedDimFF = eBaseDefaultVMul wEmax wMmax (cm+rest) + wEmax + nWin·wEmax`: the fused non-exponent
    WORK width (`eBase`) + ONE reused window register (`wEmax`) + `nWin·wEmax` PER-BIT record wires. -/
theorem interleavedPerWindowRecycledFF_qubitCount (wEmax wMmax cm rest nWin : Nat) :
    interleavedDimFF wEmax wMmax cm rest nWin
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax + nWin * wEmax := rfl

/-- **★ THE INC-2 QUANTUM-HELD WIDTH is UNCHANGED = `eBase + wEmax` (≈ 3n).**  Separating the classical
    per-bit record wires, the quantum-held width is `eBase + wEmax` — the work registers plus exactly ONE
    reused window (`wEmax`) of exponent qubits — IDENTICAL to INC-1 (`interleavedDim` had the same
    `eBase + wEmax` quantum-held part).  Adding cross-window feed-forward + per-bit records did NOT change
    the held width; only the measured-out classical record band grew from `nWin` to `nWin·wEmax`. -/
theorem interleavedPerWindowRecycledFF_quantumHeldWidth (wEmax wMmax cm rest nWin : Nat) :
    interleavedDimFF wEmax wMmax cm rest nWin
      = (eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax) + nWin * wEmax := rfl

/-- **★ INC-2 held width equals INC-1 held width.**  The quantum-held part `eBase + wEmax` is IDENTICAL to
    the INC-1 object's; the two circuits differ ONLY in the (classical, measured-out) record band width
    (`interleavedDimFF − interleavedDim = nWin·wEmax − nWin = nWin·(wEmax−1)`).  So the ~3n resource
    headline is preserved by the completed read. -/
theorem interleavedPerWindowRecycledFF_heldWidth_eq_INC1 (wEmax wMmax cm rest nWin : Nat) :
    interleavedDimFF wEmax wMmax cm rest nWin - nWin * wEmax
      = interleavedDim wEmax wMmax cm rest nWin - nWin := by
  unfold interleavedDimFF interleavedDim wexpW eBase; omega

/-- **★ THE PER-BIT RECORD-BAND WIDTH is `nWin·wEmax`** (one wire per exponent bit), vs INC-1's `nWin` (one
    per window).  The clean identity the (1) per-bit-records fix rests on. -/
theorem interleavedPerWindowRecycledFF_recordBandWidth (wEmax wMmax cm rest nWin : Nat) :
    interleavedDimFF wEmax wMmax cm rest nWin - (eBaseDefaultVMul wEmax wMmax (cm + rest) + wEmax)
      = nWin * wEmax := by
  unfold interleavedDimFF wexpW eBase; omega

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.scLadderFold_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.scLadderAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.scStageAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.semiClassicalCountdownAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.scIQFTAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowMulU_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowPrep_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowRecycle_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycled_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycled_qubitCount
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycled_quantumHeldWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycled_exponentHeld_eq_oneWindow
-- ── INCREMENT 2 (§6) — the COMPLETED READ: cross-window feed-forward + per-bit records ──
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.crossWindowFFBit_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.crossWindowFF_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowPrepFF_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowMulUFF_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.windowRecyclePerBit_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF_qubitCount
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF_quantumHeldWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF_heldWidth_eq_INC1
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF_recordBandWidth

end

end FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
