/-
  FormalRV.Shor.Resource.PhysBaseMulDecomp — OPENING the physical base modular-multiplier
  `cGcMulEncodeGateControlledLocalPhys` TWO structural layers (well-typedness + resource vector),
  reducing its `BaseComWellTyped` and its `comRVec` to the WINDOW-FOLD `cGcMulNPhys` (two passes)
  plus the encode/swap gate leaves.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `cGcMulEncodeGateControlledLocalPhys` (the single remaining obligation at which BOTH the per-stage
  well-typedness AND the per-stage resource sum bottom out — see
  `FormalRV.Shor.Resource.PhysStageWellTyped`) has the two-layer skeleton

      cGcMulEncodeGateControlledLocalPhys
        = embedU (gcEncodeIn)                                     -- LAYER 1: the encode wrapper
          ; cGcMulInPlacePhys                                     --          (encode-in ; in-place ; encode-out)
          ; embedU (gcEncodeOut)
      cGcMulInPlacePhys
        = cGcMulNPhys (a-pass) ; embedU (cGcSwap) ; cGcMulNPhys (N−ainv-pass)   -- LAYER 2: pass1 ; swap ; pass2

  This file peels BOTH structural layers:

    • LAYER 1 (encode wrapper).  `…_of_core` reduces the wrapper's well-typedness to the middle
      `cGcMulInPlacePhys` (the two encode `embedU (Gate.toUCom …)` leaves discharged via
      `Gate.WellTyped_toUCom` on the `gcEncodeIn`/`gcEncodeOut` gate well-typedness); `…_decomp`
      unfolds its resource vector via `comRVec_useq`/`comRVec_embedU` (UNCONDITIONAL).

    • LAYER 2 (in-place pass/swap/pass).  `…_of_parts` reduces the in-place multiplier's
      well-typedness to the TWO `cGcMulNPhys` passes (the controlled Fredkin `cGcSwap` `embedU`
      leaf discharged via `Gate.WellTyped_toUCom`); `…_decomp` unfolds its resource vector.

    • COMBINED.  `…_of_passes` / `…_decomp_full` chain the two layers so the WHOLE base
      multiplier's well-typedness ⇐ the two `cGcMulNPhys` passes, and its resource vector = the
      encode-in / swap / encode-out leaves + the two passes' `comRVec`s.

  WHAT IS DISCHARGED vs HYPOTHESIZED.  ALL THREE gate well-typednesses are DISCHARGED (not left as
  hypotheses): `gcEncodeIn_wellTyped` / `gcEncodeOut_wellTyped` (both need `4·(n+1)+w+7 ≤ dim`) and
  `cGcSwap_wellTyped` (needs `5·(n+1)+w+9 ≤ dim`).  The `_of_core`/`_of_parts` variants ALSO exist
  taking those three as explicit hypotheses (the honest reduction pattern), for callers that want to
  supply them directly.

  WHAT REMAINS — THE DEEP BOTTLENECK.  `cGcMulNPhys` is a recursive `useq` fold over windows of the
  measured step `cGcStepPhys` (measured Babbush lookups / `flagComparePhaseU` comparator / measured
  adder carry sweeps — the physical measured-gadget stack).  Its `BaseComWellTyped` (per-window,
  per-branch) is NOT opened here; the whole-multiplier well-typedness reduces to exactly the two
  `cGcMulNPhys` passes as the remaining obligation.  Following the reviewer directive, NO closed
  integer resource formulas are forced — the decomposition is left structural (the two passes'
  `comRVec`s stay symbolic).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` —
  axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.GidneyControlledEncodePhys
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledMulPhys
open FormalRV.Shor.GidneyControlledEncodePhys
open FormalRV.BQAlgo.WindowedModNShor (swapCascade)
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Shor.ControlledSwap (cSwapCascade cSwapPair)

/-! ## §1. LAYER 1 — the encode wrapper.

    `cGcMulEncodeGateControlledLocalPhys = embedU (gcEncodeIn) ; (cGcMulInPlacePhys ; embedU (gcEncodeOut))`.
    Its well-typedness splits into three `useq` conjuncts (the encode-in/out `embedU` leaves +
    the middle in-place multiplier); its resource vector into the corresponding `comRVec`/`uRVec` sum. -/

/-- **★ LAYER 1 WELL-TYPEDNESS (hypotheses form).**  The base modular-multiplier is well-typed
    provided the two encode adapters are well-typed gates AND the middle in-place multiplier is
    well-typed.  The two encode `embedU (Gate.toUCom …)` leaves are discharged from `hIn`/`hOut` via
    `Gate.WellTyped_toUCom`; the middle is `hCore`. -/
theorem baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core
    (dim w n a ainv N numWin S : Nat)
    (hIn : Gate.WellTyped dim (gcEncodeIn w (n + 1) numWin))
    (hCore : BaseComWellTyped (cGcMulInPlacePhys dim w n a ainv N numWin S))
    (hOut : Gate.WellTyped dim (gcEncodeOut w (n + 1) numWin)) :
    BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S) := by
  simp only [cGcMulEncodeGateControlledLocalPhys, BaseComWellTyped]
  exact ⟨Gate.WellTyped_toUCom dim (gcEncodeIn w (n + 1) numWin) hIn,
         hCore,
         Gate.WellTyped_toUCom dim (gcEncodeOut w (n + 1) numWin) hOut⟩

/-- **★ LAYER 1 RESOURCE DECOMPOSITION (unconditional).**  The base modular-multiplier's resource
    vector unfolds structurally to the encode-in leaf `+` (the in-place multiplier's `comRVec` `+`
    the encode-out leaf).  Pure `comRVec_useq`/`comRVec_embedU` fold — NO well-typedness needed. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp
    (dim w n a ainv N numWin S : Nat) :
    comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)
      = uRVec (Gate.toUCom dim (gcEncodeIn w (n + 1) numWin))
        + (comRVec (cGcMulInPlacePhys dim w n a ainv N numWin S)
          + uRVec (Gate.toUCom dim (gcEncodeOut w (n + 1) numWin))) := by
  simp only [cGcMulEncodeGateControlledLocalPhys, comRVec_useq, comRVec_embedU]

/-! ## §2. LAYER 2 — the in-place multiply (pass1 ; swap ; pass2).

    `cGcMulInPlacePhys = (cGcMulNPhys (a-pass) ; embedU (cGcSwap)) ; cGcMulNPhys (N−ainv-pass)`
    — matching the EXACT `useq`-association of the def (`useq (useq pass1 swap) pass2`). -/

/-- **★ LAYER 2 WELL-TYPEDNESS (hypotheses form).**  The in-place multiplier is well-typed provided
    BOTH `cGcMulNPhys` passes are well-typed AND the controlled Fredkin swap is a well-typed gate.
    The swap `embedU (Gate.toUCom …)` leaf is discharged from `hSwap` via `Gate.WellTyped_toUCom`;
    the two passes are `hPass1`/`hPass2`.  Matches the `useq (useq pass1 swap) pass2` association. -/
theorem baseComWellTyped_cGcMulInPlacePhys_of_parts
    (dim w n a ainv N numWin S : Nat)
    (hPass1 : BaseComWellTyped (cGcMulNPhys dim w n a N numWin S numWin))
    (hSwap : Gate.WellTyped dim (cGcSwap w (n + 1) numWin))
    (hPass2 : BaseComWellTyped (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)) :
    BaseComWellTyped (cGcMulInPlacePhys dim w n a ainv N numWin S) := by
  simp only [cGcMulInPlacePhys, BaseComWellTyped]
  exact ⟨⟨hPass1, Gate.WellTyped_toUCom dim (cGcSwap w (n + 1) numWin) hSwap⟩, hPass2⟩

/-- **★ LAYER 2 RESOURCE DECOMPOSITION (unconditional).**  The in-place multiplier's resource
    vector unfolds structurally to `(pass1's comRVec + swap leaf) + pass2's comRVec` — matching the
    `useq (useq pass1 swap) pass2` association of the def.  Pure `comRVec_useq`/`comRVec_embedU`. -/
theorem comRVec_cGcMulInPlacePhys_decomp
    (dim w n a ainv N numWin S : Nat) :
    comRVec (cGcMulInPlacePhys dim w n a ainv N numWin S)
      = (comRVec (cGcMulNPhys dim w n a N numWin S numWin)
          + uRVec (Gate.toUCom dim (cGcSwap w (n + 1) numWin)))
        + comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin) := by
  simp only [cGcMulInPlacePhys, comRVec_useq, comRVec_embedU]

/-! ## §3. THE THREE GATE WELL-TYPEDNESSES — DISCHARGED (given a single `dim` bound).

    `gcEncodeIn_wellTyped` / `gcEncodeOut_wellTyped` each need `4·(n+1)+w+7 ≤ dim`; `cGcSwap_wellTyped`
    needs `5·(n+1)+w+9 ≤ dim`.  The latter dominates, so the SINGLE bound `5·(n+1)+w+9 ≤ dim`
    discharges all three (the encode bounds follow by `omega`).  These let the reductions below drop
    the three gate-WT hypotheses entirely. -/

/-- The encode-in adapter is well-typed at any `dim ≥ 5·(n+1)+w+9`. -/
theorem gcEncodeIn_wellTyped_of_dim59 (w n numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    Gate.WellTyped dim (gcEncodeIn w (n + 1) numWin) :=
  gcEncodeIn_wellTyped w n numWin dim hbw (by omega)

/-- The encode-out adapter is well-typed at any `dim ≥ 5·(n+1)+w+9`. -/
theorem gcEncodeOut_wellTyped_of_dim59 (w n numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    Gate.WellTyped dim (gcEncodeOut w (n + 1) numWin) :=
  gcEncodeOut_wellTyped w n numWin dim hbw (by omega)

/-! ## §4. LAYER 2 with the swap DISCHARGED — reduces the in-place multiplier to the two passes only. -/

/-- **★ LAYER 2 WELL-TYPEDNESS (swap discharged).**  With `5·(n+1)+w+9 ≤ dim`, the in-place
    multiplier is well-typed provided ONLY the two `cGcMulNPhys` passes are well-typed — the
    controlled Fredkin swap is discharged via `cGcSwap_wellTyped`. -/
theorem baseComWellTyped_cGcMulInPlacePhys_of_passes
    (dim w n a ainv N numWin S : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim)
    (hPass1 : BaseComWellTyped (cGcMulNPhys dim w n a N numWin S numWin))
    (hPass2 : BaseComWellTyped (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)) :
    BaseComWellTyped (cGcMulInPlacePhys dim w n a ainv N numWin S) :=
  baseComWellTyped_cGcMulInPlacePhys_of_parts dim w n a ainv N numWin S
    hPass1 (cGcSwap_wellTyped w n numWin dim hbw hdim) hPass2

/-! ## §5. LAYER 1 with the encode adapters DISCHARGED — reduces the wrapper to the middle multiplier. -/

/-- **★ LAYER 1 WELL-TYPEDNESS (encode adapters discharged).**  With `5·(n+1)+w+9 ≤ dim`, the base
    modular-multiplier is well-typed provided ONLY the middle in-place multiplier is well-typed —
    both encode adapters are discharged via `gcEncodeIn/Out_wellTyped`. -/
theorem baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core'
    (dim w n a ainv N numWin S : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim)
    (hCore : BaseComWellTyped (cGcMulInPlacePhys dim w n a ainv N numWin S)) :
    BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S) :=
  baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core dim w n a ainv N numWin S
    (gcEncodeIn_wellTyped_of_dim59 w n numWin dim hbw hdim)
    hCore
    (gcEncodeOut_wellTyped_of_dim59 w n numWin dim hbw hdim)

/-! ## §6. ★★ COMBINED — the whole base multiplier reduced to the TWO `cGcMulNPhys` passes. -/

/-- **★★ WHOLE-MULTIPLIER WELL-TYPEDNESS ⇐ THE TWO WINDOW-FOLD PASSES.**  With `5·(n+1)+w+9 ≤ dim`,
    the physical base modular-multiplier `cGcMulEncodeGateControlledLocalPhys` is well-typed provided
    ONLY the two `cGcMulNPhys` window-fold passes (`a` and `N−ainv`) are well-typed.  All THREE
    intermediate gate leaves — `gcEncodeIn`, `cGcSwap`, `gcEncodeOut` — are DISCHARGED.  The two
    passes are the single remaining obligation, bottoming out at the deep measured-gadget fold. -/
theorem baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes
    (dim w n a ainv N numWin S : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim)
    (hPass1 : BaseComWellTyped (cGcMulNPhys dim w n a N numWin S numWin))
    (hPass2 : BaseComWellTyped (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)) :
    BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S) :=
  baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core' dim w n a ainv N numWin S hbw hdim
    (baseComWellTyped_cGcMulInPlacePhys_of_passes dim w n a ainv N numWin S hbw hdim hPass1 hPass2)

/-- **★★ WHOLE-MULTIPLIER RESOURCE DECOMPOSITION (unconditional).**  Chaining LAYER 1 into LAYER 2:
    the base modular-multiplier's resource vector unfolds structurally to the encode-in leaf `+`
    ((pass1's `comRVec` `+` the swap leaf `+` pass2's `comRVec`) `+` the encode-out leaf).  The two
    `cGcMulNPhys` passes' `comRVec`s stay SYMBOLIC — following the reviewer directive, NO closed
    integer formula is forced; the decomposition bottoms out at the two window-fold passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full
    (dim w n a ainv N numWin S : Nat) :
    comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)
      = uRVec (Gate.toUCom dim (gcEncodeIn w (n + 1) numWin))
        + (((comRVec (cGcMulNPhys dim w n a N numWin S numWin)
              + uRVec (Gate.toUCom dim (cGcSwap w (n + 1) numWin)))
            + comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin))
          + uRVec (Gate.toUCom dim (gcEncodeOut w (n + 1) numWin))) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp,
      comRVec_cGcMulInPlacePhys_decomp]

/-! ## §7. ADAPTER-LEAF GATE COUNTS — `gcEncodeIn` / `gcEncodeOut` / `cGcSwap`.

    The three adapter/encode/swap gate leaves are `Gate` objects with a clean
    cascade structure.  We compute their EXACT `Resource.countToffoli/countCNOT/
    countX/countI` as closed `Nat` formulas in `w,n,numWin`, so the shared
    `uRVec_toUCom` bridge charges each its honest physical cost.

    • `gcEncodeIn`/`gcEncodeOut` are PURE Clifford (a 3-CX `swapCascade` over `n+1`
      bits + one `Gate.X`): `#Toffoli = 0`, `#CNOT = 3·(n+1)`, `#X = 1`, `#I = 3`.
    • `cGcSwap` is a controlled Fredkin family `cSwapCascade` over `n+1` bits — each
      Fredkin pair `CX ; CCX ; CX` is ONE Toffoli + two CNOTs — so it GENUINELY
      carries Toffolis: `#Toffoli = n+1`, `#CNOT = 2·(n+1)`, `#X = 0`, `#I = 1`. -/

/-- **Generic `countToffoli` of the cascade `foldl`.**  A left fold of
    `Gate.seq g (step i)` over a list, with every leaf `step i` carrying `C`
    Toffolis, has `countToffoli init + |L|·C` Toffolis. -/
theorem countToffoli_foldl_seq (step : Nat → Gate) (C : Nat)
    (hstep : ∀ i, Resource.countToffoli (step i) = C) (L : List Nat) (init : Gate) :
    Resource.countToffoli (L.foldl (fun g i => Gate.seq g (step i)) init)
      = Resource.countToffoli init + L.length * C := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Resource.countToffoli_seq, hstep, List.length_cons]
      ring

/-- **Generic `countCNOT` of the cascade `foldl`.** -/
theorem countCNOT_foldl_seq (step : Nat → Gate) (C : Nat)
    (hstep : ∀ i, Resource.countCNOT (step i) = C) (L : List Nat) (init : Gate) :
    Resource.countCNOT (L.foldl (fun g i => Gate.seq g (step i)) init)
      = Resource.countCNOT init + L.length * C := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Resource.countCNOT_seq, hstep, List.length_cons]
      ring

/-- **Generic `countX` of the cascade `foldl`.** -/
theorem countX_foldl_seq (step : Nat → Gate) (C : Nat)
    (hstep : ∀ i, Resource.countX (step i) = C) (L : List Nat) (init : Gate) :
    Resource.countX (L.foldl (fun g i => Gate.seq g (step i)) init)
      = Resource.countX init + L.length * C := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Resource.countX_seq, hstep, List.length_cons]
      ring

/-- **Generic `countI` of the cascade `foldl`.** -/
theorem countI_foldl_seq (step : Nat → Gate) (C : Nat)
    (hstep : ∀ i, Resource.countI (step i) = C) (L : List Nat) (init : Gate) :
    Resource.countI (L.foldl (fun g i => Gate.seq g (step i)) init)
      = Resource.countI init + L.length * C := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Resource.countI_seq, hstep, List.length_cons]
      ring

/-! ### §7.1 The single-CX cascade `cxCascade`: `n` CNOTs, no Toffolis, one residual `Gate.I`. -/

theorem countToffoli_cxCascade (ctrl tgt : Nat → Nat) (n : Nat) :
    Resource.countToffoli (cxCascade ctrl tgt n) = 0 := by
  rw [cxCascade, countToffoli_foldl_seq (fun i => Gate.CX (ctrl i) (tgt i)) 0
    (fun _ => rfl)]
  simp [Resource.countToffoli]

theorem countCNOT_cxCascade (ctrl tgt : Nat → Nat) (n : Nat) :
    Resource.countCNOT (cxCascade ctrl tgt n) = n := by
  rw [cxCascade, countCNOT_foldl_seq (fun i => Gate.CX (ctrl i) (tgt i)) 1
    (fun _ => rfl)]
  simp [Resource.countCNOT]

theorem countX_cxCascade (ctrl tgt : Nat → Nat) (n : Nat) :
    Resource.countX (cxCascade ctrl tgt n) = 0 := by
  rw [cxCascade, countX_foldl_seq (fun i => Gate.CX (ctrl i) (tgt i)) 0
    (fun _ => rfl)]
  simp [Resource.countX]

theorem countI_cxCascade (ctrl tgt : Nat → Nat) (n : Nat) :
    Resource.countI (cxCascade ctrl tgt n) = 1 := by
  rw [cxCascade, countI_foldl_seq (fun i => Gate.CX (ctrl i) (tgt i)) 0
    (fun _ => rfl)]
  simp [Resource.countI]

/-! ### §7.2 The 3-CX register swap `swapCascade`: `3n` CNOTs, no Toffolis, three residual `Gate.I`. -/

theorem countToffoli_swapCascade (u v : Nat → Nat) (n : Nat) :
    Resource.countToffoli (swapCascade u v n) = 0 := by
  simp only [swapCascade, Resource.countToffoli_seq,
    countToffoli_cxCascade]

theorem countCNOT_swapCascade (u v : Nat → Nat) (n : Nat) :
    Resource.countCNOT (swapCascade u v n) = 3 * n := by
  simp only [swapCascade, Resource.countCNOT_seq, countCNOT_cxCascade]
  ring

theorem countX_swapCascade (u v : Nat → Nat) (n : Nat) :
    Resource.countX (swapCascade u v n) = 0 := by
  simp only [swapCascade, Resource.countX_seq, countX_cxCascade]

theorem countI_swapCascade (u v : Nat → Nat) (n : Nat) :
    Resource.countI (swapCascade u v n) = 3 := by
  simp only [swapCascade, Resource.countI_seq, countI_cxCascade]

/-! ### §7.3 `gcEncodeIn` / `gcEncodeOut`: PURE Clifford adapters (no Toffoli). -/

/-- `gcEncodeIn = swapCascade … (n+1) ; Gate.X` — no Toffolis. -/
theorem countToffoli_gcEncodeIn (w n numWin : Nat) :
    Resource.countToffoli (gcEncodeIn w (n + 1) numWin) = 0 := by
  simp only [gcEncodeIn, Resource.countToffoli_seq, countToffoli_swapCascade,
    Resource.countToffoli]

theorem countCNOT_gcEncodeIn (w n numWin : Nat) :
    Resource.countCNOT (gcEncodeIn w (n + 1) numWin) = 3 * (n + 1) := by
  simp only [gcEncodeIn, Resource.countCNOT_seq, countCNOT_swapCascade,
    Resource.countCNOT, Nat.add_zero]

theorem countX_gcEncodeIn (w n numWin : Nat) :
    Resource.countX (gcEncodeIn w (n + 1) numWin) = 1 := by
  simp only [gcEncodeIn, Resource.countX_seq, countX_swapCascade, Resource.countX]

theorem countI_gcEncodeIn (w n numWin : Nat) :
    Resource.countI (gcEncodeIn w (n + 1) numWin) = 3 := by
  simp only [gcEncodeIn, Resource.countI_seq, countI_swapCascade, Resource.countI]

/-- `gcEncodeOut = Gate.X ; swapCascade … (n+1)` — no Toffolis. -/
theorem countToffoli_gcEncodeOut (w n numWin : Nat) :
    Resource.countToffoli (gcEncodeOut w (n + 1) numWin) = 0 := by
  simp only [gcEncodeOut, Resource.countToffoli_seq, countToffoli_swapCascade,
    Resource.countToffoli]

theorem countCNOT_gcEncodeOut (w n numWin : Nat) :
    Resource.countCNOT (gcEncodeOut w (n + 1) numWin) = 3 * (n + 1) := by
  simp only [gcEncodeOut, Resource.countCNOT_seq, countCNOT_swapCascade,
    Resource.countCNOT, Nat.zero_add]

theorem countX_gcEncodeOut (w n numWin : Nat) :
    Resource.countX (gcEncodeOut w (n + 1) numWin) = 1 := by
  simp only [gcEncodeOut, Resource.countX_seq, countX_swapCascade, Resource.countX]

theorem countI_gcEncodeOut (w n numWin : Nat) :
    Resource.countI (gcEncodeOut w (n + 1) numWin) = 3 := by
  simp only [gcEncodeOut, Resource.countI_seq, countI_swapCascade, Resource.countI]

/-! ### §7.4 `cGcSwap`: the controlled Fredkin family — it GENUINELY carries Toffolis.

    `cSwapPair ctrl a b = CX(a,b) ; CCX(ctrl,b,a) ; CX(a,b)` — ONE Toffoli, two
    CNOTs per pair.  `cSwapCascade` chains `n` such pairs onto a base `Gate.I`. -/

theorem countToffoli_cSwapPair (ctrl a b : Nat) :
    Resource.countToffoli (cSwapPair ctrl a b) = 1 := by
  simp [cSwapPair, Resource.countToffoli]

theorem countCNOT_cSwapPair (ctrl a b : Nat) :
    Resource.countCNOT (cSwapPair ctrl a b) = 2 := by
  simp [cSwapPair, Resource.countCNOT]

theorem countX_cSwapPair (ctrl a b : Nat) :
    Resource.countX (cSwapPair ctrl a b) = 0 := by
  simp [cSwapPair, Resource.countX]

theorem countI_cSwapPair (ctrl a b : Nat) :
    Resource.countI (cSwapPair ctrl a b) = 0 := by
  simp [cSwapPair, Resource.countI]

/-- `cSwapCascade` over `n` bits: `n` Toffolis (one per Fredkin pair). -/
theorem countToffoli_cSwapCascade (ctrl : Nat) (u v : Nat → Nat) :
    ∀ n, Resource.countToffoli (cSwapCascade ctrl u v n) = n
  | 0 => rfl
  | n + 1 => by
      show Resource.countToffoli (Gate.seq (cSwapCascade ctrl u v n)
        (cSwapPair ctrl (u n) (v n))) = n + 1
      rw [Resource.countToffoli_seq, countToffoli_cSwapCascade ctrl u v n,
        countToffoli_cSwapPair]

theorem countCNOT_cSwapCascade (ctrl : Nat) (u v : Nat → Nat) :
    ∀ n, Resource.countCNOT (cSwapCascade ctrl u v n) = 2 * n
  | 0 => rfl
  | n + 1 => by
      show Resource.countCNOT (Gate.seq (cSwapCascade ctrl u v n)
        (cSwapPair ctrl (u n) (v n))) = 2 * (n + 1)
      rw [Resource.countCNOT_seq, countCNOT_cSwapCascade ctrl u v n,
        countCNOT_cSwapPair]; ring

theorem countX_cSwapCascade (ctrl : Nat) (u v : Nat → Nat) :
    ∀ n, Resource.countX (cSwapCascade ctrl u v n) = 0
  | 0 => rfl
  | n + 1 => by
      show Resource.countX (Gate.seq (cSwapCascade ctrl u v n)
        (cSwapPair ctrl (u n) (v n))) = 0
      rw [Resource.countX_seq, countX_cSwapCascade ctrl u v n, countX_cSwapPair]

theorem countI_cSwapCascade (ctrl : Nat) (u v : Nat → Nat) :
    ∀ n, Resource.countI (cSwapCascade ctrl u v n) = 1
  | 0 => rfl
  | n + 1 => by
      show Resource.countI (Gate.seq (cSwapCascade ctrl u v n)
        (cSwapPair ctrl (u n) (v n))) = 1
      rw [Resource.countI_seq, countI_cSwapCascade ctrl u v n, countI_cSwapPair]

/-- `cGcSwap w (n+1) numWin = cSwapCascade … (n+1)` — the swap adapter carries
    `n+1` Toffolis (ONE per data bit): it is NOT Clifford. -/
theorem countToffoli_cGcSwap (w n numWin : Nat) :
    Resource.countToffoli (cGcSwap w (n + 1) numWin) = n + 1 := by
  simp only [cGcSwap, countToffoli_cSwapCascade]

theorem countCNOT_cGcSwap (w n numWin : Nat) :
    Resource.countCNOT (cGcSwap w (n + 1) numWin) = 2 * (n + 1) := by
  simp only [cGcSwap, countCNOT_cSwapCascade]

theorem countX_cGcSwap (w n numWin : Nat) :
    Resource.countX (cGcSwap w (n + 1) numWin) = 0 := by
  simp only [cGcSwap, countX_cSwapCascade]

theorem countI_cGcSwap (w n numWin : Nat) :
    Resource.countI (cGcSwap w (n + 1) numWin) = 1 := by
  simp only [cGcSwap, countI_cSwapCascade]

/-! ## §8. ADAPTER-LEAF RVec RECORDS — via the shared `uRVec_toUCom` bridge.

    Each adapter leaf's translated `uRVec (Gate.toUCom …)` is now a CLOSED `RVec`
    record in `w,n,numWin`, obtained by feeding the §7 counts through `uRVec_toUCom`. -/

/-- **★ `gcEncodeIn` leaf RVec.**  Pure Clifford: `0 T / 0 S / 0 H / 1 X / 3 idc /
    3·(n+1) CNOT / 4 oneQ / 3·(n+1)+4 gates`. -/
theorem uRVec_gcEncodeIn (dim w n numWin : Nat) :
    uRVec (Gate.toUCom dim (gcEncodeIn w (n + 1) numWin))
      = { t := 7 * 0, s := 0, h := 2 * 0, x := 1, idc := 3,
          cnot := 6 * 0 + 3 * (n + 1),
          oneQ := 9 * 0 + 1 + 3, gates := 15 * 0 + 1 + 3 + 3 * (n + 1),
          meas := 0, ambientWidth := dim } := by
  rw [uRVec_toUCom, countToffoli_gcEncodeIn, countCNOT_gcEncodeIn,
    countX_gcEncodeIn, countI_gcEncodeIn]

/-- **★ `gcEncodeOut` leaf RVec.**  Same shape as `gcEncodeIn`. -/
theorem uRVec_gcEncodeOut (dim w n numWin : Nat) :
    uRVec (Gate.toUCom dim (gcEncodeOut w (n + 1) numWin))
      = { t := 7 * 0, s := 0, h := 2 * 0, x := 1, idc := 3,
          cnot := 6 * 0 + 3 * (n + 1),
          oneQ := 9 * 0 + 1 + 3, gates := 15 * 0 + 1 + 3 + 3 * (n + 1),
          meas := 0, ambientWidth := dim } := by
  rw [uRVec_toUCom, countToffoli_gcEncodeOut, countCNOT_gcEncodeOut,
    countX_gcEncodeOut, countI_gcEncodeOut]

/-- **★ `cGcSwap` leaf RVec.**  The controlled Fredkin family — GENUINELY carries
    Toffolis: `7·(n+1) T / 0 S / 2·(n+1) H / 0 X / 1 idc / 6·(n+1)+2·(n+1) CNOT /
    9·(n+1)+1 oneQ / 15·(n+1)+1 gates`.  Its `.t`/`.h`/`.cnot` are the honest
    nonzero adapter cost — NOT zeroed. -/
theorem uRVec_cGcSwap (dim w n numWin : Nat) :
    uRVec (Gate.toUCom dim (cGcSwap w (n + 1) numWin))
      = { t := 7 * (n + 1), s := 0, h := 2 * (n + 1), x := 0, idc := 1,
          cnot := 6 * (n + 1) + 2 * (n + 1),
          oneQ := 9 * (n + 1) + 0 + 1,
          gates := 15 * (n + 1) + 0 + 1 + 2 * (n + 1),
          meas := 0, ambientWidth := dim } := by
  rw [uRVec_toUCom, countToffoli_cGcSwap, countCNOT_cGcSwap, countX_cGcSwap,
    countI_cGcSwap]

/-! ## §9. ★★ STRENGTHENED WHOLE-MULTIPLIER RESOURCE DECOMPOSITION — per field.

    Chaining `…_decomp_full` with the §8 adapter records, EVERY field of the base
    multiplier's `comRVec` is now `<closed adapter overhead in w,n,numWin> +`
    `(pass1.<field> + pass2.<field>)`.  So the base-multiplier resource is CLOSED
    EXCEPT the two `cGcMulNPhys` window-fold passes — the adapter/encode/swap
    overhead is fully counted for every field. -/

/-- **★★ `t` field.**  Adapter T-overhead `7·(n+1)` (all from the `cGcSwap` Fredkin
    family; the encode adapters are T-free) `+` the two passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_t
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).t
      = 7 * (n + 1)
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).t
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).t) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_t, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `s` field.**  No Clifford-S anywhere in the adapters `+` the two passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_s
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).s
      = 0
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).s
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).s) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_s, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `h` field.**  Adapter H-overhead `2·(n+1)` (the `cGcSwap` Fredkins) `+` passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_h
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).h
      = 2 * (n + 1)
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).h
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).h) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_h, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `x` field.**  Adapter X-overhead `2` (one per encode adapter) `+` passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_x
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).x
      = 2
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).x
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).x) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_x, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `idc` field.**  Adapter identity-overhead `3 + 1 + 3 = 7` (three per
    `swapCascade`-based encode adapter, one per `cSwapCascade` swap) `+` passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_idc
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).idc
      = 7
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).idc
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).idc) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_idc, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `cnot` field.**  Adapter CNOT-overhead `3·(n+1) + 8·(n+1) + 3·(n+1) =
    14·(n+1)` (two encode 3-CX swaps + the Fredkin family's `6·(n+1)+2·(n+1)`) `+`
    passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_cnot
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).cnot
      = 14 * (n + 1)
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).cnot
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).cnot) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_cnot, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `oneQ` field.**  Adapter one-qubit-overhead `4 + (9·(n+1)+1) + 4 =
    9·(n+1)+9` (encode adapters + the Fredkin family's one-qubit slots) `+` passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_oneQ
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).oneQ
      = (9 * (n + 1) + 9)
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).oneQ
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).oneQ) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_oneQ, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `gates` field.**  Adapter total-gate-overhead `(3·(n+1)+4) +
    (15·(n+1)+1+2·(n+1)) + (3·(n+1)+4) = 23·(n+1)+9` `+` passes. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_gates
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).gates
      = (23 * (n + 1) + 9)
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).gates
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).gates) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_gates, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

/-- **★★ `meas` field.**  The three adapter leaves are bare unitaries (no
    measurement); the measurement inventory is EXACTLY the two passes'. -/
theorem comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_meas
    (dim w n a ainv N numWin S : Nat) :
    (comRVec (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)).meas
      = 0
        + ((comRVec (cGcMulNPhys dim w n a N numWin S numWin)).meas
          + (comRVec (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)).meas) := by
  rw [comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full]
  simp only [RVec.add_meas, uRVec_gcEncodeIn, uRVec_gcEncodeOut, uRVec_cGcSwap]
  omega

end FormalRV.Shor.Resource

-- ✅ LAYER 1 — encode wrapper: well-typedness (hypotheses form) + unconditional resource decomposition:
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp
-- ✅ LAYER 2 — in-place pass/swap/pass: well-typedness (hypotheses form) + unconditional resource decomposition:
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulInPlacePhys_of_parts
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulInPlacePhys_decomp
-- ✅ the THREE gate well-typednesses DISCHARGED (single `dim ≥ 5·(n+1)+w+9` bound):
#verify_clean FormalRV.Shor.Resource.gcEncodeIn_wellTyped_of_dim59
#verify_clean FormalRV.Shor.Resource.gcEncodeOut_wellTyped_of_dim59
-- ✅ swap / encode discharged forms (reduce each layer to its inner obligation):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulInPlacePhys_of_passes
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_core'
-- ✅ ★★ COMBINED — whole base multiplier reduced to the TWO `cGcMulNPhys` passes (WT + resource):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_full
-- ✅ §7 ADAPTER-LEAF GATE COUNTS — encode adapters (pure Clifford) + the Fredkin swap (carries Toffolis):
#verify_clean FormalRV.Shor.Resource.countToffoli_gcEncodeIn
#verify_clean FormalRV.Shor.Resource.countCNOT_gcEncodeIn
#verify_clean FormalRV.Shor.Resource.countX_gcEncodeIn
#verify_clean FormalRV.Shor.Resource.countI_gcEncodeIn
#verify_clean FormalRV.Shor.Resource.countToffoli_gcEncodeOut
#verify_clean FormalRV.Shor.Resource.countCNOT_gcEncodeOut
#verify_clean FormalRV.Shor.Resource.countX_gcEncodeOut
#verify_clean FormalRV.Shor.Resource.countI_gcEncodeOut
#verify_clean FormalRV.Shor.Resource.countToffoli_cGcSwap
#verify_clean FormalRV.Shor.Resource.countCNOT_cGcSwap
#verify_clean FormalRV.Shor.Resource.countX_cGcSwap
#verify_clean FormalRV.Shor.Resource.countI_cGcSwap
-- ✅ §8 ADAPTER-LEAF RVec RECORDS (via `uRVec_toUCom`):
#verify_clean FormalRV.Shor.Resource.uRVec_gcEncodeIn
#verify_clean FormalRV.Shor.Resource.uRVec_gcEncodeOut
#verify_clean FormalRV.Shor.Resource.uRVec_cGcSwap
-- ✅ §9 ★★ STRENGTHENED PER-FIELD DECOMPOSITION — closed adapter overhead + the two passes:
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_t
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_s
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_h
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_x
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_idc
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_oneQ
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_gates
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_meas
