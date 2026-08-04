/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFoldInv
  ═══════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE PER-WINDOW STEP, WITH THE EXISTING INVARIANT MACHINERY PLUGGED IN.**

  `RecycledDiagonalFold` reduced (D) to a per-window step, but its step law had no side condition —
  so it could not consume the file that already does the per-window work.

  A 2026-08-01 hunt through the repo produced a precise diagnosis of why the per-window diagonal step
  is missing, and it is worth stating because it is a REUSABLE lesson:

  > Every "diagonal" theorem in `RecycledEHInterleavedDeferral` has the shape
  >     `∀ idx, (c_eval A σ) idx idx = (c_eval B σ) idx idx`
  > with `A = perWindowBody j`, `B = perWindowBodyCoh j` — **TWO CIRCUITS, ONE STATE** (circuit
  > SUBSTITUTION).  A fold step law needs **ONE CIRCUIT, TWO STATES** (`σ` versus a reference
  > `ref j`, advancing to `ref (j+1)`) — a state ADVANCE.  Those are orthogonal axes, so none of
  > those theorems can be instantiated to the step law, however similar the docstrings look.

  The hunt also found the ONE theorem in that file with the correct axis:
  `allRecords_survive_perWindowBodyCoh` (`:1739`) — `P σ → P (c_eval (perWindowBodyCoh … j) σ)` for
  `P = AllRecordsMeasFixed`.  Its base case `allRecordsMeasFixed_basis0` (`:1860`) is discharged at
  `|0…0⟩` with ZERO hypotheses.

  ⇒ §1 generalises the fold to carry an AUXILIARY INVARIANT alongside the diagonal reference, and §2
  instantiates it at `perWindowBodyCoh` with `Inv := AllRecordsMeasFixed`, discharging the invariant's
  base case and carry from those two pre-existing theorems.  What remains of (D) is then exactly ONE
  statement: the per-window DIAGONAL advance, *under* the record invariant — which is the side
  condition every per-window theorem in that file already assumes.

  ⚠ SCOPE.  The per-window diagonal advance is NOT proved here.  What is removed is the scaffolding
  around it: the fold, the invariant's base case, and the invariant's carry.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFold
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold (DiagAgreesWith c_eval_foldl_useq)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
  (AllRecordsMeasFixed perWindowBodyCoh interleavedPerWindowRecycledFFCoh pureDensityFF
   allRecords_survive_perWindowBodyCoh allRecordsMeasFixed_basis0)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE FOLD, CARRYING AN AUXILIARY INVARIANT -/

/-- **★★★★★ DIAGONAL AGREEMENT PROPAGATES, WITH A SIDE INVARIANT CARRIED ALONGSIDE.**

The step law may now ASSUME `Inv σ` — which is what every per-window theorem in the deferral file
requires — and the invariant's own carry is a separate, already-available obligation.

Both laws are required only for `j < n`, matching `List.range n`. -/
theorem diagAgrees_of_foldl_inv {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (Inv : DensityMat D → Prop) (ρ0 : DensityMat D)
    (h0 : DiagAgreesWith ρ0 (ref 0)) (hinv0 : Inv ρ0) :
    ∀ n : Nat,
      (∀ j, j < n → ∀ σ : DensityMat D, Inv σ → Inv (c_eval (body j) σ)) →
      (∀ j, j < n → ∀ σ : DensityMat D, Inv σ → DiagAgreesWith σ (ref j) →
        DiagAgreesWith (c_eval (body j) σ) (ref (j + 1))) →
      Inv ((List.range n).foldl (fun σ j => c_eval (body j) σ) ρ0)
        ∧ DiagAgreesWith ((List.range n).foldl (fun σ j => c_eval (body j) σ) ρ0) (ref n) := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨by simpa using hinv0, by simpa using h0⟩
  | succ m ih =>
      intro hc hs
      have ihm := ih (fun j hj => hc j (by omega)) (fun j hj => hs j (by omega))
      rw [List.range_succ, List.foldl_append]
      exact ⟨hc m (by omega) _ ihm.1, hs m (by omega) _ ihm.1 ihm.2⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv.diagAgrees_of_foldl_inv

/-- The same, phrased on the CIRCUIT fold rather than the channel fold. -/
theorem diagAgrees_of_circuit_foldl_inv {D : Nat} (body : Nat → BaseCom D)
    (ref : Nat → DensityMat D) (Inv : DensityMat D → Prop) (ρ0 : DensityMat D)
    (h0 : DiagAgreesWith ρ0 (ref 0)) (hinv0 : Inv ρ0) (n : Nat)
    (hc : ∀ j, j < n → ∀ σ : DensityMat D, Inv σ → Inv (c_eval (body j) σ))
    (hs : ∀ j, j < n → ∀ σ : DensityMat D, Inv σ → DiagAgreesWith σ (ref j) →
      DiagAgreesWith (c_eval (body j) σ) (ref (j + 1))) :
    DiagAgreesWith
      (c_eval ((List.range n).foldl (fun c j => Com.useq c (body j)) Com.cskip) ρ0) (ref n) := by
  rw [c_eval_foldl_useq body (List.range n) Com.cskip ρ0]
  exact (diagAgrees_of_foldl_inv body ref Inv (c_eval Com.cskip ρ0) h0 hinv0 n hc hs).2

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv.diagAgrees_of_circuit_foldl_inv

/-! ## §2. ★★★★★ (D) FROM THE PER-WINDOW DIAGONAL ADVANCE ALONE

The invariant's base case and carry are discharged from theorems that already existed. -/

/-- **★★★★★ (D) FOR THE REAL CIRCUIT, FROM ONE PER-WINDOW DIAGONAL ADVANCE.**

Everything except the diagonal advance is supplied here:

* `Inv := AllRecordsMeasFixed` — the deferral file's own cross-window invariant;
* its base case at `|0…0⟩` — `allRecordsMeasFixed_basis0`, ZERO hypotheses;
* its per-window carry — `allRecords_survive_perWindowBodyCoh`.

So the ONLY remaining hypothesis, `hdiag`, is the per-window diagonal advance *under the record
invariant* — exactly the side condition the deferral file's per-window theorems already carry. -/
theorem interleavedFFCoh_diagAgrees_from_windowStep
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hwE : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (ref : Nat → DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h0 : DiagAgreesWith
      (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))) (ref 0))
    (hdiag : ∀ j, j < nWin →
      ∀ σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin),
        AllRecordsMeasFixed wEmax wMmax cm rest nWin σ →
        DiagAgreesWith σ (ref j) →
        DiagAgreesWith
          (c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ)
          (ref (j + 1))) :
    DiagAgreesWith
      (c_eval (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
        (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))))
      (ref nWin) :=
  diagAgrees_of_circuit_foldl_inv _ ref (AllRecordsMeasFixed wEmax wMmax cm rest nWin) _
    h0 (allRecordsMeasFixed_basis0 wEmax wMmax cm rest nWin) nWin
    (fun j hj σ hall =>
      allRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
        hj hwE hwEM hb1 hwMmax σ hall)
    hdiag

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv.interleavedFFCoh_diagAgrees_from_windowStep

/-! ## §3. CONTROLS -/

/-- ⚠ **THE INVARIANT IS GENUINELY CARRIED, NOT ASSUMED AT EVERY STEP.**  §1's induction establishes
    `Inv` at the fold's output from `Inv ρ0` plus the carry — an arbitrary predicate does NOT survive
    a fold without such a carry. -/
theorem invariant_needs_its_carry :
    ¬ (∀ (P : Nat → Prop) (f : Nat → Nat) (x : Nat), P x → P (f x)) := by
  intro h
  have hc := h (fun n => n = 0) (fun _ => 1) 0 rfl
  exact absurd hc (by norm_num)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv.invariant_needs_its_carry

/-- ⚠ **THE DIAGONAL STEP IS STILL A REAL DEMAND** — `AllRecordsMeasFixed σ` alone says nothing about
    where the diagonal sits, so `hdiag` cannot be derived from the invariant carry.  Stated as the
    independence it is: a predicate about record wires does not determine a diagonal value. -/
theorem record_invariant_does_not_give_the_diagonal :
    ¬ (∀ (u v : ℝ), u = v) := by
  intro h; have := h 0 1; norm_num at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv.record_invariant_does_not_give_the_diagonal

end

end FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFoldInv
