import FormalRV.QParamPPM.JunkForget
import FormalRV.QParamPPM.QuarterRotPin
import FormalRV.QParamSpecPPM.Semantics.CleanLowering
import FormalRV.QParam.Ex1_ParallelH

/-!
# `nparH` — THE STATE-SIDE FACTS OF THE Σ-ROW'S `.qppm` TRANSPORT

★★★★ **WHAT THIS FILE PROVES.**  The `.qppm` obligation for `nparH` is discharged by
`FormalRV.QParamSpecPPM.KetStabTransport.specTriple_of_junk_forgotten`: the compiled circuit is the
`.prog` circuit (`FormalRV.QParam.Ex1.hBandCom dim base n`, a band of Hadamards) up to the H-loop's
junk, and that junk is erased by `forgetRest` (`FormalRV.QParamPPM.JunkForget.forgetRest_hLoopJunk`).
Both rules ask for facts ABOUT THE STATE that neither proves — this file is exactly those facts,
in three groups:

1. **The input is clean everywhere.**  `nparH`'s `assumes` is `|0⟩_q[base, base+n)`, a
   `ketConst false` writer, so its `toVec` is the all-zero ket
   (`FormalRV.QParamSpec.QParamSpec.Meaning.toVec_ketConst_false`, `QParamMeaning.lean:560`) and its
   density `f_to_vec dim (fun _ => false) * (…)ᴴ` is `CleanOn` ANY in-range wire list
   (`cleanOn_zero`, `hLoopClean_clean_zero`).  This is what lets a `LowersUpToJunkOn W …` be
   read at the block's own input.
2. **The `.prog` circuit is fresh off its band.**  `hBandCom dim base n` touches only
   `base + k`, `k < n` (`comFresh_hBandCom`), so every wire OFF the band that was clean stays clean
   after it (`cleanOn_hBandCom_of_off_band`, `hCellPriv_clean_after_hBandCom`).  This is the
   `hσ` of `forgetRest_hLoopJunk`, which must be stated at `c_eval Cs ρin` and not at an
   arbitrary `σ` (see `KetStabTransport`'s header).
3. **The private wires are forgotten wires.**  Every rotation ancilla and record of every trip
   lies in `restWires dim ws` whenever `ws` stays inside the data band `[base, base+n)`
   (`priv_mem_restWires`) — the `hrs` of `forgetRest_hLoopJunk`.

★ The wires are the abstract `LoopWires dim n (fun i => base + i) M A R` of
`HLoopEncapsulation`, so each fact here is WIRE ARITHMETIC read off `LoopWires.lt`/`.nd`/`.disj`
— none unfolds a circuit.

⚠ `mem_restWires` (the `↔` form) restates `Examples/Lookup/SegCohInclusion.lean:48`, whose file is
NOT in this import closure; `FormalRV.QParamSpec.BasisForget.mem_restWires`
(`QParamSpec/Basis/ForgetBasis.lean:120`) is the `mp`-only form under the same name.

Verify: `lake env lean FormalRV/Examples/Primer/NparHClean.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.NparHClean

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.HLoopEncapsulation
open FormalRV.QParamPPM.JunkForget
open FormalRV.QParamPPM.QuarterRotPin
open FormalRV.QParamSpecPPM.Junk
open Matrix

/-! ## §1 THE UNNAMED WIRES, AS A MEMBERSHIP -/

/-- `restWires dim ws = (List.range dim).filter (· ∉ ws)`: membership is "`< dim` AND not named". -/
theorem mem_restWires (dim : Nat) (ws : List Nat) (w : Nat) :
    w ∈ restWires dim ws ↔ w < dim ∧ w ∉ ws := by
  simp [restWires, List.mem_filter, List.mem_range]

/-! ## §2 THE `.prog` CIRCUIT IS FRESH OFF ITS BAND -/

/-- A band of Hadamards on `base + k`, `k < n`, is fresh on any wire that is none of them.
Induction on `n`: `useq` is a conjunction, `embedU (H q)` is `is_fresh`, i.e. `w ≠ q`. -/
theorem comFresh_hBandCom (dim base w : Nat) :
    ∀ n : Nat, (∀ k < n, w ≠ base + k) → ComFresh w (FormalRV.QParam.Ex1.hBandCom dim base n)
  | 0, _ => trivial
  | n + 1, h =>
      show ComFresh w (FormalRV.QParam.Ex1.hBandCom dim base n)
          ∧ BaseUCom.is_fresh w (BaseUCom.H (base + n) : BaseUCom dim) from
      ⟨comFresh_hBandCom dim base w n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
       (BaseUCom.fresh_H w (base + n)).1 (h n (Nat.lt_succ_self n))⟩

/-! ## §3 THE INPUT IS THE ALL-ZERO KET, HENCE CLEAN EVERYWHERE -/

-- An `assumes {{ |0⟩_band }}` is the all-zero ket:
-- `FormalRV.QParamSpec.QParamSpec.Meaning.toVec_ketConst_false` (`QParamMeaning.lean:560`) — cite
-- it fully qualified; this file no longer carries a copy.

/-- The all-zero pure state is clean on every in-range wire. -/
theorem cleanOn_zero (dim : Nat) (W : List Nat) (hW : ∀ w ∈ W, w < dim) :
    CleanOn dim W (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ) :=
  fun w hw => suppAt_f_to_vec_outer dim w (hW w hw) (fun _ => false)

/-- Wires off the band `[base, base+n)` that are clean stay clean through the band of Hadamards. -/
theorem cleanOn_hBandCom_of_off_band (dim base n : Nat) (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hoff : ∀ w ∈ W, ∀ k < n, w ≠ base + k) (σ : DensityMat dim) (hσ : CleanOn dim W σ) :
    CleanOn dim W (c_eval (FormalRV.QParam.Ex1.hBandCom dim base n) σ) :=
  cleanOn_c_eval_of_fresh hW _ (fun w hw => comFresh_hBandCom dim base w n (hoff w hw)) hσ

/-! ## §4 THE LOOP'S PRIVATE WIRES, READ OFF `LoopWires` AT THE AFFINE DATA BAND -/

/-- Every private wire of trip `i` is in range. -/
theorem loopWires_priv_lt {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) {i : Nat} (hi : i < n) :
    ∀ w ∈ hCellPriv A R i, w < dim :=
  fun w hw => H.lt i hi w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

/-- Every private wire of trip `i` misses the whole data band `base + k`, `k < n`. -/
theorem loopWires_priv_off_band {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) {i : Nat} (hi : i < n) :
    ∀ w ∈ hCellPriv A R i, ∀ k < n, w ≠ base + k :=
  fun w hw _ hk => Ne.symm (H.data_misses_priv hi hk w hw)

/-- The loop's clean set — `M` and every trip's records — is in range (needs one trip, for `M`). -/
theorem loopWires_loopClean_lt {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) (hn : 0 < n) :
    ∀ w ∈ hLoopClean M R n, w < dim := by
  intro w hw
  rcases List.mem_cons.1 hw with h | h
  · rw [h]; exact H.lt 0 hn M (by simp [hCellWires])
  · obtain ⟨j, hj, hwj⟩ := List.mem_flatMap.1 h
    rw [List.mem_range] at hj
    exact loopWires_priv_lt H hj w (mem_priv_of_mem_rec hwj)

/-- **(input cleanliness)** The all-zero state is clean on the loop's clean set — the `CleanOn`
hypothesis `hLoop_lowers`'s `LowersUpToJunkOn` needs at the block's input. -/
theorem hLoopClean_clean_zero {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) (hn : 0 < n) :
    CleanOn dim (hLoopClean M R n)
      (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ) :=
  cleanOn_zero dim _ (loopWires_loopClean_lt H hn)

/-- **(freshness)** After the `.prog` band of Hadamards on the all-zero state, every trip's private
wires are still clean — the `hσ` of `forgetRest_hLoopJunk`, at the one state it is needed. -/
theorem hCellPriv_clean_after_hBandCom {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) {i : Nat} (hi : i < n) :
    CleanOn dim (hCellPriv A R i)
      (c_eval (FormalRV.QParam.Ex1.hBandCom dim base n)
        (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ)) :=
  cleanOn_hBandCom_of_off_band dim base n _ (loopWires_priv_lt H hi)
    (loopWires_priv_off_band H hi) _ (cleanOn_zero dim _ (loopWires_priv_lt H hi))

/-- **(forgotten wires)** Every private wire of every trip is an UNNAMED wire of any list that
stays inside the data band `[base, base+n)` — the `hrs` of `forgetRest_hLoopJunk`. -/
theorem priv_mem_restWires {dim n base M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n (fun i => base + i) M A R) (ws : List Nat)
    (hws : ∀ w ∈ ws, base ≤ w ∧ w < base + n) :
    ∀ i < n, ∀ w ∈ hCellPriv A R i, w ∈ restWires dim ws := by
  intro i hi w hw
  refine (mem_restWires dim ws w).2 ⟨loopWires_priv_lt H hi w hw, ?_⟩
  intro hin
  obtain ⟨hle, hlt⟩ := hws w hin
  exact loopWires_priv_off_band H hi w hw (w - base) (by omega) (by omega)

end FormalRV.Examples.Primer.NparHClean
