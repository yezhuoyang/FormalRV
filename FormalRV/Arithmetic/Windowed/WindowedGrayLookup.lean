import FormalRV.Arithmetic.UnaryLookup.UnaryLookupGrayCode
import FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect

/-!
# Windowed multiplier with the Gray-code QROM read

This module builds the adder-generic windowed multiplier with the lookup slot filled by the
gate-level Gray-code read `grayLookupReadAt` of `UnaryLookupGrayCode` instead of the faithful
per-row read `lookupReadAt` (`grayLookupAddAtOf`, `grayWindowStepOf`, `grayWindowedMulCircuitOf` and
the table-generic `grayWindowedMulCircuitTOf`), on the same layout.
`grayWindowedMulCircuitOf_correct` has the same statement as the faithful
`windowedMulCircuitOf_correct` (for any adder `A` the multiplier leaves `(a·y) mod 2^bits` in the
accumulator), with instances `grayWindowedMulCircuit_correct_cuccaro` and
`grayWindowedMulCircuit_correct_gidney`, and its proof uses the step and fold of
`WindowedCircuitCorrect`. On the resource side `tcount_grayWindowedMulCircuitOf` gives
`numWin · (2·(14·(2^w − 1)) + tcount (A.circuit bits (1+2w)))`, so the Cuccaro Toffoli count
`grayWindowedMulCircuit_toffoli_cuccaro` is `numWin · (4·(2^w − 1) + 2·bits)` against the faithful
`numWin · (4·w·2^w + 2·bits)`, and `tcount_grayWindowedMulCircuitOf_le_faithful` shows it never
costs more. The remaining factor 2 against the papers' `2^w` Toffolis per lookup is the
measurement-based uncompute, which the `Gate` IR cannot express and which lives in
`FormalRV/Shor/MeasUncompute.lean`.

## Cost change and when to use this file

The faithful `windowedMulCircuitOf` re-runs the unary cascade per table row and charges `14·w·2^w`
T per read; Gidney–Ekerå 2021 charge the Gray-code-amortized cost. Here a read costs `14·(2^w − 1)`
T and a window `28·(2^w − 1)` plus the adder (Cuccaro closed form
`tcount_grayWindowedMulCircuit_cuccaro`: `numWin · (28·(2^w − 1) + 14·bits)`), so the factor `w` is
gone. The residual factor 2 comes from the exit Toffolis, which the papers replace by X-basis
measurements and classically controlled Cliffords, outside the pure X/CX/CCX `Gate` IR. Import this
file to audit Gray-code lookup counts and `WindowedCircuit`/`WindowedCircuitCorrect` for the
no-optimization baseline; both expose the same value theorem, so the choice moves only the count.

## Proof reuse

The step, the fold and the value theorem are those of `WindowedCircuitCorrect`, applied to the
Gray-code read through `readsTable_grayLookupReadAt`.
-/

namespace FormalRV.Arithmetic.Windowed

open FormalRV.Shor
open FormalRV.Core FormalRV.Core.Gate FormalRV.Arithmetic

/-! ## §1. The circuit: the windowed multiplier with the Gray-code read in the
lookup slot.  Mirrors `lookupAddAtOf` / `windowStepOf` / `windowedMulOf` /
`windowedMulCircuitOf` (Windowed/WindowedCircuit.lean) with `lookupReadAt`
replaced by `grayLookupReadAt`; layout unchanged. -/

/-- **Gray-code lookup-addition.**  Gidney l.276 read·add·unread with the
    Gray-code/sawtooth QROM read, word register laid out as adder `A`'s addend
    register.  (Mirror of `lookupAddAtOf`.) -/
def grayLookupAddAtOf (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) : Gate :=
  Gate.seq (Gate.seq (grayLookupReadAt w (A.addendIdx q_start) W T)
                     (A.circuit bits q_start))
           (grayLookupReadAt w (A.addendIdx q_start) W T)

/-- **Table-generic Gray-code window step.**  Copy window `j` into the lookup
    address, Gray-code-lookup-add the entry `T v` into adder `A`, then uncopy.
    The per-window table `T` is a free parameter (any `Nat → Nat`); the
    hard-wired multiplier step `grayWindowStepOf` is the
    `T := fun v => a·(2^w)^j·v` instance.  (Mirror of `windowStepOf` with an
    arbitrary table.) -/
def grayWindowStepTOf (A : Adder) (w W : Nat) (T : Nat → Nat)
    (bits q_start yBase j : Nat) : Gate :=
  Gate.seq (Gate.seq (copyWindow w yBase j)
                     (grayLookupAddAtOf A w W T bits q_start))
           (copyWindow w yBase j)

/-- **Table-generic Gray-code windowed loop**, a fold of table-generic Gray
    window-steps with a per-window table family `Tfam : Nat → Nat → Nat`
    (`Tfam j` = the table for window `j`).  (Mirror of `windowedMulOf`.) -/
def grayWindowedMulTOf (A : Adder) (w W : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun g j => Gate.seq g (grayWindowStepTOf A w W (Tfam j) bits q_start yBase j)) Gate.I

/-- **The full table-generic Gray-code windowed-loop circuit over an arbitrary
    adder `A`.**  Same standard layout as `grayWindowedMulCircuitOf`: ctrl=0;
    address bits `1,3,…,2w−1`; AND-ancillas `2,4,…,2w`; the adder region at
    `q_start = 1+2w`; the y-register at `yBase = q_start + A.span bits`.
    (Mirror of `windowedMulCircuitOf` with an arbitrary table family.) -/
def grayWindowedMulCircuitTOf (A : Adder) (w bits : Nat) (Tfam : Nat → Nat → Nat)
    (numWin : Nat) : Gate :=
  grayWindowedMulTOf A w bits Tfam bits (1 + 2 * w) (1 + 2 * w + A.span bits) numWin

/-- **Gray-code window step.**  Copy window `j` into the lookup address,
    Gray-code-lookup-add the entry `T_j[v] = a·(2^w)^j·v` into adder `A`, then
    uncopy.  (Mirror of `windowStepOf`.)  The `T := fun v => a·(2^w)^j·v`
    instance of the table-generic `grayWindowStepTOf` (defeq). -/
def grayWindowStepOf (A : Adder) (w W a : Nat) (bits q_start yBase j : Nat) : Gate :=
  grayWindowStepTOf A w W (fun v => a * (2 ^ w) ^ j * v) bits q_start yBase j

/-- **Gray-code windowed multiplier**, a fold of Gray-code window-steps over
    adder `A`.  (Mirror of `windowedMulOf`.)  The
    `Tfam j := fun v => a·(2^w)^j·v` instance of `grayWindowedMulTOf` (defeq). -/
def grayWindowedMulOf (A : Adder) (w W a : Nat) (bits q_start yBase numWin : Nat) : Gate :=
  grayWindowedMulTOf A w W (fun j v => a * (2 ^ w) ^ j * v) bits q_start yBase numWin

/-- **The full Gray-code windowed-multiplier circuit over an arbitrary adder
    `A`.**  Same layout as the faithful `windowedMulCircuitOf`: ctrl=0; address
    bits `1,3,…,2w−1`; AND-ancillas `2,4,…,2w`; the adder region at
    `q_start = 1+2w`; the `y`-register at `yBase = q_start + A.span bits`.
    The `Tfam j := fun v => a·(2^w)^j·v` instance of `grayWindowedMulCircuitTOf`
    (defeq). -/
def grayWindowedMulCircuitOf (A : Adder) (w bits a numWin : Nat) : Gate :=
  grayWindowedMulCircuitTOf A w bits (fun j v => a * (2 ^ w) ^ j * v) numWin

/-! ## §2. The Gray-code window step preserves the invariant.

`StepInv` is a predicate on states and `stepInv_of_readsTable` holds for every gate that reads the
table, so the step, the fold and the value theorem need only the two facts of
`readsTable_grayLookupReadAt`. -/

/-- The Gray-code read `grayLookupReadAt` reads its table onto the addend register. -/
theorem readsTable_grayLookupReadAt (A : Adder) (w bits : Nat) (T : Nat → Nat) (hw : 0 < w) :
    ReadsTable w bits T (A.addendIdx (1 + 2 * w))
      (grayLookupReadAt w (A.addendIdx (1 + 2 * w)) bits T) where
  word g v hv hctrl haddr hand :=
    grayLookupReadAt_selects_word w bits T _ g v hw hv hctrl haddr hand (addendIdx_high A w bits)
      fun k l _ _ h ↦ A.addendIdx_inj (1 + 2 * w) k l h
  frame g p hp := grayLookupReadAt_frame w bits T _ g (addendIdx_high A w bits) p hp

/-- One table-generic Gray-code window step preserves `StepInv` and adds `T (windowⱼ(y))`. -/
theorem grayStepInv_stepT (A : Adder) (w bits : Nat) (T : Nat → Nat) (numWin y : Nat)
    (hw : 0 < w)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : StepInv A w bits numWin y s g) :
    StepInv A w bits numWin y (s + T (WindowedArith.window w y j))
      (Gate.applyNat
        (grayWindowStepTOf A w bits T bits (1 + 2 * w) (1 + 2 * w + A.span bits) j)
        g) :=
  stepInv_of_readsTable A w bits T numWin y (readsTable_grayLookupReadAt A w bits T hw) j hj s g hg

/-- One Gray-code step of the multiplier by `a` preserves `StepInv`: the table `v ↦ a·(2^w)^j·v` in
`grayStepInv_stepT`. -/
theorem grayStepInv_step (A : Adder) (w bits a numWin y : Nat) (hw : 0 < w)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : StepInv A w bits numWin y s g) :
    StepInv A w bits numWin y (s + a * (2 ^ w) ^ j * WindowedArith.window w y j)
      (Gate.applyNat
        (grayWindowStepOf A w bits a bits (1 + 2 * w) (1 + 2 * w + A.span bits) j)
        g) :=
  grayStepInv_stepT A w bits (fun v => a * (2 ^ w) ^ j * v) numWin y hw j hj s g hg

/-! ## §3. The fold and the headline value theorem. -/

/-- The first `n ≤ numWin` table-generic Gray-code steps reach the partial sum
`Σ_{k<n} Tfam k (windowₖ(y))`. -/
theorem grayStepInv_foldT (A : Adder) (w bits : Nat) (Tfam : Nat → Nat → Nat)
    (numWin y : Nat) (hw : 0 < w)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    ∀ n, n ≤ numWin →
      StepInv A w bits numWin y
        (Finset.sum (Finset.range n)
          (fun k => Tfam k (WindowedArith.window w y k)))
        (Gate.applyNat
          (grayWindowedMulTOf A w bits Tfam bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
          (mulInputOf A w bits numWin y)) := fun n hn ↦ by
  have h := stepInv_foldl A w bits numWin y _ _
    (fun j hj s g hg ↦ grayStepInv_stepT A w bits (Tfam j) numWin y hw j hj s g hg)
    (stepInv_init A w bits numWin y hclean) n hn
  rw [Nat.zero_add] at h
  exact h

/-- The first `n ≤ numWin` Gray-code steps of the multiplier by `a` reach
`Σ_{k<n} a·(2^w)^k·windowₖ(y)`. -/
theorem grayStepInv_fold (A : Adder) (w bits a numWin y : Nat) (hw : 0 < w)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    ∀ n, n ≤ numWin →
      StepInv A w bits numWin y
        (∑ k ∈ Finset.range n, a * (2 ^ w) ^ k * WindowedArith.window w y k)
        (Gate.applyNat
          (grayWindowedMulOf A w bits a bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
          (mulInputOf A w bits numWin y)) :=
  grayStepInv_foldT A w bits (fun k v => a * (2 ^ w) ^ k * v) numWin y hw hclean

/-- The Gray-code windowed multiplier over any adder `A`, run on `mulInputOf A w bits numWin y` with
`0 < w`, `y < 2^(w·numWin)` and a clean adder ancilla block, leaves `(a·y) mod 2^bits` in the
accumulator: the statement of `windowedMulCircuitOf_correct` for the cheaper read. -/
theorem grayWindowedMulCircuitOf_correct (A : Adder) (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin))
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    decodeAccOf A (Gate.applyNat (grayWindowedMulCircuitOf A w bits a numWin)
        (mulInputOf A w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  decodeAccOf_of_stepInv A w bits a numWin y hy
    (grayStepInv_fold A w bits a numWin y hw hclean numWin le_rfl)

/-- The Gray-code multiplier over the Cuccaro adder leaves `(a·y) mod 2^bits` in the accumulator. -/
theorem grayWindowedMulCircuit_correct_cuccaro (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin)) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (grayWindowedMulCircuitOf cuccaroAdder w bits a numWin)
          (mulInputOf cuccaroAdder w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  grayWindowedMulCircuitOf_correct cuccaroAdder w bits a numWin y hw hy
    (ancClean_mulInputOf_cuccaro w bits numWin y)

/-- The Gray-code multiplier over the Gidney adder leaves `(a·y) mod 2^bits` in the accumulator. -/
theorem grayWindowedMulCircuit_correct_gidney (w bits a numWin y : Nat)
    (hw : 0 < w) (hy : y < 2 ^ (w * numWin)) :
    decodeAccOf gidneyAdder
        (Gate.applyNat (grayWindowedMulCircuitOf gidneyAdder w bits a numWin)
          (mulInputOf gidneyAdder w bits numWin y)) (1 + 2 * w) bits
      = (a * y) % 2 ^ bits :=
  grayWindowedMulCircuitOf_correct gidneyAdder w bits a numWin y hw hy
    (ancClean_mulInputOf_gidney w bits numWin y)

/-! ## §4. Resource counts: the factor `w` is gone. -/

/-- **Gray-code lookup-add T-count.**  Two Gray-code table reads plus one
    adder application: `2·(14·(2^w − 1)) + tcount (A.circuit bits q_start)`
    (vs the faithful `2·(14·w·2^w) + adder`, `tcount_lookupAddAtOf`). -/
theorem tcount_grayLookupAddAtOf (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) :
    tcount (grayLookupAddAtOf A w W T bits q_start)
      = 2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits q_start) := by
  simp only [grayLookupAddAtOf, tcount, tcount_grayLookupReadAt]
  ring

/-- **Table-generic Gray-code window-step T-count.**  The window copy/uncopy
    are Toffoli-free, so the cost is exactly the per-step lookup-add cost —
    independent of the table `T` (it only changes which word-CNOTs fire at the
    T-free leaves).  `tcount_grayWindowStepOf` is the
    `T := fun v => a·(2^w)^j·v` instance. -/
theorem tcount_grayWindowStepTOf (A : Adder) (w W : Nat) (T : Nat → Nat)
    (bits q_start yBase j : Nat) :
    tcount (grayWindowStepTOf A w W T bits q_start yBase j)
      = 2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits q_start) := by
  simp only [grayWindowStepTOf, tcount, tcount_copyWindow, tcount_grayLookupAddAtOf]
  ring

/-- **Table-generic Gray-code windowed-loop T-count.**  `numWin` steps, each
    with `Tfam`-independent cost.  `tcount_grayWindowedMulOf` is the
    `Tfam j := fun v => a·(2^w)^j·v` instance. -/
theorem tcount_grayWindowedMulTOf (A : Adder) (w W : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase numWin : Nat) :
    tcount (grayWindowedMulTOf A w W Tfam bits q_start yBase numWin)
      = numWin * (2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits q_start)) := by
  rw [grayWindowedMulTOf, tcount_foldl_seq_const
        (fun j => grayWindowStepTOf A w W (Tfam j) bits q_start yBase j) _
        (fun j => tcount_grayWindowStepTOf A w W (Tfam j) bits q_start yBase j)]
  simp [tcount, List.length_range]

/-- **Gray-code window-step T-count.**  The window copy/uncopy are
    Toffoli-free, so the cost is exactly the per-step lookup-add cost.
    The `T := fun v => a·(2^w)^j·v` instance of `tcount_grayWindowStepTOf`. -/
theorem tcount_grayWindowStepOf (A : Adder) (w W a bits q_start yBase j : Nat) :
    tcount (grayWindowStepOf A w W a bits q_start yBase j)
      = 2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits q_start) :=
  tcount_grayWindowStepTOf A w W (fun v => a * (2 ^ w) ^ j * v) bits q_start yBase j

/-- **Gray-code windowed-multiplier T-count.**  `numWin` identical steps.
    The `Tfam j := fun v => a·(2^w)^j·v` instance of `tcount_grayWindowedMulTOf`. -/
theorem tcount_grayWindowedMulOf (A : Adder) (w W a bits q_start yBase numWin : Nat) :
    tcount (grayWindowedMulOf A w W a bits q_start yBase numWin)
      = numWin * (2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits q_start)) :=
  tcount_grayWindowedMulTOf A w W (fun j v => a * (2 ^ w) ^ j * v) bits q_start yBase numWin

/-- **Resource headline — generic closed-form T-count of the Gray-code
    windowed multiplier.**  Per window: two `14·(2^w − 1)`-T Gray-code reads
    plus the adder at base `1+2w`.  Versus the faithful
    `tcount_windowedMulCircuitOf` = `numWin·(28·w·2^w + adder)`: the factor
    `w` in the lookup term is gone. -/
theorem tcount_grayWindowedMulCircuitOf (A : Adder) (w bits a numWin : Nat) :
    tcount (grayWindowedMulCircuitOf A w bits a numWin)
      = numWin * (2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits (1 + 2 * w))) := by
  rw [grayWindowedMulCircuitOf, grayWindowedMulCircuitTOf, tcount_grayWindowedMulTOf]

/-- **Cuccaro closed form**: `numWin · (28·(2^w − 1) + 14·bits)` T
    (vs the faithful `numWin · (28·w·2^w + 14·bits)`,
    `tcount_windowedMulCircuit`). -/
theorem tcount_grayWindowedMulCircuit_cuccaro (w bits a numWin : Nat) :
    tcount (grayWindowedMulCircuitOf cuccaroAdder w bits a numWin)
      = numWin * (28 * (2 ^ w - 1) + 14 * bits) := by
  rw [tcount_grayWindowedMulCircuitOf]
  show numWin * (2 * (14 * (2 ^ w - 1))
        + tcount (cuccaro_n_bit_adder_full bits (1 + 2 * w))) = _
  rw [tcount_cuccaro_n_bit_adder_full]
  ring

/-- **Cuccaro Toffoli count**: `numWin · (4·(2^w − 1) + 2·bits)` — versus the
    faithful `numWin · (4·w·2^w + 2·bits)` (`windowedMulCircuit_toffoli`):
    the factor `w` on the lookup term is gone; the remaining ×2 against the
    papers' `2^w` per lookup is the measurement-uncompute leg (module
    docstring). -/
theorem grayWindowedMulCircuit_toffoli_cuccaro (w bits a numWin : Nat) :
    toffoliCount (grayWindowedMulCircuitOf cuccaroAdder w bits a numWin)
      = numWin * (4 * (2 ^ w - 1) + 2 * bits) := by
  rw [toffoliCount, tcount_grayWindowedMulCircuit_cuccaro,
      show numWin * (28 * (2 ^ w - 1) + 14 * bits)
            = numWin * (4 * (2 ^ w - 1) + 2 * bits) * 7 from by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **Audit bridge**: for any adder and any `0 < w`, the Gray-code windowed
    multiplier never costs more T than the faithful one
    (`28·(2^w − 1) ≤ 28·2^w ≤ 28·w·2^w` per window, adder term identical). -/
theorem tcount_grayWindowedMulCircuitOf_le_faithful
    (A : Adder) (w bits a numWin : Nat) (hw : 0 < w) :
    tcount (grayWindowedMulCircuitOf A w bits a numWin)
      ≤ tcount (windowedMulCircuitOf A w bits a numWin) := by
  rw [tcount_grayWindowedMulCircuitOf, tcount_windowedMulCircuitOf]
  refine Nat.mul_le_mul_left numWin (Nat.add_le_add_right ?_ _)
  calc 2 * (14 * (2 ^ w - 1)) = 28 * (2 ^ w - 1) := by ring
    _ ≤ 28 * 2 ^ w := Nat.mul_le_mul_left 28 (Nat.sub_le _ _)
    _ ≤ 28 * (w * 2 ^ w) := Nat.mul_le_mul_left 28 (Nat.le_mul_of_pos_left _ hw)
    _ = 28 * w * 2 ^ w := by ring

end FormalRV.Arithmetic.Windowed
