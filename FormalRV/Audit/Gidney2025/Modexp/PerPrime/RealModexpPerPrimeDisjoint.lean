/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- DISCHARGING the F4 frame of the per-prime body
  STRUCTURALLY, on a concrete DISJOINT register layout matching the source's actual
  allocation model.

  ## Why this is the FAITHFUL layout (established first-hand from Gidney's shipped
     `facto` source + reference simulator)

  Gidney's `alloc_quint` (_qpu.py:396) gives EVERY register its OWN buffer (offset 0,
  unique alloc_id): registers are DISJOINT allocations, there is NO global wire array
  (numeric: 264 allocs -> 264 distinct buffers).  In particular Q_result (the coset
  accumulator), Q_residue, Q_helper and Q_dlog are DISTINCT registers.

  CRUCIALLY, Gidney's Q_residue is NOT loop3's compute/exponent scratch.  loop3
  (_detailed_example_code.py:177) allocates a FRESH local result register, ping-pong-
  swaps it with its Q_helper scratch (L204), DELETES Q_helper (L209), and RETURNS its
  result register as Q_residue (L210).  So loop3's OUTPUT residue lives in a SEPARATE
  register, disjoint from loop3's compute block.

  loop4 then reads Q_residue READ-ONLY as a QROM lookup ADDRESS
  (`Q_k=Q_residue[j*w4:][:w4]; Q_acc -= table4[Q_k]`, L234-239) and WRITES only Q_acc
  (plus fresh transient scratch).  Numeric: after loop4, Q_dlog preserved, Q_residue
  preserved, only Q_acc changed; `verify_clean_finish` passes.

  => F4 (loop4 preserves loop3's registers) holds NATURALLY by DISJOINTNESS in Gidney.
  Our earlier "F4 unsatisfiable in-place" was an ARTIFACT of two Lean choices:
  (a) the contiguous loop4 forced its scratch BELOW the residue, and (b) we identified
  `residBase` as a LOW slice inside loop3's contiguous compute block.  The real
  requirement is only that loop3's residue sit in a SEPARATE register disjoint from
  loop4's footprint.

  ## THE FAITHFUL FIX (this file)

  We MATERIALIZE loop3's separate returned Q_residue via a count-neutral CX copy-up
  `copyResidueUp`: it copies loop3's residue windows from its LOW y-register
  (`yBase = 1 + 2*(w3+w3) + (2*bits3+1)`, inside loop3's block `< dimRev`) into a
  SEPARATE HIGH register `Q_residue` at base `qResBase >= dimRev` (above loop4's whole
  footprint), all its writes `>= dimRev`.  loop4 then reads Q_residue THERE
  (`residBase := qResBase`), with its accumulator + scratch + flag placed in the
  disjoint band `[dimRev, qResBase)`, all wires `>= dimRev`.

  With loop4's ENTIRE footprint `>= dimRev`, the F4 frame -- loop4 preserves every
  wire `< dimRev` (loop3's whole block, its y-register, and the shared Q_dlog) -- is
  DISCHARGED STRUCTURALLY from loop4's own wire bounds (the new
  `rowLoop4Contig_frame_low`), NOT assumed.

  FAITHFULNESS NOTE: the copy-up is a count-neutral CX that materializes loop3's
  residue in a separate register -- exactly the separate returned Q_residue that
  Gidney allocates.  It is scaffolding for OUR monolithic (contiguous) loop3, so we
  claim VALUE-FAITHFUL disjoint realization, NOT byte-identity to Gidney's structure.
  (The byte-identical alternative -- parameterizing loop3's OUTPUT residue base as
  external, like `RealModexpLoop3EBase` parameterized the INPUT `eBase` -- is a full
  re-thread; we prefer composing the PROVEN loop objects unchanged.)

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeBody

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Shor.WindowedComposedAt (applyNat_seqAll_range_succ)
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge** (a copy of the private helper
    in `RealModexpPerPrimeBody`; purely structural, kept local). -/
private theorem gate_boundedBy_of_wellTyped (dim : Nat) :
    ∀ (gg : Gate), Gate.WellTyped dim gg →
      FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dim gg := by
  intro gg
  induction gg with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-============================================================================
  PART 1 -- THE MISSING FRAME: loop4 frames every wire BELOW its footprint.

  loop4's ONE window step `contigLookupSubStep` is
    `contigWindowAddStep (complTable ...) ; contigReduceGate`.
  Both sub-gates frame every wire `q < flagPos <= accBase`:
    * `contigWindowAddStep_frame_low` frames `q < accBase` (dlogBase := accBase);
    * `contigReduceGate_frame` frames `q` when `q != flagPos` and `q < accBase`.
  Folding over windows with the generic `gate_seq_fold_frame`-shape induction gives the
  whole-row frame.
============================================================================-/

/-- **ONE loop4 window step frames every wire `q < flagPos`** (below the flag, hence
    below `Q_result` and every scratch/residue wire).  The add-substep frames `q <
    accBase` (`contigWindowAddStep_frame_low`); the reduce frames `q != flagPos` with
    `q < accBase` (`contigReduceGate_frame`).  Requires only the layout bounds
    `flagPos < accBase` and `accBase + (n+1) <= addBase`. -/
theorem contigLookupSubStep_frame_low
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (f : Nat → Bool)
    (hL : Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (q : Nat) (hq : q < flagPos) :
    EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos T trunc j) f q
      = f q := by
  obtain ⟨hBL, hflag_lo, hflag_ne0, htrunc_pos, htrunc_band⟩ := hL
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  -- peel the step: add-substep then reduce
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j) f with hg1
  have hstepeq : EGate.applyNat
        (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos T trunc j) f q
      = EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) g1 q := by
    rw [hg1]; rfl
  rw [hstepeq]
  -- reduce frames q (q != flagPos since q < flagPos; q < accBase)
  rw [contigReduceGate_frame accBase addBase flagPos n trunc g1 hgap' hflag_lo q
        (by omega) (Or.inl (by omega))]
  -- add-substep frames q (q < accBase = dlogBase)
  rw [hg1]
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  exact contigWindowAddStep_frame_low w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j f hBLrec q (by omega)

/-- **THE WHOLE `rowLoop4Contig` fold frames every wire `q < flagPos`.**  Induct on
    `numWin4` via `applyNat_seqAll_range_succ`, applying `contigLookupSubStep_frame_low`
    at each window.  This is the STRUCTURAL fact that discharges F4: when loop4's flag
    (its lowest footprint wire) sits at/above `dimRev`, loop4 is the IDENTITY on every
    wire `< dimRev`. -/
theorem rowLoop4Contig_frame_low
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) (f : Nat → Bool)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (q : Nat) (hq : q < flagPos) :
    EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
        Tfam trunc numWin4) f q = f q := by
  induction numWin4 with
  | zero => rfl
  | succ m ih =>
    unfold rowLoop4Contig at ih ⊢
    rw [applyNat_seqAll_range_succ
          (fun j => contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
            (Tfam j) trunc j) m f]
    rw [contigLookupSubStep_frame_low w4 n accBase addBase ancBase addrBase residBase flagPos
          (Tfam m) trunc m _ (hL m) q hq]
    exact ih

/-============================================================================
  PART 2 -- THE F4-DISCHARGED ACCUMULATE-AND-CLEAN CORE (disjoint layout).

  We reuse `loop34_unloop3_core` VERBATIM but supply its `hLoop4FramesLoop3` (F4)
  hypothesis by a PROVEN term instead of assuming it, on a layout where loop4's flag
  (its lowest footprint wire) sits at/above `dimRev`:

    (DISJOINT)  `bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase <= flagPos4`

  Then loop4's whole footprint is `>= dimRev`, so `rowLoop4Contig_frame_low` shows
  loop4 is the IDENTITY on every wire `< dimRev` -- F4 DISCHARGED.  The residue that
  loop4 reads sits at `residBase4 = qResBase`, which the layout forces `> flagPos4 >=
  dimRev` (a SEPARATE HIGH register, disjoint from loop3's whole block) -- exactly
  Gidney's separate returned Q_residue.
============================================================================-/

/-- **[F4 DISCHARGED] -- the accumulate-and-clean core on the DISJOINT layout.**  Same
    statement as `loop34_unloop3_core`, but the F4 frame hypothesis is REPLACED by the
    single layout inequality `hDisjoint : dimRev <= flagPos4` (loop4's flag, hence its
    whole footprint incl. the residue register `residBase4`, sits at/above `dimRev`).
    F4 is then a PROVEN fact (`rowLoop4Contig_frame_low`), not an assumption. -/
theorem loop34_unloop3_disjoint
    (w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase : Nat)
    (w4 n accBase addBase ancBase addrBase residBase4 flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (y S x0 : Nat) (g g3 : Nat → Bool)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits3) (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p)
    (hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 g)
    (hg3eq : g3 = EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g)
    (hw4 : 0 < w4)
    -- loop4 reads the residue at `residBase4` (a SEPARATE HIGH register):
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase4 flagPos4 trunc j)
    (hInv4 : Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase4 flagPos4 trunc y x0 g3)
    -- Q_result at/above dimRev (so unloop3 frames it):
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    -- THE DISJOINTNESS: loop4's flag (its lowest footprint wire) at/above dimRev:
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4) :
    -- (VAL): Q_result decodes to the coset accumulation, PRESERVED by unloop3
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase4
            flagPos4 Tf trunc numWin4) g3))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (CLEAN): loop3's whole block (< dimRev) restored to the pre-loop3 clean state g
    ∧ ∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase4
            flagPos4 Tf trunc numWin4) g3) q = g q := by
  -- shorthand
  set dimR := bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase with hdimR
  set L4 := rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase4
              flagPos4 Tf trunc numWin4 with hL4def
  set U3 := unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase with hU3def
  -- F4 is now a THEOREM: loop4 frames every wire `< dimRev <= flagPos4`.
  have hF4 : ∀ q, q < dimR → EGate.applyNat L4 g3 q = g3 q := by
    intro q hq
    rw [hL4def]
    exact rowLoop4Contig_frame_low w4 n accBase addBase ancBase addrBase residBase4 flagPos4
      Tf trunc numWin4 g3 hL4 q (by omega)
  -- (0) unloop3 is WellTyped at dimRev = dimR, hence boundedBy dimR
  have hU3wt : Gate.WellTyped dimR U3 := by
    rw [hU3def, hdimR]
    exact unloop3Contig_wellTyped w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU3bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dimR U3 :=
    gate_boundedBy_of_wellTyped _ U3 hU3wt
  -- (1) loop4's coset accumulation on g3
  have hcoset := rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase residBase4 flagPos4
    Tf trunc y numWin4 hw4 hL4 x0 g3 hInv4
  set L4g3 := EGate.applyNat L4 g3 with hL4g3
  have hval4 : decodeReg (fun i => accBase + i) (n + 1) L4g3
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc := by
    rw [hL4g3, hL4def]; exact hcoset.1
  -- (2) unloop3 (loop4 g3) q = g q on wires < dimR
  have hrestore3 : ∀ q, q < dimR → Gate.applyNat U3 L4g3 q = g q := by
    intro q hq
    have hU3g3 : Gate.applyNat U3 g3 = g := by
      rw [hU3def, hg3eq]
      exact loop3_unloop3_residue_restored w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
        hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB g hgi
    have hswap : Gate.applyNat U3 L4g3 q = Gate.applyNat U3 g3 q := by
      refine FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt dimR U3 hU3bd L4g3 g3 ?_ q hq
      intro q' hq'
      rw [hL4g3]; exact hF4 q' hq'
    rw [hswap, hU3g3]
  -- (3) unloop3 frames Q_result (wires >= dimR <= accBase)
  have hframe4 : ∀ q, accBase ≤ q → Gate.applyNat U3 L4g3 q = L4g3 q := by
    intro q hq
    exact applyNat_frame U3 dimR hU3wt L4g3 q (by omega)
  refine ⟨?_, hrestore3⟩
  rw [decodeReg_ext (fun i => accBase + i) (n + 1)
        (Gate.applyNat U3 L4g3) L4g3 (fun i _ => hframe4 (accBase + i) (by omega))]
  exact hval4

/-============================================================================
  PART 3 -- `copyResidueUp`: MATERIALIZE loop3's residue in a SEPARATE HIGH register.

  loop3 leaves its residue `y` in its LOW y-register at `srcBase = 1 + 2*(w3+w3) +
  (2*bits3+1)` (inside loop3's block, `< dimRev`).  `copyResidueUp` copies the whole
  `W = numWin4 * w4`-bit window into a SEPARATE HIGH register at `qResBase` via a
  count-neutral CX cascade (reusing the proven `copyWindowTo` with `j = 0`, width `W`,
  target `fun k => qResBase + k`).  It:
    (a) LOADS the residue at `qResBase` (so loop4 can read it there), on a clean target;
    (b) FRAMES every wire `< qResBase` (its only writes are the high target wires),
        in particular every wire `< dimRev` -- loop3's whole block is UNTOUCHED.
  This materializes Gidney's separate returned Q_residue for our monolithic loop3.
============================================================================-/

/-- **`copyResidueUp`** -- copy the `W`-bit residue register from low `srcBase` up to a
    separate high register at `qResBase`, a CX cascade (`copyWindowTo` with `j = 0`).
    T-count 0 (all CX).  Self-inverse (re-applying uncopies), so it can be undone after
    loop4 to clear the scratch Q_residue. -/
def copyResidueUp (W srcBase qResBase : Nat) : Gate :=
  copyWindowTo W srcBase 0 (fun k => qResBase + k)

/-- `copyResidueUp` frames every wire `p` that is not a high target `qResBase + k`
    (`k < W`) -- in particular every `p < qResBase`.  No disjointness hypothesis. -/
theorem copyResidueUp_frame (W srcBase qResBase : Nat) (f : Nat → Bool)
    (p : Nat) (hp : p < qResBase) :
    Gate.applyNat (copyResidueUp W srcBase qResBase) f p = f p := by
  unfold copyResidueUp
  exact copyWindowTo_frame W srcBase 0 (fun k => qResBase + k) f p (fun i _ => by simp only; omega)

/-- `copyResidueUp` LOADS the residue: on a clean high target (`f (qResBase + k) =
    false`), with the source register `[srcBase, srcBase+W)` disjoint from the target
    `[qResBase, qResBase+W)`, target wire `k` ends as the source bit `f (srcBase + k)`. -/
theorem copyResidueUp_loads (W srcBase qResBase : Nat) (f : Nat → Bool)
    (hdisj : srcBase + W ≤ qResBase)
    (hclean : ∀ k, k < W → f (qResBase + k) = false)
    (k : Nat) (hk : k < W) :
    Gate.applyNat (copyResidueUp W srcBase qResBase) f (qResBase + k) = f (srcBase + k) := by
  unfold copyResidueUp
  have hload := copyWindowTo_loads W srcBase 0 (fun k => qResBase + k) f
    (fun i k' _ _ hik => by simp only; omega)
    (fun i k' hi hk' => by simp only; omega)
    (fun i hi => hclean i hi) k hk
  simpa using hload

/-- `copyResidueUp` frames every wire `p >= qResBase + W` (above the target region). -/
theorem copyResidueUp_frame_high (W srcBase qResBase : Nat) (f : Nat → Bool)
    (p : Nat) (hp : qResBase + W ≤ p) :
    Gate.applyNat (copyResidueUp W srcBase qResBase) f p = f p := by
  unfold copyResidueUp
  exact copyWindowTo_frame W srcBase 0 (fun k => qResBase + k) f p (fun i hi => by simp only; omega)

/-- `copyResidueUp` load at target `qResBase + (j*w4 + i)` in terms of the low window
    source `srcBase + j*w4 + i` (specializing `copyResidueUp_loads` at `k := j*w4 + i`). -/
theorem copyResidueUp_load_window (W srcBase qResBase : Nat) (f : Nat → Bool)
    (hdisj : srcBase + W ≤ qResBase)
    (hclean : ∀ k, k < W → f (qResBase + k) = false)
    (j i w4 : Nat) (hi : i < w4) (hidx : j * w4 + i < W) :
    Gate.applyNat (copyResidueUp W srcBase qResBase) f (qResBase + j * w4 + i)
      = f (srcBase + j * w4 + i) := by
  have h := copyResidueUp_loads W srcBase qResBase f hdisj hclean (j * w4 + i) hidx
  rw [show qResBase + j * w4 + i = qResBase + (j * w4 + i) by omega,
      show srcBase + j * w4 + i = srcBase + (j * w4 + i) by omega]
  exact h

/-- **`copyResidueUp` RECONSTRUCTS loop4's input invariant at the HIGH register.**
    Given a state `g3` (loop3's output) that:
      * is clean in loop4's scratch band (`ctrl` wire `0` set, ancilla / addend / carry /
        address / flag all clean, at their in-band positions);
      * decodes `Q_result` (at `accBase`) to `x0 < trunc`;
      * holds the residue `y` in the LOW source register (`g3 (srcBase + j*w4 + i) =
        (window w4 y j).testBit i`);
      * is clean at the HIGH target `qResBase + k` (`k < numWin4*w4`);
    and a layout where the whole loop4 footprint is disjoint from the high target
    (`residBase4 = qResBase`, target above the low source), `copyResidueUp` lands a
    state satisfying `Loop4WindowInv ... residBase4=qResBase ... y x0`.  The scratch /
    accumulator wires (all `< qResBase`) are FRAMED by `copyResidueUp`; the residue is
    LOADED at `qResBase`. -/
theorem copyResidueUp_reconstructs_windowInv
    (w4 n accBase addBase ancBase addrBase srcBase qResBase flagPos : Nat)
    (trunc numWin4 : Nat) (y x0 : Nat) (g3 : Nat → Bool)
    -- the whole loop4 footprint sits BELOW the high target qResBase:
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase + (n + 1) < qResBase)
    (haddr_lt : addrBase + w4 ≤ qResBase) (hanc_lt : ancBase + w4 ≤ qResBase)
    (hflag_lt : flagPos < qResBase)
    -- the low source register sits below the high target (disjoint copy):
    (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    -- g3 is clean in loop4's scratch band + has ctrl set + Q_result = x0 + residue y low:
    (hctrl : g3 0 = true) (hx0lt : x0 < trunc)
    (hanc : ∀ i, i < w4 → g3 (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → g3 (addBase + i) = false)
    (hcarry : g3 (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → g3 (addrBase + i) = false)
    (hflag : g3 flagPos = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) g3 = x0)
    -- the whole high residue region is clean before the copy (loop3 never touches it):
    (hqclean : ∀ k, g3 (qResBase + k) = false)
    -- the residue value `y` fits in the `numWin4*w4`-bit copied window:
    (hy_lt : y < 2 ^ (numWin4 * w4))
    -- and the low source pins `y`'s bits over the copied window (j < numWin4):
    (hylow : ∀ j i, i < w4 → j < numWin4 → g3 (srcBase + j * w4 + i) = (window w4 y j).testBit i)
    (hw4 : 0 < w4) :
    Loop4WindowInv w4 n accBase addBase ancBase addrBase qResBase flagPos trunc y x0
      (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3) := by
  set W := numWin4 * w4 with hW
  set cp := copyResidueUp W srcBase qResBase with hcp
  -- copyResidueUp frames every wire < qResBase (its writes are the high targets only)
  have hfr : ∀ p, p < qResBase → Gate.applyNat cp g3 p = g3 p := fun p hp => by
    rw [hcp]; exact copyResidueUp_frame W srcBase qResBase g3 p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hx0lt, ?_⟩
  · -- ctrl wire 0 (< qResBase): framed
    rw [hfr 0 (by omega)]; exact hctrl
  · -- ancilla: framed (< qResBase)
    intro i hi; rw [hfr _ (by omega)]; exact hanc i hi
  · -- addend: framed
    intro i hi; rw [hfr _ (by omega)]; exact haddend i hi
  · -- carry: framed
    rw [hfr _ (by omega)]; exact hcarry
  · -- address: framed
    intro i hi; rw [hfr _ (by omega)]; exact haddr i hi
  · -- flag: framed
    rw [hfr _ (by omega)]; exact hflag
  · -- Q_result decodes to x0 (all accBase-wires < qResBase, framed)
    rw [← hx0dec]
    exact decodeReg_ext (fun i => accBase + i) (n + 1) _ _ (fun i _ => hfr (accBase + i) (by omega))
  · -- residue: loaded at qResBase from the low source (window j < numWin4), else clean
    intro j i hi
    -- (window w4 y j).testBit i = y.testBit (j*w4 + i)
    have hwbit : (window w4 y j).testBit i = y.testBit (j * w4 + i) := by
      unfold window
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp only [hi, decide_true, Bool.true_and, Nat.add_comm i (j * w4)]
    by_cases hj : j < numWin4
    · -- inside the copied window: loads land the source bit = (window w4 y j).testBit i
      have hidx : j * w4 + i < W := by
        rw [hW]
        have h1 : (j + 1) * w4 ≤ numWin4 * w4 := Nat.mul_le_mul_right w4 (by omega)
        have h2 : (j + 1) * w4 = j * w4 + w4 := by ring
        omega
      rw [hcp, copyResidueUp_load_window W srcBase qResBase g3 hsrc_lt
            (fun k _ => hqclean k) j i w4 hi hidx]
      exact hylow j i hi hj
    · -- outside the copied window: the target wire is high (framed = clean g3),
      -- and (window w4 y j).testBit i = false since y < 2^W and j*w4+i >= W
      have hge : W ≤ j * w4 + i := by
        have h1 : numWin4 * w4 ≤ j * w4 := Nat.mul_le_mul_right w4 (by omega)
        rw [hW]; omega
      have hyz : y.testBit (j * w4 + i) = false := by
        apply Nat.testBit_lt_two_pow
        calc y < 2 ^ W := hy_lt
          _ ≤ 2 ^ (j * w4 + i) := Nat.pow_le_pow_right (by norm_num) hge
      rw [hcp, copyResidueUp_frame_high W srcBase qResBase g3 (qResBase + j * w4 + i)
            (by rw [show qResBase + j * w4 + i = qResBase + (j * w4 + i) by omega]; omega)]
      rw [hwbit, hyz]
      -- g3 at the high wire qResBase + (j*w4+i) is clean
      rw [show qResBase + j * w4 + i = qResBase + (j * w4 + i) by omega]
      exact hqclean (j * w4 + i)

/-============================================================================
  PART 4 -- THE FULLY-ASSEMBLED DISJOINT PER-PRIME MIDDLE.

  `copyResidueUp ; loop4 ; unloop3` on loop3's output `g3`:
    * `copyResidueUp` materializes the residue at the HIGH `qResBase` (Q_residue) and
      frames every wire `< qResBase` (loop3's block + Q_result + loop4 scratch all
      below), reconstructing `Loop4WindowInv` at `qResBase`;
    * loop4 accumulates `Q_result` by the coset SUBTRACT of the residue `y`, framing
      every wire `< dimRev` (F4, DISCHARGED via `rowLoop4Contig_frame_low`);
    * `unloop3` restores loop3's whole block (`< dimRev`) to the clean pre-loop3 `g`
      (frames `Q_result` at/above `dimRev`).

  The CLEAN restore works even though loop4's input is `copyResidueUp g3` (not `g3`):
  below `dimRev` the copy-up agrees with `g3 = loop3 g`, and `unloop3` acts only on
  `< dimRev`, so `unloop3 (...) = unloop3 g3 = g` there.  Q_result gets the coset
  accumulation, preserved by unloop3.

  F4 is a PROVEN fact throughout; the whole middle rests only on the DISJOINT layout
  (loop4 footprint + Q_residue all `>= dimRev`) plus the clean-input conditions on `g`.
============================================================================-/

/-- **[FULL DISJOINT MIDDLE] -- `copyResidueUp ; loop4 ; unloop3` on `g3 = loop3 g`.**
    On loop3's output `g3` with the residue `y` in the LOW y-register, a clean HIGH
    band (`>= dimRev`) for loop4's scratch + Q_result + the Q_residue target, the
    composed middle:
      (VAL)   lands `Q_result`'s contiguous decode at the COSET ACCUMULATION `(x0 +
              sum_j (trunc - Tf j [window w4 y j] % trunc)) % trunc` (loop4's coset
              subtract), PRESERVED by unloop3;
      (CLEAN) restores every wire `< dimRev` (loop3's whole block incl. Q_residue's
              y-register and the shared Q_dlog) to the pre-loop3 clean state `g`.
    F4 (loop4 frames `< dimRev`) is DISCHARGED (via `rowLoop4Contig_frame_low`), NOT
    assumed.  The residue is read from a SEPARATE HIGH Q_residue register at `qResBase`
    -- exactly Gidney's separate returned register, materialized by the count-neutral
    `copyResidueUp`. -/
theorem perPrimeMiddle_disjoint
    (w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase : Nat)
    (w4 n accBase addBase ancBase addrBase srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (y S x0 : Nat) (g g3 : Nat → Bool)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits3) (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p)
    (hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 g)
    (hg3eq : g3 = EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g)
    (hw4 : 0 < w4)
    -- loop4 layout at residBase = qResBase (the HIGH Q_residue register):
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase qResBase flagPos4 trunc j)
    -- Q_result at/above dimRev:
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    -- THE DISJOINTNESS: loop4's flag (its lowest footprint wire) at/above dimRev:
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    -- copy-up geometry: whole loop4 footprint below qResBase, source below target:
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase + (n + 1) < qResBase)
    (haddr_lt : addrBase + w4 ≤ qResBase) (hanc_lt : ancBase + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    -- clean-input + residue-source conditions on g3:
    (hctrl : g3 0 = true) (hx0lt : x0 < trunc)
    (hanc : ∀ i, i < w4 → g3 (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → g3 (addBase + i) = false)
    (hcarry : g3 (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → g3 (addrBase + i) = false)
    (hflag : g3 flagPos4 = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) g3 = x0)
    (hqclean : ∀ k, g3 (qResBase + k) = false)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hylow : ∀ j i, i < w4 → j < numWin4 → g3 (srcBase + j * w4 + i) = (window w4 y j).testBit i) :
    -- (VAL): Q_result decodes to the coset accumulation, PRESERVED by unloop3
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase
            flagPos4 Tf trunc numWin4)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3)))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (CLEAN): loop3's whole block (< dimRev) restored to the pre-loop3 clean state g
    ∧ ∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase
            flagPos4 Tf trunc numWin4)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3)) q = g q := by
  set dimR := bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase with hdimR
  set cp := copyResidueUp (numWin4 * w4) srcBase qResBase with hcpdef
  set L4 := rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase flagPos4 Tf trunc numWin4 with hL4def
  set U3 := unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase with hU3def
  set cpg3 := Gate.applyNat cp g3 with hcpg3
  -- (A) copyResidueUp reconstructs Loop4WindowInv at qResBase on cpg3
  have hInv4 : Loop4WindowInv w4 n accBase addBase ancBase addrBase qResBase flagPos4 trunc y x0 cpg3 := by
    rw [hcpg3, hcpdef]
    exact copyResidueUp_reconstructs_windowInv w4 n accBase addBase ancBase addrBase srcBase qResBase
      flagPos4 trunc numWin4 y x0 g3 hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hctrl hx0lt
      hanc haddend hcarry haddr hflag hx0dec hqclean hy_lt hylow hw4
  -- (B) F4: loop4 frames every wire < dimR (its flag >= dimR)
  have hF4 : ∀ q, q < dimR → EGate.applyNat L4 cpg3 q = cpg3 q := by
    intro q hq
    rw [hL4def]
    exact rowLoop4Contig_frame_low w4 n accBase addBase ancBase addrBase qResBase flagPos4
      Tf trunc numWin4 cpg3 hL4 q (by omega)
  -- (C) copyResidueUp agrees with g3 on wires < dimR (its writes are >= qResBase >= dimR)
  have hcp_low : ∀ q, q < dimR → cpg3 q = g3 q := by
    intro q hq
    rw [hcpg3, hcpdef]
    exact copyResidueUp_frame (numWin4 * w4) srcBase qResBase g3 q (by omega)
  -- (0) unloop3 WellTyped at dimR, hence boundedBy dimR
  have hU3wt : Gate.WellTyped dimR U3 := by
    rw [hU3def, hdimR]
    exact unloop3Contig_wellTyped w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU3bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dimR U3 :=
    gate_boundedBy_of_wellTyped _ U3 hU3wt
  -- (1) loop4's coset accumulation on cpg3
  have hcoset := rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase qResBase flagPos4
    Tf trunc y numWin4 hw4 hL4 x0 cpg3 hInv4
  set L4c := EGate.applyNat L4 cpg3 with hL4c
  have hval4 : decodeReg (fun i => accBase + i) (n + 1) L4c
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc := by
    rw [hL4c, hL4def]; exact hcoset.1
  -- (2) unloop3 (loop4 cpg3) q = g q on wires < dimR
  have hrestore3 : ∀ q, q < dimR → Gate.applyNat U3 L4c q = g q := by
    intro q hq
    -- unloop3 g3 = g (via g3 = loop3 g)
    have hU3g3 : Gate.applyNat U3 g3 = g := by
      rw [hU3def, hg3eq]
      exact loop3_unloop3_residue_restored w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
        hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB g hgi
    -- unloop3 (loop4 cpg3) q = unloop3 g3 q  (congr below dimR: loop4 cpg3 = cpg3 = g3 there)
    have hswap : Gate.applyNat U3 L4c q = Gate.applyNat U3 g3 q := by
      refine FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt dimR U3 hU3bd L4c g3 ?_ q hq
      intro q' hq'
      -- goal: L4c q' = g3 q'  (L4c := L4.applyNat cpg3); chain F4 then cp-low, defeq-robust
      exact (hF4 q' hq').trans (hcp_low q' hq')
    rw [hswap, hU3g3]
  -- (3) unloop3 frames Q_result (wires >= dimR <= accBase)
  have hframe4 : ∀ q, accBase ≤ q → Gate.applyNat U3 L4c q = L4c q := by
    intro q hq
    exact applyNat_frame U3 dimR hU3wt L4c q (by omega)
  refine ⟨?_, hrestore3⟩
  rw [decodeReg_ext (fun i => accBase + i) (n + 1)
        (Gate.applyNat U3 L4c) L4c (fun i _ => hframe4 (accBase + i) (by omega))]
  exact hval4

/-============================================================================
  PART 5 -- THE FULLY-REUSABLE DISJOINT PER-PRIME MIDDLE (residue UNCOMPUTED).

  `copyResidueUp ; loop4 ; copyResidueUp ; unloop3` on loop3's output `g3`:
    * the FIRST `copyResidueUp` materializes the residue at the HIGH `qResBase`
      (Q_residue) -- exactly `perPrimeMiddle_disjoint`;
    * loop4 accumulates `Q_result`, framing every wire `< dimRev` (F4) and RESTORING
      `Loop4WindowInv` (in particular the residue pinning is preserved: the loop4
      output still holds `(window w4 y j).testBit i` at `qResBase + j*w4 + i`);
    * the SECOND `copyResidueUp` (its own inverse) XORs the SAME low source residue
      back into the HIGH Q_residue register, which (loop4 preserved BOTH the high copy
      AND the low source, the source below `dimRev`) EQUALS the residue value -- so the
      XOR ZEROES the HIGH Q_residue register (full REUSE);
    * `unloop3` restores loop3's whole block (`< dimRev`) to the clean pre-loop3 `g`.

  Because the second `copyResidueUp` writes ONLY the high wires (`>= qResBase >= dimRev`),
  it leaves loop4's `Q_result` (and every wire `< qResBase`) untouched, so both the (VAL)
  and (CLEAN) conclusions of `perPrimeMiddle_disjoint` carry through UNCHANGED; the new
  (REUSE) conjunct adds that the HIGH Q_residue register returns to CLEAN, so the SAME
  Q_residue register is reusable by the next prime.

  This closes the per-prime REUSE: after the middle, EVERY scratch register (loop3's
  block below `dimRev` via unloop3, AND the HIGH Q_residue register via the uncompute) is
  back to |0>, and `Q_result` alone carries the coset accumulation.
============================================================================-/

/-- **[FULL REUSABLE DISJOINT MIDDLE] -- `copyResidueUp ; loop4 ; copyResidueUp ; unloop3`.**
    Same hypotheses as `perPrimeMiddle_disjoint` PLUS the honest source-in-block bound
    `hsrc_in_block : srcBase + numWin4 * w4 <= dimRev` (the low residue source
    `[srcBase, srcBase + numWin4*w4)` lives inside loop3's block, below `dimRev`; TRUE
    since `srcBase` is loop3's low y-register base), which loop4's `< dimRev` frame
    needs to preserve the source through loop4.  Inserting a SECOND (uncompute)
    `copyResidueUp` between loop4 and unloop3 gives THREE conclusions:
      (VAL)   `Q_result` decodes to the SAME coset accumulation (the uncompute writes
              only `>= qResBase`, never `Q_result`), PRESERVED by unloop3;
      (CLEAN) loop3's whole block (`< dimRev`) restored to the pre-loop3 clean state `g`;
      (REUSE) the HIGH Q_residue register (`qResBase + j*w4 + i`, `i < w4`, `j < numWin4`)
              returns to |0> -- the residue is UNCOMPUTED, so Q_residue is REUSABLE.
    F4 (loop4 frames `< dimRev`) stays DISCHARGED (via `rowLoop4Contig_frame_low`). -/
theorem perPrimeMiddleReuse_disjoint
    (w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase : Nat)
    (w4 n accBase addBase ancBase addrBase srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (y S x0 : Nat) (g g3 : Nat → Bool)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits3) (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p)
    (hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 g)
    (hg3eq : g3 = EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g)
    (hw4 : 0 < w4)
    -- loop4 layout at residBase = qResBase (the HIGH Q_residue register):
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase qResBase flagPos4 trunc j)
    -- Q_result at/above dimRev:
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    -- THE DISJOINTNESS: loop4's flag (its lowest footprint wire) at/above dimRev:
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    -- copy-up geometry: whole loop4 footprint below qResBase, source below target:
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase + (n + 1) < qResBase)
    (haddr_lt : addrBase + w4 ≤ qResBase) (hanc_lt : ancBase + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    -- HONEST + LOAD-BEARING: the low residue source sits inside loop3's block (< dimRev),
    -- so loop4's `< dimRev` frame preserves it through loop4 for the uncompute:
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    -- clean-input + residue-source conditions on g3:
    (hctrl : g3 0 = true) (hx0lt : x0 < trunc)
    (hanc : ∀ i, i < w4 → g3 (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → g3 (addBase + i) = false)
    (hcarry : g3 (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → g3 (addrBase + i) = false)
    (hflag : g3 flagPos4 = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) g3 = x0)
    (hqclean : ∀ k, g3 (qResBase + k) = false)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hylow : ∀ j i, i < w4 → j < numWin4 → g3 (srcBase + j * w4 + i) = (window w4 y j).testBit i) :
    -- (VAL): Q_result decodes to the coset accumulation, PRESERVED by unloop3
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3))))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (CLEAN): loop3's whole block (< dimRev) restored to the pre-loop3 clean state g
    ∧ (∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3))) q = g q)
    -- (REUSE): the HIGH Q_residue register returns to CLEAN (residue UNCOMPUTED)
    ∧ (∀ j i, i < w4 → j < numWin4 →
        Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3)))
          (qResBase + j * w4 + i) = false) := by
  set dimR := bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase with hdimR
  set W := numWin4 * w4 with hWdef
  set cp := copyResidueUp W srcBase qResBase with hcpdef
  set L4 := rowLoop4Contig w4 n accBase addBase ancBase addrBase qResBase flagPos4 Tf trunc numWin4 with hL4def
  set U3 := unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase with hU3def
  set cpg3 := Gate.applyNat cp g3 with hcpg3
  -- (A) copyResidueUp reconstructs Loop4WindowInv at qResBase on cpg3
  have hInv4 : Loop4WindowInv w4 n accBase addBase ancBase addrBase qResBase flagPos4 trunc y x0 cpg3 := by
    rw [hcpg3, hcpdef, hWdef]
    exact copyResidueUp_reconstructs_windowInv w4 n accBase addBase ancBase addrBase srcBase qResBase
      flagPos4 trunc numWin4 y x0 g3 hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hctrl hx0lt
      hanc haddend hcarry haddr hflag hx0dec hqclean hy_lt hylow hw4
  -- (B) F4: loop4 frames every wire < dimR (its flag >= dimR)
  have hF4 : ∀ q, q < dimR → EGate.applyNat L4 cpg3 q = cpg3 q := by
    intro q hq
    rw [hL4def]
    exact rowLoop4Contig_frame_low w4 n accBase addBase ancBase addrBase qResBase flagPos4
      Tf trunc numWin4 cpg3 hL4 q (by omega)
  -- (C) copyResidueUp agrees with g3 on wires < dimR (its writes are >= qResBase >= dimR)
  have hcp_low : ∀ q, q < dimR → cpg3 q = g3 q := by
    intro q hq
    rw [hcpg3, hcpdef]
    exact copyResidueUp_frame W srcBase qResBase g3 q (by omega)
  -- (0) unloop3 WellTyped at dimR, hence boundedBy dimR
  have hU3wt : Gate.WellTyped dimR U3 := by
    rw [hU3def, hdimR]
    exact unloop3Contig_wellTyped w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU3bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dimR U3 :=
    gate_boundedBy_of_wellTyped _ U3 hU3wt
  -- (1) loop4's coset accumulation on cpg3 (headline + RESTORED Loop4WindowInv)
  have hcoset := rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase qResBase flagPos4
    Tf trunc y numWin4 hw4 hL4 x0 cpg3 hInv4
  set L4c := EGate.applyNat L4 cpg3 with hL4c
  -- (2) the SECOND copyResidueUp (uncompute) applied to the loop4 output L4c
  set S3 := Gate.applyNat cp L4c with hS3def
  -- (D) the second cp frames every wire < qResBase (in particular < dimR <= qResBase):
  have hcp3_low : ∀ q, q < dimR → S3 q = L4c q := by
    intro q hq
    rw [hS3def, hcpdef]
    exact copyResidueUp_frame W srcBase qResBase L4c q (by omega)
  -- The coset value of Q_result on L4c (headline of hcoset)
  have hval4 : decodeReg (fun i => accBase + i) (n + 1) L4c
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc := by
    rw [hL4c, hL4def]; exact hcoset.1
  -- (VAL): unloop3 (cp (loop4 cpg3)) decodes Q_result to the coset accumulation.
  -- unloop3 frames Q_result (accBase >= dimR); the second cp also frames Q_result
  -- (accBase-wires < qResBase); so the decode equals hval4 on L4c.
  have hframe4 : ∀ q, accBase ≤ q → Gate.applyNat U3 S3 q = S3 q := by
    intro q hq
    exact applyNat_frame U3 dimR hU3wt S3 q (by omega)
  -- (CLEAN): unloop3 (cp (loop4 cpg3)) q = g q on wires < dimR.
  have hrestore3 : ∀ q, q < dimR → Gate.applyNat U3 S3 q = g q := by
    intro q hq
    have hU3g3 : Gate.applyNat U3 g3 = g := by
      rw [hU3def, hg3eq]
      exact loop3_unloop3_residue_restored w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
        hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB g hgi
    -- unloop3 acts only on < dimR, where S3 = L4c = cpg3 = g3
    have hswap : Gate.applyNat U3 S3 q = Gate.applyNat U3 g3 q := by
      refine FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt dimR U3 hU3bd S3 g3 ?_ q hq
      intro q' hq'
      exact (hcp3_low q' hq').trans ((hF4 q' hq').trans (hcp_low q' hq'))
    rw [hswap, hU3g3]
  refine ⟨?_, hrestore3, ?_⟩
  · -- (VAL)
    rw [decodeReg_ext (fun i => accBase + i) (n + 1)
          (Gate.applyNat U3 S3) L4c (fun i _ => ?_)]
    · exact hval4
    · -- S3 (accBase + i) = L4c (accBase + i): second cp frames accBase-wires (< qResBase)
      rw [hframe4 (accBase + i) (by omega), hS3def, hcpdef]
      exact copyResidueUp_frame W srcBase qResBase L4c (accBase + i) (by omega)
  · -- (REUSE): the HIGH Q_residue register returns to CLEAN.
    intro j i hi hj
    -- U3 frames the high wire (dimR <= flagPos4 < qResBase <= qResBase + j*w4 + i)
    have hhi : dimR ≤ qResBase + j * w4 + i := by omega
    rw [applyNat_frame U3 dimR hU3wt S3 (qResBase + j * w4 + i) hhi]
    -- S3 = cp L4c; the wire is target index (j*w4 + i) of the second cp
    -- (addrIdx k = qResBase + k), so copyWindowTo_at gives the XOR form.
    have hidx : j * w4 + i < W := by
      rw [hWdef]
      have h1 : (j + 1) * w4 ≤ numWin4 * w4 := Nat.mul_le_mul_right w4 (by omega)
      have h2 : (j + 1) * w4 = j * w4 + w4 := by ring
      omega
    -- copyWindowTo_at on cp at k := j*w4 + i (target addrIdx (j*w4+i) = qResBase + (j*w4+i))
    have hcx := copyWindowTo_at W srcBase 0 (fun k => qResBase + k) L4c
      (fun a b _ _ hab => by simp only; omega)
      (fun a b ha hb => by simp only; omega)
      (j * w4 + i) hidx
    -- align qResBase + (j*w4+i) = qResBase + j*w4 + i and srcBase + 0*W + (j*w4+i) = srcBase + j*w4 + i
    rw [hS3def, hcpdef]
    unfold copyResidueUp
    rw [show qResBase + j * w4 + i = (fun k => qResBase + k) (j * w4 + i) by simp only; omega]
    rw [hcx]
    -- (window w4 y j).testBit i at BOTH the high copy (via restored Loop4WindowInv on L4c)
    -- and the low source (preserved through loop4 + the first cp) => XOR = false.
    have hhigh : L4c ((fun k => qResBase + k) (j * w4 + i)) = (window w4 y j).testBit i := by
      simp only
      -- restored Loop4WindowInv on L4c: residBase = qResBase; conjunct 9 is `∀ j i, ...`
      have hres := hcoset.2.2.2.2.2.2.2.2.2 j i hi
      rw [show qResBase + (j * w4 + i) = qResBase + j * w4 + i by omega]
      exact hres
    have hlow : L4c (srcBase + 0 * W + (j * w4 + i)) = (window w4 y j).testBit i := by
      -- srcBase + j*w4 + i < dimR (via hsrc_in_block), so L4c = cpg3 = g3 there
      have hlt : srcBase + j * w4 + i < dimR := by
        have h1 : (j + 1) * w4 ≤ numWin4 * w4 := Nat.mul_le_mul_right w4 (by omega)
        have h2 : (j + 1) * w4 = j * w4 + w4 := by ring
        rw [hdimR]; omega
      rw [show srcBase + 0 * W + (j * w4 + i) = srcBase + j * w4 + i by ring]
      rw [hF4 (srcBase + j * w4 + i) hlt, hcp_low (srcBase + j * w4 + i) hlt]
      exact hylow j i hi hj
    rw [hhigh, hlow, Bool.xor_self]

/-! ## Verification gates -- F4-discharge + disjoint middle, axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.rowLoop4Contig_frame_low
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.loop34_unloop3_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.copyResidueUp_reconstructs_windowInv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.perPrimeMiddle_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint.perPrimeMiddleReuse_disjoint

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
