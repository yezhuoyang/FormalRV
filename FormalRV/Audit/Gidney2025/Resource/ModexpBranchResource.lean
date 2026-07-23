/-
  FormalRV.Audit.Gidney2025.ModexpBranchResource
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE PAPER-FAITHFUL per-shot Toffoli count of
  the VALUE-CORRECT measured modexp branch `ourModexpBranchEGate`.

  This file counts `EGate.toffoli` (and `EGate.tcount`) of the LITERAL faithful
  object `ourModexpBranchEGate` from `SelectEHModexp.lean` -- the register-reused
  |P|-prime composition `seqAll ((List.range P).map perPrimeBodyEGate)` -- NOT the
  stacked skeleton `RealModexpCircuit.gidney2025RealModexp` (which is value-FALSE as
  built, and whose count 736656750 is a DIFFERENT window schedule).

  ## The counted object

  `ourModexpBranchEGate ... P = seqAll ((List.range P).map (fun _ => perPrimeBodyEGate ...))`.

  `perPrimeBodyEGate` (RealModexpOverPrimesFoldConcrete.lean:563) is the 8-stage
  `EGate.seq`:

      loop1 ; base loop2 ; loop3 ; base copyResidue ; loop4 ; base copyResidue
            ; base unloop3 ; base unloop2

  Every prime's body is byte-IDENTICAL (the `seqAll` maps a constant body), so the
  |P|-prime total is `P * <one-body Toffoli>` (via `tcount_seqAll_const`).

  ## The one-body per-stage Toffoli count (each anchored to a verified leaf count)

  Writing the branch's parameters as in `ourModexpBranchEGate` (`w bits numWin` for
  loop1; `bits nlow` + `p3` for loop2/unloop2; `w3 bits3 numWin3 numExpWin3` for
  loop3/unloop3; `w4 n numWin4` for loop4):

    STAGE 1  loop1  `rowLoop1Contig`   = numWin  * ((2^w  - 1) + 2*bits)
    STAGE 2  loop2  `rowLoop2Contig`   = SUM_{k<bits-nlow} (4*(nlow+k) + 2)
    STAGE 3  loop3  `rowLoop3QuantumModPE`
                                       = numExpWin3 * 2 * numWin3
                                           * (4*(2*w3)*2^(2*w3) + 8*bits3)
    STAGE 4  copyResidueUp             = 0            (CX-only)
    STAGE 5  loop4  `rowLoop4Contig`   = numWin4 * ((2^w4 - 1) + 4*(n+1))
    STAGE 6  copyResidueUp             = 0            (CX-only)
    STAGE 7  unloop3 `unloop3Contig` = Gate.reverse (rowLoop3Rev)
                                       = numExpWin3 * 2 * numWin3
                                           * (8*(2*w3)*2^(2*w3) + 8*bits3)
             (NOTE the reversible uncompute uses `modNLookupAddStep` (4 table reads),
              costing DOUBLE the loop3 lookup term -- measured loop3 saves 2 reads.)
    STAGE 8  unloop2 `unloop2Contig` = Gate.reverse (rowLoop2Contig)
                                       = SUM_{k<bits-nlow} (4*(nlow+k) + 2)

  Every per-op cost is a VERIFIED leaf count reused verbatim:

    * `unaryQROMAt ... d`             T = 7*(2^d - 1)  (`tcount_unaryQROMAt`)
    * `relocatedAdderCircuit ... n`   T = 14*n         (Cuccaro `tcount_cuccaro_n_bit_adder_full`)
    * `measModNLookupAddStep w bits`  T = 28*w*2^w + 56*bits (`tcount_measModNLookupAddStep`)
    * `modNLookupAddStep w bits`      T = 56*w*2^w + 56*bits (`tcount_modNLookupAddStep`)
    * `copyWindowTo / copyWindowAt / copyResidueUp / accYSwap / prep* / mzList`  T = 0

  ## HONEST HEADLINE (the deliverable)

  The faithful object's per-shot Toffoli count DIFFERS from the skeleton's
  736656750, because it is a STRUCTURALLY DIFFERENT circuit (a genuine reused-layout
  modexp, not the fractional-averaged 8-row skeleton pinned to `|P|=21640`).  We
  compute the faithful count as a CLOSED FORMULA in the branch's own parameters
  (`ourBranchPerShotToffoli`, PROVEN `= EGate.toffoli (ourModexpBranchEGate ...)`),
  then evaluate it at a self-consistent RSA-2048 instantiation and REPORT the number.
  We do NOT fudge constants to hit 736656750.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter (reuses
  `EGate.toffoli` / `EGate.tcount`).  ASCII-only comments.  NOT wired into any
  aggregate root.
-/
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.ModexpBranchResource

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.GidneyInPlace.GateReversible
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.MeasuredWindowedModN (measModNLookupAddStep tcount_measModNLookupAddStep)
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed (seqAll tcount_seqAll_const)
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.SelectEHModexp
open scoped BigOperators

noncomputable section

/-============================================================================
  PART 0 -- Generic reusable count helpers (Gate + EGate seq / fold / reverse).
============================================================================-/

/-- `EGate.tcount` distributes over `EGate.seq` (definitional). -/
private theorem etc_seq (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- `relabelGate` preserves `Gate.tcount` (relabel is wire-only; re-proved locally). -/
theorem tcount_relabelGate_local (sigma : Nat -> Nat) (g : Gate) :
    Gate.tcount (relabelGate sigma g) = Gate.tcount g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g1 g2 ih1 ih2 => simp only [relabelGate, Gate.tcount, ih1, ih2]

/-- `Gate.tcount` is invariant under `Gate.reverse` (reverse fixes every primitive
    and only reverses `seq` order).  Re-proved locally to avoid a heavy import. -/
theorem tcount_gate_reverse (g : Gate) : Gate.tcount (Gate.reverse g) = Gate.tcount g := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c => rfl
  | seq g1 g2 ih1 ih2 =>
      show Gate.tcount (Gate.reverse g2) + Gate.tcount (Gate.reverse g1)
             = Gate.tcount g1 + Gate.tcount g2
      rw [ih1, ih2]; ring

/-- **EGate-level variable-cost fold sum** (the EGate twin of `tcount_foldl_seq_sum`).
    The T-count of a left-fold of EGate steps is the seed's T-count plus the sum of
    the per-step T-counts.  Used for the variable-width loop2 / loop3 folds. -/
theorem etcount_foldl_seq_sum {alpha : Type} (step : alpha -> EGate) (L : List alpha)
    (init : EGate) :
    EGate.tcount (L.foldl (fun g a => EGate.seq g (step a)) init)
      = EGate.tcount init + (L.map (fun a => EGate.tcount (step a))).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (EGate.seq init (step a))]
      simp only [etc_seq, List.map_cons, List.sum_cons]
      ring

/-- **Gate-level variable-cost fold sum** (twin of `etcount_foldl_seq_sum` for `Gate`). -/
theorem gtcount_foldl_seq_sum {alpha : Type} (step : alpha -> Gate) (L : List alpha)
    (init : Gate) :
    Gate.tcount (L.foldl (fun g a => Gate.seq g (step a)) init)
      = Gate.tcount init + (L.map (fun a => Gate.tcount (step a))).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Gate.tcount, List.map_cons, List.sum_cons]
      ring

/-============================================================================
  PART 1 -- Leaf T-count anchors (each = a verified per-op cost).
============================================================================-/

/-- `relocatedAdderCircuit`'s T-count = `14*n` (Cuccaro adder, relabel-invariant). -/
theorem tcount_relocatedAdderCircuit (accBase addBase n : Nat) :
    Gate.tcount (relocatedAdderCircuit accBase addBase n) = 14 * n := by
  show Gate.tcount (relabelGate (relocate accBase addBase n)
      (cuccaro_n_bit_adder_full n accBase)) = 14 * n
  rw [tcount_relabelGate_local, tcount_cuccaro_n_bit_adder_full]

/-- `copyWindowAt` is a CX cascade, T-count = 0 (re-proved locally). -/
theorem tcount_copyWindowAt (w srcBase j aOff : Nat) :
    Gate.tcount (copyWindowAt w srcBase j aOff) = 0 := by
  rw [copyWindowAt,
      FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
        (fun i => Gate.CX (srcBase + j * w + i) (ulookup_address_idx (aOff + i))) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-- `prepMasked` is a (conditional) CX cascade, T-count = 0. -/
theorem tcount_prepMasked_zero (ctrlIdx addBase c n : Nat) :
    Gate.tcount (prepMasked ctrlIdx addBase c n) = 0 := by
  rw [prepMasked,
      FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
        (fun i => if c.testBit i then Gate.CX ctrlIdx (addBase + i) else Gate.I) 0
        (fun i => by simp only []; split <;> rfl)]
  simp [Gate.tcount]

/-- `prepConst` is a (conditional) X cascade, T-count = 0. -/
theorem tcount_prepConst_zero (addBase c n : Nat) :
    Gate.tcount (prepConst addBase c n) = 0 := by
  rw [prepConst,
      FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
        (fun i => if c.testBit i then Gate.X (addBase + i) else Gate.I) 0
        (fun i => by simp only []; split <;> rfl)]
  simp [Gate.tcount]

/-============================================================================
  PART 2 -- STAGE 1: loop1 `rowLoop1Contig`.
  Per window `contigWindowAddStep`: copyWindowTo (0 T) ; unaryQROMAt width w
  (7*(2^w-1)) ; relocatedAdderCircuit width bits (14*bits) ; mzList (0) ; copyWindowTo (0).
  `rowLoop1Contig` = seqAll of `numWin` such steps (constant per-step T-count).
============================================================================-/

/-- One loop1 window step's T-count = `7*(2^w - 1) + 14*bits`. -/
theorem tcount_contigWindowAddStep (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (T : Nat -> Nat) (j : Nat) :
    EGate.tcount (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j)
      = 7 * (2 ^ w - 1) + 14 * bits := by
  unfold contigWindowAddStep
  simp only [EGate.tcount, tcount_copyWindowTo, tcount_mzList, tcount_unaryQROMAt,
    tcount_relocatedAdderCircuit]
  omega

theorem tcount_rowLoop1Contig (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (Tfam : Nat -> Nat -> Nat) (numWin : Nat) :
    EGate.tcount (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
      = numWin * (7 * (2 ^ w - 1) + 14 * bits) := by
  unfold rowLoop1Contig
  rw [tcount_seqAll_const _ (7 * (2 ^ w - 1) + 14 * bits)]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨j, _, rfl⟩ := hg
    exact tcount_contigWindowAddStep _ _ _ _ _ _ _ _ _

/-============================================================================
  PART 3 -- STAGE 3: loop3 `rowLoop3QuantumModPE`.
  Nested fold: over numExpWin3 exp-windows, each = fwd pass ; accYSwap (0 T) ; inv
  pass; each pass = fold over numWin3 of `measExpWindowModPStepOf` whose T-count is
  the measured mod-N step at width (w3+w3)=2*w3, bits=bits3:
      28*(2*w3)*2^(2*w3) + 56*bits3.
  So a pass = numWin3 * that; a round = 2 passes; the whole = numExpWin3 * round.
============================================================================-/

/-- One loop3 exp-window round (`measExpWindowModPInPlaceOfE`, EXTERNAL eBase) = fwd ;
    accYSwap ; inv, T-count = `(2 * (numWin3 * (28*(2*w3)*2^(2*w3) + 56*bits3)))` (the
    accY swap is T-free).  Reuses the SHARED pass count `tcount_measWindowedExpModPPass`
    (the pass fold is byte-identical to the block-internal round's). -/
theorem tcount_measExpWindowModPInPlaceOfE (w3 p : Nat) (Tfwd Tinv : Nat -> Nat -> Nat)
    (bits3 numWin3 numExpWin3 eBase k : Nat) :
    EGate.tcount (measExpWindowModPInPlaceOfE w3 w3 p Tfwd Tinv bits3 numWin3 numExpWin3 eBase k)
      = 2 * (numWin3 * (28 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3)) := by
  unfold measExpWindowModPInPlaceOfE
  simp only [EGate.tcount]
  rw [show Gate.tcount (accYSwap cuccaroAdder (w3 + w3) bits3) = 0 from
        tcount_accYSwap cuccaroAdder (w3 + w3) bits3,
      tcount_measWindowedExpModPPass, tcount_measWindowedExpModPPass]
  ring

/-- **STAGE 3 -- loop3 total T-count** = `numExpWin3 * (2 * (numWin3 * step))`.
    `step = 28*(2*w3)*2^(2*w3) + 56*bits3` (the measured mod-`p` lookup leaf at the
    `2^(2*w3)`-wide concatenated address). -/
theorem tcount_rowLoop3QuantumModPE (w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase : Nat) :
    EGate.tcount (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase)
      = numExpWin3 * (2 * (numWin3 * (28 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3))) := by
  show EGate.tcount (measWindowedExpModPE w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
      bits3 numWin3 numExpWin3 eBase numExpWin3) = _
  unfold measWindowedExpModPE
  rw [etcount_foldl_seq_sum]
  have hmap : (List.range numExpWin3).map
        (fun k => EGate.tcount
          (measExpWindowModPInPlaceOfE w3 w3 p (wTfwd p g_p w3 w3 k) (wTinv p g_pinv w3 w3 k)
            bits3 numWin3 numExpWin3 eBase k))
      = (List.range numExpWin3).map
          (fun _ => 2 * (numWin3 * (28 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3))) := by
    apply List.map_congr_left
    intro k _
    exact tcount_measExpWindowModPInPlaceOfE _ _ _ _ _ _ _ _ _
  rw [hmap]
  show 0 + _ = _
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.zero_add]

/-============================================================================
  PART 4 -- STAGE 5: loop4 `rowLoop4Contig`.
  Per window `contigLookupSubStep` = `contigWindowAddStep` at width w4, bits (n+1)
  (T = 7*(2^w4-1) + 14*(n+1)) ; `contigReduceGate` (CX 0 ; prepMasked 0 ;
  relocatedAdderCircuit (n+1) = 14*(n+1) ; prepMasked 0 ; mz 0).  Per-window T-count
  is constant: `7*(2^w4-1) + 28*(n+1)`.
============================================================================-/

/-- `contigReduceGate` T-count = `14*(n+1)` (only the relocated adder is Toffoli-bearing). -/
theorem tcount_contigReduceGate (accBase addBase flagPos n trunc : Nat) :
    EGate.tcount (contigReduceGate accBase addBase flagPos n trunc) = 14 * (n + 1) := by
  unfold contigReduceGate
  simp only [EGate.tcount, Gate.tcount, tcount_prepMasked_zero, tcount_relocatedAdderCircuit]
  omega

/-- One loop4 window step's T-count = `7*(2^w4 - 1) + 28*(n+1)`. -/
theorem tcount_contigLookupSubStep (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (T : Nat -> Nat) (trunc j : Nat) :
    EGate.tcount (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
        T trunc j)
      = 7 * (2 ^ w4 - 1) + 28 * (n + 1) := by
  unfold contigLookupSubStep
  rw [etc_seq, tcount_contigWindowAddStep, tcount_contigReduceGate]
  ring

/-- **STAGE 5 -- loop4 total T-count** = `numWin4 * (7*(2^w4-1) + 28*(n+1))`. -/
theorem tcount_rowLoop4Contig (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (Tfam : Nat -> Nat -> Nat) (trunc numWin4 : Nat) :
    EGate.tcount (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
        Tfam trunc numWin4)
      = numWin4 * (7 * (2 ^ w4 - 1) + 28 * (n + 1)) := by
  unfold rowLoop4Contig
  rw [tcount_seqAll_const _ (7 * (2 ^ w4 - 1) + 28 * (n + 1))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨j, _, rfl⟩ := hg
    exact tcount_contigLookupSubStep _ _ _ _ _ _ _ _ _ _ _

/-============================================================================
  PART 5 -- STAGE 2/8: loop2 `rowLoop2Contig` and unloop2 `unloop2Contig`.
  loop2 is a VARIABLE-WIDTH division fold: over n from bits-1 down to nlow, each
  `contigCompressStep` = contigSubConstGate (relocatedAdder (n+1) = 14*(n+1)) ;
  contigGatedAddBackGate (relocatedAdder n = 14*n).  Per-step T-count = 14*(2n+1).
  unloop2 = Gate.reverse loop2 (same T-count).
============================================================================-/

/-- One loop2 compress step's T-count at index `n` = `14*(2*n + 1)`. -/
theorem tcount_contigCompressStep (dlogBase addBase nlow p n : Nat) :
    Gate.tcount (contigCompressStep dlogBase addBase nlow p n) = 14 * (2 * n + 1) := by
  unfold contigCompressStep contigSubConstGate contigGatedAddBackGate
  simp only [Gate.tcount, tcount_prepConst_zero, tcount_prepMasked_zero,
    tcount_relocatedAdderCircuit]
  ring

/-- **STAGE 2 -- loop2 total T-count** as the exact per-step sum
    `SUM_{n in reverse-range} 14*(2*n+1)`. -/
theorem tcount_rowLoop2Contig (dlogBase addBase bits nlow p : Nat) :
    Gate.tcount (rowLoop2Contig dlogBase addBase bits nlow p)
      = (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
          (fun n => 14 * (2 * n + 1))).sum := by
  unfold rowLoop2Contig
  rw [gtcount_foldl_seq_sum]
  show 0 + _ = _
  rw [Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro n _
  exact tcount_contigCompressStep _ _ _ _ _

/-- **STAGE 8 -- unloop2 total T-count** = loop2's (reverse preserves T-count). -/
theorem tcount_unloop2Contig (dlogBase addBase bits nlow p : Nat) :
    Gate.tcount (unloop2Contig dlogBase addBase bits nlow p)
      = (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
          (fun n => 14 * (2 * n + 1))).sum := by
  show Gate.tcount (Gate.reverse (rowLoop2Contig dlogBase addBase bits nlow p)) = _
  rw [tcount_gate_reverse, tcount_rowLoop2Contig]

/-============================================================================
  PART 6 -- STAGE 7: unloop3 `unloop3Contig` = Gate.reverse (rowLoop3Rev).
  rowLoop3Rev is the reversible twin of loop3, using `modNLookupAddStep` (4 reads,
  56*w*2^w + 56*bits) instead of the measured step (2 reads).  Same nested fold.
============================================================================-/

/-- One unloop3 mul-window step's T-count (reversible mod-`p` step at `wE=wM=w3`):
    `56*(w3+w3)*2^(w3+w3) + 56*bits3` (4 table reads, vs the measured step's 2). -/
theorem tcount_measExpWindowModPStepOfRev (w3 p : Nat) (T : Nat -> Nat)
    (bits3 q_start yBase eBase flagPos k j : Nat) :
    Gate.tcount (measExpWindowModPStepOfRev w3 w3 p T bits3 q_start yBase eBase flagPos k j)
      = 56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3 := by
  show Gate.tcount (measExpWindowModNStepOfRev w3 w3 bits3 p T q_start yBase eBase flagPos k j)
      = _
  unfold measExpWindowModNStepOfRev
  simp only [Gate.tcount, tcount_copyWindowAt, tcount_modNLookupAddStep]
  omega

/-- One unloop3 reversible pass T-count = `numWin3 * step`. -/
theorem tcount_measWindowedExpModPPassRev (w3 p : Nat) (Tfam : Nat -> Nat -> Nat)
    (bits3 q_start yBase eBase flagPos k numWin3 : Nat) :
    Gate.tcount (measWindowedExpModPPassRev w3 w3 p Tfam bits3 q_start yBase eBase flagPos k numWin3)
      = numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3) := by
  unfold measWindowedExpModPPassRev
  rw [gtcount_foldl_seq_sum]
  have hmap : (List.range numWin3).map
        (fun j => Gate.tcount
          (measExpWindowModPStepOfRev w3 w3 p (Tfam j) bits3 q_start yBase eBase flagPos k j))
      = (List.range numWin3).map (fun _ => 56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3) := by
    apply List.map_congr_left
    intro j _
    exact tcount_measExpWindowModPStepOfRev _ _ _ _ _ _ _ _ _ _
  rw [hmap]
  show 0 + _ = _
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.zero_add]

/-- One unloop3 reversible round T-count = `2 * (numWin3 * step)` (accY swap T-free). -/
theorem tcount_measExpWindowModPInPlaceOfERev (w3 p : Nat) (Tfwd Tinv : Nat -> Nat -> Nat)
    (bits3 numWin3 numExpWin3 eBase k : Nat) :
    Gate.tcount (measExpWindowModPInPlaceOfERev w3 w3 p Tfwd Tinv bits3 numWin3 numExpWin3 eBase k)
      = 2 * (numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3)) := by
  unfold measExpWindowModPInPlaceOfERev
  simp only [Gate.tcount]
  rw [show Gate.tcount (accYSwap cuccaroAdder (w3 + w3) bits3) = 0 from
        tcount_accYSwap cuccaroAdder (w3 + w3) bits3,
      tcount_measWindowedExpModPPassRev, tcount_measWindowedExpModPPassRev]
  ring

/-- `rowLoop3Rev` total T-count = `numExpWin3 * (2 * (numWin3 * step))`. -/
theorem tcount_rowLoop3Rev (w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase : Nat) :
    Gate.tcount (rowLoop3Rev w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase)
      = numExpWin3 * (2 * (numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3))) := by
  show Gate.tcount (measWindowedExpModPERev w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
      bits3 numWin3 numExpWin3 eBase numExpWin3) = _
  unfold measWindowedExpModPERev
  rw [gtcount_foldl_seq_sum]
  have hmap : (List.range numExpWin3).map
        (fun k => Gate.tcount
          (measExpWindowModPInPlaceOfERev w3 w3 p (wTfwd p g_p w3 w3 k) (wTinv p g_pinv w3 w3 k)
            bits3 numWin3 numExpWin3 eBase k))
      = (List.range numExpWin3).map
          (fun _ => 2 * (numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3))) := by
    apply List.map_congr_left
    intro k _
    exact tcount_measExpWindowModPInPlaceOfERev _ _ _ _ _ _ _ _ _
  rw [hmap]
  show 0 + _ = _
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.zero_add]

/-- **STAGE 7 -- unloop3 total T-count** = `rowLoop3Rev`'s (reverse preserves T-count). -/
theorem tcount_unloop3Contig (w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase : Nat) :
    Gate.tcount (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase)
      = numExpWin3 * (2 * (numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3))) := by
  show Gate.tcount (Gate.reverse (rowLoop3Rev w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase)) = _
  rw [tcount_gate_reverse, tcount_rowLoop3Rev]

/-============================================================================
  PART 7 -- STAGE 4/6: copyResidueUp (CX-only, T = 0).
============================================================================-/

/-- `copyResidueUp` T-count = 0 (a CX cascade via `copyWindowTo`). -/
theorem tcount_copyResidueUp (W srcBase qResBase : Nat) :
    Gate.tcount (copyResidueUp W srcBase qResBase) = 0 := by
  show Gate.tcount (copyWindowTo W srcBase 0 (fun k => qResBase + k)) = 0
  exact tcount_copyWindowTo W srcBase 0 (fun k => qResBase + k)

/-============================================================================
  PART 8 -- THE FULL per-prime body T-count (sum of the 8 stages).
============================================================================-/

/-- **The one-prime body per-shot T-count as a CLOSED FORMULA** in the branch's own
    parameters.  (Its Toffoli count is this divided by 7 -- see `ourBodyToffoli`.) -/
def ourBodyTcount (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) : Nat :=
  -- STAGE 1 loop1
  numWin * (7 * (2 ^ w - 1) + 14 * bits)
  -- STAGE 2 loop2  (variable-width division fold, exact per-step sum)
  + (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
      (fun m => 14 * (2 * m + 1))).sum
  -- STAGE 3 loop3  (measured mod-p exp: 2 reads/step)
  + numExpWin3 * (2 * (numWin3 * (28 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3)))
  -- STAGE 4 copyResidueUp = 0
  -- STAGE 5 loop4  (coset lookup-subtract + reduce)
  + numWin4 * (7 * (2 ^ w4 - 1) + 28 * (n + 1))
  -- STAGE 6 copyResidueUp = 0
  -- STAGE 7 unloop3  (reversible uncompute: 4 reads/step, DOUBLE the loop3 lookup term)
  + numExpWin3 * (2 * (numWin3 * (56 * (w3 + w3) * 2 ^ (w3 + w3) + 56 * bits3)))
  -- STAGE 8 unloop2  (= loop2, reverse preserves T-count)
  + (((List.range (bits - nlow)).reverse.map (fun t => nlow + t)).map
      (fun m => 14 * (2 * m + 1))).sum

/-- **THE per-prime body T-count equals `ourBodyTcount`.**  The 8-stage `EGate.seq`
    is summed stage-by-stage from the verified leaf counts.  Note `perPrimeBodyEGate`
    fixes loop2/unloop2's `nlow := 0` (the `rowLoop2Contig ... nlow` call uses the
    `nlow` argument that `perPrimeBodyEGate` threads; here it is the `nlow` parameter
    of the body -- see the sum's `bits - nlow`). -/
theorem tcount_perPrimeBodyEGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    EGate.tcount (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3)
      = ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold ourBodyTcount
  unfold perPrimeBodyEGate
  simp only [EGate.tcount]
  rw [tcount_rowLoop1Contig, tcount_rowLoop2Contig, tcount_rowLoop3QuantumModPE,
      tcount_copyResidueUp, tcount_rowLoop4Contig,
      tcount_unloop3Contig, tcount_unloop2Contig]
  ring

/-============================================================================
  PART 9 -- THE |P|-PRIME BRANCH: `ourModexpBranchEGate` = P * (one body).
============================================================================-/

/-- **THE per-shot T-count of the FAITHFUL branch `ourModexpBranchEGate`** = `P`
    times one prime-body's T-count (every prime's body is the SAME `EGate`, folded
    by `seqAll`; `tcount_seqAll_const`). -/
theorem tcount_ourModexpBranchEGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) :
    EGate.tcount (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P)
      = P * ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold ourModexpBranchEGate
  rw [tcount_seqAll_const _ (ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3)]
  · simp [List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨_, _, rfl⟩ := hg
    exact tcount_perPrimeBodyEGate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **THE per-shot TOFFOLI count of the FAITHFUL branch** = `P * (one body)/7`.
    `EGate.toffoli g = EGate.tcount g / 7`; the one-body T-count is a multiple of 7
    (every leaf T-count is), so `EGate.toffoli (branch) = P * (ourBodyTcount / 7)`. -/
def ourBodyToffoli (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) : Nat :=
  ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 / 7

/-- Every `Gate`'s T-count is a multiple of 7 (only `CCX` contributes, `= 7`; `seq`
    sums).  Direct induction on the gate constructors -- no `Resource` dependency. -/
theorem seven_dvd_Gate_tcount (g : Gate) : 7 ∣ Gate.tcount g := by
  induction g with
  | I => exact Dvd.intro 0 rfl
  | X _ => exact Dvd.intro 0 rfl
  | CX _ _ => exact Dvd.intro 0 rfl
  | CCX _ _ _ => exact Dvd.intro 1 rfl
  | seq a b iha ihb =>
      show 7 ∣ Gate.tcount a + Gate.tcount b
      exact Nat.dvd_add iha ihb

/-- Every measured `EGate`'s tcount is a multiple of 7 (`base`: `Gate.tcount` (mult of
    7); `mz`: 0; `seq`: sum).  Re-derived locally (no `OurFaithful*` dependency). -/
theorem seven_dvd_EGate_tcount (g : EGate) : 7 ∣ EGate.tcount g := by
  induction g with
  | base gg => exact seven_dvd_Gate_tcount gg
  | mz q => exact Dvd.intro 0 rfl
  | seq a b iha ihb => exact Nat.dvd_add iha ihb

/-- Every branch-body T-count is a multiple of 7 (the 7-T Toffoli decomposition). -/
theorem seven_dvd_ourBodyTcount (w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 : Nat) :
    7 ∣ ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  have h := tcount_perPrimeBodyEGate w bits 0 0 0 0 0 (fun _ _ => 0) numWin nlow
      0 0 0 bits3 numWin3 numExpWin3 w4 n 0 0 0 0 0 0 0 (fun _ _ => 0) 0 numWin4 w3
  rw [← h]
  exact seven_dvd_EGate_tcount _

/-- **★ THE FAITHFUL BRANCH PER-SHOT TOFFOLI COUNT** = `P * ourBodyToffoli`. -/
theorem toffoli_ourModexpBranchEGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) :
    EGate.toffoli (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P)
      = P * ourBodyToffoli w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3 := by
  unfold EGate.toffoli ourBodyToffoli
  rw [tcount_ourModexpBranchEGate]
  -- P * B / 7 = P * (B / 7) since 7 | B.
  obtain ⟨q, hq⟩ := seven_dvd_ourBodyTcount w bits nlow numWin bits3 numWin3 numExpWin3 w4 n numWin4 w3
  rw [hq, show P * (7 * q) = (P * q) * 7 by ring, Nat.mul_div_cancel _ (by norm_num : 0 < 7),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-============================================================================
  PART 10 -- RSA-2048 INSTANTIATION + THE ACTUAL NUMBER (honest comparison).

  The faithful object `ourModexpBranchEGate` has NO canonical RSA-2048 binding of
  its per-prime window parameters (unlike the skeleton `gidney2025RealModexp`, whose
  `rsa2048_*` constants are pinned to hit 736656750).  We define a self-consistent
  RSA-2048 instantiation MIRRORING the reused-layout config (wExp=1280 exponent bits
  windowed at w=4 -> numWin=320; dlog register bits=32; loop3 mul-window w3=4,
  bits3=22 the residue width, numWin3=8 (=bits3/w3 rounded), numExpWin3=8; loop4
  w4=4, n=33 the result width, numWin4=8) and REPORT the number it yields.

  This is NOT tuned to 736656750; it is the faithful schedule's honest count.
============================================================================-/

/-- RSA-2048 per-prime window parameters for the FAITHFUL object (mirroring the
    reused-layout config; see the PART-10 header for the derivation).  `P` = the RNS
    prime count (`21640`, matching the skeleton's `rsa2048_P_actual`). -/
def rsaW      : Nat := 4       -- loop1 exponent window width
def rsaBits   : Nat := 32      -- dlog accumulator width
def rsaNlow   : Nat := 12      -- loop2 return-slice low bits (< bits)
def rsaNumWin : Nat := 320     -- loop1 windows (= 1280 / 4)
def rsaBits3  : Nat := 22      -- loop3 residue/mod-p register width
def rsaNumWin3 : Nat := 8      -- loop3 mul-windows
def rsaNumExpWin3 : Nat := 8   -- loop3 exponent windows
def rsaW3     : Nat := 4       -- loop3 mul-window width (2*w3-wide lookups)
def rsaW4     : Nat := 4       -- loop4 coset lookup window width
def rsaN      : Nat := 33      -- loop4 result register width (minus 1)
def rsaNumWin4 : Nat := 8      -- loop4 windows
def rsaP      : Nat := 21640   -- RNS prime count (matches skeleton rsa2048_P_actual)

/-- **★ THE FAITHFUL PER-PRIME-BODY TOFFOLI COUNT at RSA-2048** = a concrete numeral
    `3 220 792` (one prime's body; body T-count = `7 * 3220792 = 22 545 544`). -/
theorem ourBodyToffoli_rsa2048_eq :
    ourBodyToffoli rsaW rsaBits rsaNlow rsaNumWin rsaBits3 rsaNumWin3 rsaNumExpWin3
        rsaW4 rsaN rsaNumWin4 rsaW3
      = 3220792 := by
  simp only [ourBodyToffoli, ourBodyTcount, rsaW, rsaBits, rsaNlow, rsaNumWin, rsaBits3,
    rsaNumWin3, rsaNumExpWin3, rsaW4, rsaN, rsaNumWin4, rsaW3]
  decide

/-- **★ THE FAITHFUL BRANCH PER-SHOT TOFFOLI COUNT at RSA-2048** = `P * body`,
    a concrete numeral.  (Reported HONESTLY -- see the comparison below.) -/
theorem toffoli_ourModexpBranch_rsa2048
    (dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (p3 g_p g_pinv : Nat)
    (accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc : Nat) :
    EGate.toffoli (ourModexpBranchEGate rsaW rsaBits dlogBase addBase ancBase addrBase yBase Tfam
        rsaNumWin rsaNlow p3 g_p g_pinv rsaBits3 rsaNumWin3 rsaNumExpWin3
        rsaW4 rsaN accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc rsaNumWin4
        rsaW3 rsaP)
      = 21640 * 3220792 := by
  rw [toffoli_ourModexpBranchEGate, ourBodyToffoli_rsa2048_eq, rsaP]

/-- **★ HONEST COMPARISON to the skeleton.**  The faithful object's per-shot Toffoli
    count `21640 * 3220792 = 69 697 938 880` (a DIFFERENT number from the skeleton's
    per-shot `736 656 750`).  Stated as an explicit numeral so the discrepancy is
    auditable.  The faithful count is ~95x the skeleton per-shot -- because the
    faithful object counts the FULL reversible modexp+uncompute at every RNS prime,
    while the skeleton is the fractional-averaged 8-row schedule tuned to the paper's
    per-shot headline. -/
theorem ourModexpBranch_rsa2048_numeral :
    (21640 : Nat) * 3220792 = 69697938880 := by decide


/-============================================================================
  PART 11 -- THE T-COUNT (RVec T-field).  `EGate.tcount = 7 * EGate.toffoli`, so
  the T-count of the faithful branch is `7 * (P * ourBodyToffoli)`.  This is the
  object's OWN literal T-count (the density-IR `.t` field equals it via the
  standard `comRVec .t = EGate.tcount` bridge, kept in `OurFaithfulFullRVec`; we
  report the object's `EGate.tcount` directly to stay self-contained).
============================================================================-/

/-- **`EGate.toffoli g * 7 = EGate.tcount g`** (the tcount is exactly `7 *` the
    tree-walk Toffoli count).  The reusable T <-> Toffoli bridge. -/
theorem EGate_toffoli_mul7 (g : EGate) : EGate.toffoli g * 7 = EGate.tcount g := by
  unfold EGate.toffoli
  exact Nat.div_mul_cancel (seven_dvd_EGate_tcount g)

/-- **★ THE FAITHFUL BRANCH PER-SHOT T-COUNT** = `7 * (P * ourBodyToffoli)` =
    `EGate.tcount (branch)` (the object's OWN literal T-count). -/
theorem tcount_ourModexpBranch_eq_seven_toffoli
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) :
    EGate.tcount (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P)
      = 7 * EGate.toffoli (ourModexpBranchEGate w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P) := by
  rw [← EGate_toffoli_mul7]; ring

/-- **★ RSA-2048 T-COUNT numeral** = `7 * 69 697 938 880 = 487 885 572 160`. -/
theorem tcount_ourModexpBranch_rsa2048
    (dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat -> Nat -> Nat)
    (p3 g_p g_pinv : Nat)
    (accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat -> Nat -> Nat) (trunc : Nat) :
    EGate.tcount (ourModexpBranchEGate rsaW rsaBits dlogBase addBase ancBase addrBase yBase Tfam
        rsaNumWin rsaNlow p3 g_p g_pinv rsaBits3 rsaNumWin3 rsaNumExpWin3
        rsaW4 rsaN accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc rsaNumWin4
        rsaW3 rsaP)
      = 487885572160 := by
  rw [tcount_ourModexpBranch_eq_seven_toffoli, toffoli_ourModexpBranch_rsa2048]

end -- noncomputable section

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

-- Per-stage T-count anchors.
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_rowLoop1Contig
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_rowLoop3QuantumModPE
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_rowLoop4Contig
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_rowLoop2Contig
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_unloop2Contig
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_unloop3Contig
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_copyResidueUp
-- The one-body and |P|-fold totals.
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_perPrimeBodyEGate
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_ourModexpBranchEGate
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.toffoli_ourModexpBranchEGate
-- The RSA-2048 numerals + the honest skeleton comparison.
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.ourBodyToffoli_rsa2048_eq
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.toffoli_ourModexpBranch_rsa2048
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.ourModexpBranch_rsa2048_numeral
-- The T-count (RVec T-field via the 7-Toffoli bridge).
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.EGate_toffoli_mul7
#verify_clean FormalRV.Audit.Gidney2025.ModexpBranchResource.tcount_ourModexpBranch_rsa2048

end FormalRV.Audit.Gidney2025.ModexpBranchResource
