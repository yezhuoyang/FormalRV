/-
  FormalRV.Audit.CainXu2026.PhysCoreFieldLedger — the CORE-SUBSTITUTED per-field resource
  equations of the Cain/Xu compiled physical Shor circuit.
  ════════════════════════════════════════════════════════════════════════════════════════════

  WHERE THIS SITS.  `PhysResourceVectorHeadline` (§ROUND-8) opened every compiled field to the two
  deepest measured per-window gadgets:
      (comRVec (comEraseId PREPARED)).F
        = <stage-leaf poly>
          + ∑_{j<m} [ ∑_{i<numWin} (2·(mulNLookup_a i).F + (mulNAdder i).F)
                    + ∑_{i<numWin} (2·(mulNLookup_inv i).F + (mulNAdder i).F) ].
  This file SUBSTITUTES the two closures on the gadgets:
    • the CLOSED, table-INDEPENDENT `mulNLookup` fields (PhysLookupDecomp):
        t = 7·(2^w−1),  h = 5·(2^w−1) [see NOTE],  x = 2^w−1,  s = 0,  meas = 2^w−1;
    • the `mulNAdder`→core decomposition (PhysAdderDecomp §6½):
        (mulNAdder …).F = <closed leaves / honest const countX/CNOT/I leaves>
                          + 2·(comRVec (gidneyAdderMeasuredPhys dim (n+2))).F,
      with `dim = (n+1) + cGcPhysAnc w (n+1)`.
  Because every substituted per-window summand is CONSTANT in both `i` and `j`, each double window/
  stage sum collapses via `Finset.sum_const, Finset.card_range` to a closed multiple.  The SOLE
  surviving symbolic term is the measured-adder core `(comRVec (gidneyAdderMeasuredPhys dim (n+2))).F`
  (the known measured-adder wall) — with the exact core coefficient `4·m·numWin` (2 lookups + 1 adder
  per window, the adder contributing `2·core.F`; ×2 passes ×numWin ×m).

  NOTE on `h`.  PhysLookupDecomp's DOC says `5·(2^w−1)` but the PROVED lemma `comRVec_mulNLookup_h`
  states `5·(2^w−1)` in its statement — we use the lemma statement verbatim.

  ═══════════════════════ HONEST CLOSURE STATUS (per field) ═══════════════════════════════════════

  • FULLY CLOSED (closed polynomial in m,numWin,w,n  +  4·m·numWin·core.F):  t, h, x, s, meas.
    (For these the lookup field is table-INDEPENDENT and the adder leaves are all closed constants.)

  • FULLY CLOSED after the ROUND-9½ upgrade — table-INDEPENDENT lookup fields substituted explicitly:
    oneQ.  `comRVec_mulNLookup_oneQ = 13·(2^w−1)+2^w` and `comRVec_mulNLookup_idc = 2^w` are BOTH
    table-independent, so `_oneQ_core` (POS `.oneQ` sum − SUB `.idc` sum) collapses to a closed
    polynomial + honest N-dependent marshal/masked-prepare const leaves + `4·m·numWin·core.oneQ`.
    NO `qromTableCnot` term survives.

  • EXPLICIT `qromTableCnot` table-bit `Finset.sum` (+ honest N-dependent adder const leaves):
    cnot, gates.  The `mulNLookup` `.cnot/.gates` base word-CNOT chains
    (`cx_gates_from_indices (wordCnotsAt … (biasedTableValue …))`) are NOW substituted by the proven
    `comRVec_mulNLookup_cnot`/`_gates` lemmas: `(comRVec (mulNLookup …)).cnot = 9·(2^w−1) +
    qromTableCnot …` and `.gates = 22·(2^w−1) + 2^w + qromTableCnot …`.  The table-INDEPENDENT ladder
    constants collapse into the closed polynomial; the ONLY non-arithmetic term left in each summand
    is `qromTableCnot (srcA_idx …) (n+2) (biasedTableValue …pass-table… w i) w 0` — the EXACT
    table-bit sum (a `Finset.sum` of `wordCnotsAt` lengths over the `2^w` leaf table entries;
    computable/explicit, NOT a fabricated integer).  The retained shape is
    `∑_{j<m} (∑_{i<numWin} 2·qromTableCnot_a + ∑_{i<numWin} 2·qromTableCnot_inv)` (the table's window
    arg is the inner index `i`, so it is genuinely `(j,i)`-dependent and the inner `∑_i` is NOT
    collapsible).  The adder's marshal / masked-prepare leaves (`countX/countCNOT/countI
    (flagCompareMarshal …)` / `(prepareMaskedP …)`) are retained honestly (N-dependent constants,
    i,j-INDEPENDENT so they collapse to `2·m·numWin·<leaf>`).

  No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `unsafe`.  Every headline is gated with
  `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Audit.CainXu2026.PhysPreparedCapstone
import FormalRV.Shor.Resource.PhysLookupDecomp
import FormalRV.Shor.Resource.PhysAdderDecomp
import FormalRV.Audit.CainXu2026.PhysResourceVectorHeadline
import FormalRV.Shor.MeasuredAdderCoreWT
import FormalRV.Shor.Resource.PhysMeasuredAdderCount
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.Resource
open FormalRV.Shor.MeasuredQPE
open VerifiedShor
open FormalRV.Shor.GidneyControlledStep (cGcLocalCtrl)
open FormalRV.Shor.FlagComparePhase (flagCompareMarshal)
open FormalRV.Arithmetic.MeasuredAdder (srcA_idx)
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (prepareMaskedP)
open FormalRV.Shor.MeasuredAdderCarryPhys (gidneyAdderMeasuredPhys)

/-! ## §1. Table-INDEPENDENT fields — FULLY CLOSED: `<closed poly> + 4·m·numWin·core.F`. -/

/-- **★ CORE-SUBSTITUTED T-field.** -/
theorem comRVec_cainxu_compiled_t_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
      = 3 * (m - 1) + m * (7 * (n + 1))
        + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
        + 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).t := by
  rw [comRVec_cainxu_compiled_t_gadgets]
  simp only [comRVec_mulNLookup_t, comRVec_mulNAdder_decomp_t_closed,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★ CORE-SUBSTITUTED H-field.** -/
theorem comRVec_cainxu_compiled_h_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
      = 2 * m + m * (2 * (n + 1))
        + m * (2 * numWin) * (10 * (2 ^ w - 1) + (5 * (n + 2) + 16 * (n + 3) + 3))
        + 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).h := by
  rw [comRVec_cainxu_compiled_h_gadgets]
  simp only [comRVec_mulNLookup_h, comRVec_mulNAdder_decomp_h,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★ CORE-SUBSTITUTED S-field.**  Everything is S-free except the two adder cores. -/
theorem comRVec_cainxu_compiled_s_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
      = 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).s := by
  rw [comRVec_cainxu_compiled_s_gadgets]
  simp only [comRVec_mulNLookup_s, comRVec_mulNAdder_decomp_s,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★ CORE-SUBSTITUTED MEAS-field.** -/
theorem comRVec_cainxu_compiled_meas_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
      = m * (2 * numWin) * (2 * (2 ^ w - 1) + (n + 3))
        + 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).meas := by
  rw [comRVec_cainxu_compiled_meas_gadgets]
  simp only [comRVec_mulNLookup_meas, comRVec_mulNAdder_decomp_meas,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★ CORE-SUBSTITUTED X-field.**  The lookup `.x` is CLOSED (`2^w−1`); the adder `.x` retains the
    honest N-dependent marshal leaf `countX (flagCompareMarshal …)`, which is `i,j`-INDEPENDENT and
    hence collapses to a `m·2·numWin·(2·countX(marshal)+1)` multiple — kept exactly, NOT faked. -/
theorem comRVec_cainxu_compiled_x_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
      = 1 + m * 2
        + m * (2 * numWin)
            * (2 * (2 ^ w - 1)
                + ((n + 2)
                    + (2 * Resource.countX
                        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                          (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
                          target_idx
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1)))
        + 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).x := by
  rw [comRVec_cainxu_compiled_x_gadgets]
  simp only [comRVec_mulNLookup_x, comRVec_mulNAdder_decomp_x,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ## §2. Table/const-DEPENDENT fields — closed poly + honest adder const leaves + EXPLICIT
    `qromTableCnot` table-bit sum (cnot/gates) or fully closed (oneQ) + `4·m·numWin·core.F`.

    ‼ HONEST (ROUND-9½ upgrade).  The `mulNLookup` `.cnot/.gates` base word-CNOT chains
    (`cx_gates_from_indices (wordCnotsAt … (biasedTableValue …))`) are now SUBSTITUTED by the proven
    `comRVec_mulNLookup_cnot`/`_gates`: `.cnot = 9·(2^w−1) + qromTableCnot …`,
    `.gates = 22·(2^w−1) + 2^w + qromTableCnot …`.  The table-INDEPENDENT ladder constants collapse
    into the closed polynomial; the ONLY non-arithmetic term surviving under `∑_{j}∑_{i}` is the
    EXACT, computable table-bit `Finset.sum` `qromTableCnot pos (n+2) (biasedTableValue …) w 0` (a
    `∑` of `wordCnotsAt` lengths over the `2^w` leaf table entries — kept verbatim, NOT fabricated).
    The `.oneQ`/`.idc` fields are table-INDEPENDENT (`13·(2^w−1)+2^w` and `2^w`), so `_oneQ_core`
    collapses to a FULLY CLOSED polynomial (no `qromTableCnot`).  The ADDER's per-window `.F` is
    substituted as before: `2·core.F` → `4·m·numWin·core.F`; its `i,j`-independent const/marshal
    leaves collapse to `m·2·numWin·<leaf>`. -/

/-- **★ CORE-SUBSTITUTED CNOT-field — EXPLICIT table-bit form.**  Closed stage poly + `m·2·numWin·
    <adder cnot const leaf incl. honest N-dependent `countCNOT (prepareMaskedP …)` /
    `countCNOT (marshal)`>` + the collapsed lookup ladder constant `m·2·numWin·(2·9·(2^w−1))` + the
    EXPLICIT table-bit lookup sum `∑_{j<m} (∑_{i<numWin} 2·qromTableCnot_a + ∑_{i<numWin}
    2·qromTableCnot_inv)` + `4·m·numWin·core.cnot`.

    The retained lookup CNOT double-sum is now FULLY EXPLICIT: each `(comRVec (mulNLookup …)).cnot`
    is substituted by `comRVec_mulNLookup_cnot` = `9·(2^w−1) + qromTableCnot …`.  The
    table-INDEPENDENT `9·(2^w−1)` ladder constant collapses (via `Finset.sum_const`) into the closed
    polynomial term `m·(2·numWin)·(2·(9·(2^w−1)))`; the ONLY non-arithmetic term left in each summand
    is the honest, computable table-bit `Finset.sum` `qromTableCnot (srcA_idx (cGcLocalCtrl w (n+1)
    numWin)) (n+2) (biasedTableValue …pass-table… (n+1) w i) w 0` — a `Finset.sum` of `wordCnotsAt`
    lengths over the `2^w` leaf table entries (kept verbatim; computable, NOT fabricated).  The two
    passes use the tables `biasedTableValue (cainxuRoutedPower N a m j) …` (a-pass) and
    `biasedTableValue (N − modInv N (a ^ 2^revIndex m j)) …` (inv-pass); the table's window argument
    is the inner index `i`, so both `qromTableCnot` terms genuinely depend on `(j, i)` and the inner
    `∑_{i<numWin}` is NOT collapsible. -/
theorem comRVec_cainxu_compiled_cnot_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
      = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
        -- honest, `i,j`-independent adder-cnot const leaves collapsed over the m·2·numWin windows:
        + m * (2 * numWin)
            * (6 * (n + 2) + (n + 2) + 1
                + 2 * Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                + (48 * (n + 3)
                    + 2 * Resource.countCNOT
                        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1))
        -- collapsed table-INDEPENDENT lookup ladder constant `9·(2^w−1)` over the m·2·numWin windows:
        + m * (2 * numWin) * (2 * (9 * (2 ^ w - 1)))
        -- EXPLICIT table-bit lookup CNOT sum: `qromTableCnot` = `∑` of `wordCnotsAt` lengths over the
        -- `2^w` leaf table entries (computable, table-DEPENDENT, NOT collapsible in `i`):
        + ∑ j ∈ Finset.range m,
            (∑ i ∈ Finset.range numWin,
                2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                    (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                      (cainxuRoutedPower N a m j) N (n + 1) w i) w 0
              + ∑ i ∈ Finset.range numWin,
                2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                    (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                      (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                          (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                      N (n + 1) w i) w 0)
        + 4 * m * numWin
            * (comRVec (gidneyAdderMeasuredPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).cnot := by
  rw [comRVec_cainxu_compiled_cnot_gadgets]
  simp only [comRVec_mulNAdder_decomp_cnot, comRVec_mulNLookup_cnot, mul_add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★ CORE-SUBSTITUTED GATES-field — EXPLICIT table-bit form.**  Mirrors the gadget `POS − SUB`
    (honest Nat truncated subtraction of the erased base-identity count).  In BOTH the positive gate
    sum AND the subtracted `idc` sum the adder decomp is substituted (const/marshal leaves collapse
    over `m·2·numWin` windows; `2·core.F` collapses to `4·m·numWin·core.F`).  The lookup `.gates` is
    now substituted by `comRVec_mulNLookup_gates = 22·(2^w−1) + 2^w + qromTableCnot …` (inline in the
    positive sum, leaving the EXPLICIT computable table-bit `qromTableCnot` `Finset.sum` — the ONLY
    non-arithmetic term); the subtracted lookup `.idc` is substituted by
    `comRVec_mulNLookup_idc = 2^w` (table-INDEPENDENT, so the subtracted sum is fully closed).  The
    two lookup sums are thus EXPLICIT (no `comRVec (mulNLookup …)` term remains). -/
theorem comRVec_cainxu_compiled_gates_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
      = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
            + (m * (2 * numWin)
                * ((15 * (n + 2) + 1) + (1 + 5 * (n + 2)) + 1 + 2 * (n + 3)
                    + (120 * (n + 3)
                        + 2 * Resource.countX
                            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                        + 2 * Resource.countI
                            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                        + 2 * Resource.countCNOT
                            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 5))
              -- EXPLICIT table-bit lookup GATES sum (`comRVec_mulNLookup_gates` substituted inline):
              + (∑ j ∈ Finset.range m,
                  (∑ i ∈ Finset.range numWin,
                      2 * (22 * (2 ^ w - 1) + 2 ^ w
                          + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                              (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                (cainxuRoutedPower N a m j) N (n + 1) w i) w 0)
                    + ∑ i ∈ Finset.range numWin,
                      2 * (22 * (2 ^ w - 1) + 2 ^ w
                          + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                              (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                                    (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                                N (n + 1) w i) w 0))))
              + 4 * m * numWin
                  * (comRVec (gidneyAdderMeasuredPhys
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      (n + 2))).gates)
          + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
        - (3 + (m * 9
            + (m * (2 * numWin)
                * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                    + 2 * Resource.countI
                        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
              -- EXPLICIT lookup IDC sum (`comRVec_mulNLookup_idc = 2^w` substituted inline):
              + (∑ _j ∈ Finset.range m,
                  (∑ _i ∈ Finset.range numWin,
                      2 * (2 ^ w)
                    + ∑ _i ∈ Finset.range numWin,
                      2 * (2 ^ w)))
              + 4 * m * numWin
                  * (comRVec (gidneyAdderMeasuredPhys
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      (n + 2))).idc))) := by
  rw [comRVec_cainxu_compiled_gates_gadgets]
  simp only [comRVec_mulNAdder_decomp_gates, comRVec_mulNAdder_decomp_idc,
    comRVec_mulNLookup_gates, comRVec_mulNLookup_idc,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add]
  ring_nf

/-- **★ CORE-SUBSTITUTED ONE-Q-field — EXPLICIT, table-INDEPENDENT.**  Same `POS − SUB` shape as
    `gates`; the adder decomp is substituted in both the positive `oneQ` sum and the subtracted `idc`
    sum (const/marshal leaves collapse over `m·2·numWin` windows; `2·core.F` → `4·m·numWin·core.F`).
    The lookup `.oneQ`/`.idc` are BOTH table-INDEPENDENT — `comRVec_mulNLookup_oneQ =
    13·(2^w−1)+2^w` and `comRVec_mulNLookup_idc = 2^w` — substituted inline; the summands become
    constant in `i,j`, so the whole field is a FULLY CLOSED polynomial (no `qromTableCnot` term). -/
theorem comRVec_cainxu_compiled_oneQ_core (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
      = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
            + (m * (2 * numWin)
                * ((9 * (n + 2) + 1) + (1 + 4 * (n + 2))
                    + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                    + (72 * (n + 3)
                        + 2 * Resource.countX
                            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                        + 2 * Resource.countI
                            (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 4))
              -- EXPLICIT lookup ONE-Q sum (`comRVec_mulNLookup_oneQ = 13·(2^w−1)+2^w`, table-INDEP,
              -- substituted inline; the summand is now constant in `i,j`):
              + (∑ _j ∈ Finset.range m,
                  (∑ _i ∈ Finset.range numWin,
                      2 * (13 * (2 ^ w - 1) + 2 ^ w)
                    + ∑ _i ∈ Finset.range numWin,
                      2 * (13 * (2 ^ w - 1) + 2 ^ w))))
              + 4 * m * numWin
                  * (comRVec (gidneyAdderMeasuredPhys
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      (n + 2))).oneQ)
          + (3 * (m * (m - 1) / 2) + m + 2))
        - (3 + (m * 9
            + (m * (2 * numWin)
                * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                    + 2 * Resource.countI
                        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
              -- EXPLICIT lookup IDC sum (`comRVec_mulNLookup_idc = 2^w` substituted inline):
              + (∑ _j ∈ Finset.range m,
                  (∑ _i ∈ Finset.range numWin,
                      2 * (2 ^ w)
                    + ∑ _i ∈ Finset.range numWin,
                      2 * (2 ^ w))))
              + 4 * m * numWin
                  * (comRVec (gidneyAdderMeasuredPhys
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      (n + 2))).idc)) := by
  rw [comRVec_cainxu_compiled_oneQ_gadgets]
  simp only [comRVec_mulNAdder_decomp_oneQ, comRVec_mulNAdder_decomp_idc,
    comRVec_mulNLookup_oneQ, comRVec_mulNLookup_idc,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add]
  ring_nf

/-! ## §3. NOTE on `idc` and the table-bit lookup expression.

    • `idc` (compiled).  The IDENTITY-erased circuit has `(comRVec (comEraseId …)).idc = 0`
      (`comRVec_cainxu_compiled_idc` in `PhysResourceVectorHeadline` — the erasure removes every base
      identity).  There is therefore NO gadget-level `_idc_gadgets` sum to substitute into, and a
      `_idc_core` would be the trivial `0 = 0`.  So `idc` is FULLY CLOSED (`= 0`) already and carries
      NO measured-adder core term; we do not restate it.

    • The lookup `.cnot/.gates/.oneQ` table-bit expression (ROUND-9½ upgrade).  `PhysLookupDecomp`
      NOW proves the explicit table-bit lemmas `comRVec_mulNLookup_cnot`
      (`= 9·(2^w−1) + qromTableCnot …`), `comRVec_mulNLookup_gates`
      (`= 22·(2^w−1) + 2^w + qromTableCnot …`), `comRVec_mulNLookup_oneQ` (`= 13·(2^w−1) + 2^w`,
      table-INDEP) and `comRVec_mulNLookup_idc` (`= 2^w`, table-INDEP), where
      `qromTableCnot pos W T d base := ∑_{β<2^d} (wordCnotsAt pos W (T (base+β))).length` is the EXACT
      table-bit sum (a `Finset.sum` of `wordCnotsAt` lengths over the `2^w` leaf table entries —
      computable/explicit, NOT a fabricated integer).  These are substituted into `_cnot_core` /
      `_gates_core` / `_oneQ_core` above: `cnot`/`gates` retain the EXPLICIT double-sum
      `∑_{j<m} (∑_{i<numWin} 2·qromTableCnot_a + ∑_{i<numWin} 2·qromTableCnot_inv)` (kept verbatim,
      the only non-arithmetic term besides `core.F`); `oneQ` collapses to a fully closed polynomial
      (both `.oneQ` and `.idc` are table-INDEPENDENT).  NO `comRVec (mulNLookup …)` term survives. -/

/-! ## §4. `#verify_clean` gates — every CORE-SUBSTITUTED field is axiom-clean
    (⊆ {propext, Classical.choice, Quot.sound}). -/

#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_t_core       -- FULLY closed poly + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_h_core       -- FULLY closed poly + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_s_core       -- FULLY closed (only core)
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_meas_core    -- FULLY closed poly + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_x_core       -- closed + honest countX(marshal) + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_cnot_core    -- closed + honest leaves + EXPLICIT qromTableCnot sum + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_gates_core   -- closed + honest leaves + EXPLICIT qromTableCnot sum + closed idc + core
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_oneQ_core    -- FULLY closed poly (table-INDEP lookup) + honest leaves + core

/-! ## §5. ★★★ THE ROUND-9 FINAL LEDGER.

    THE ROUND-9 FINAL LEDGER — the entire compiled Cain/Xu physical Shor circuit's correctness
    (factoring `≥ κ/(log₂N)⁴`), well-typedness, support/ambient width, and EVERY resource field
    (`T, CNOT, H, X, S, meas, oneQ, gates, qubits`) — reduced to the SINGLE measured-adder-core
    obligation `hcore : BaseComWellTyped (gidneyAdderMeasuredPhys ((n+1)+cGcPhysAnc w (n+1)) (n+2))`.

    The `t/h/s/meas/oneQ` fields are FULLY CLOSED polynomials `+ 4·m·numWin·core.F` (`oneQ` closed
    after the ROUND-9½ substitution of the table-INDEPENDENT lookup `.oneQ`/`.idc`); `cnot/gates` are
    closed polynomials + EXPLICIT `qromTableCnot` table-bit `Finset.sum`s (each a `∑` of `wordCnotsAt`
    lengths over the `2^w` leaf table entries — computable, NOT `comRVec (mulNLookup …)`) + honest
    N-dependent marshal/masked-prepare const leaves `+ 4·m·numWin·core.F`; the SOLE genuinely-symbolic
    term everywhere is `comRVec (gidneyAdderMeasuredPhys …)`.  The `x` field is closed + honest
    `countX(marshal)` + core.

    Semantics (A)/(B), the physical resource-vector identity (C), well-typedness (D), the
    support-width bound (F), and the ambient-width (qubit) equation (G) come straight from
    `cainxu_compiled_audit_ledger_of_gidneyAdderCore_wt` / `comRVec_cainxu_compiled_ambientWidth`;
    the (E-*) per-field conjuncts are the CORE-SUBSTITUTED explicit `_core` equations from §1–§2
    above (the ledger's own nested-gadget `.t/.cnot/.gates` sum-forms are DISCARDED in favour of
    these explicit, core-collapsed identities).

    The ONLY hypothesis about any measured gadget is `hcore`; there is NO `hlk`/`hadd`/`hpass`/
    `hstages`/`hwin` — the two `mulNLookup` families and the shared measured adder family are all
    discharged internally by the ledger, leaving `hcore` as the sole genuinely-deep obligation. -/
theorem cainxu_compiled_core_ledger
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hcore : BaseComWellTyped
      (FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))) :
    -- (A) SEMANTIC — factoring density of the identity-erased COMPILED circuit from |0…0⟩:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
            (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros
            (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (B) a nontrivial factor exists:
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) PHYSICAL RESOURCE VECTOR = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))))).physical
    -- (D) WELL-TYPEDNESS of the compiled circuit:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
    -- (E-T) CORE-SUBSTITUTED T-field (closed poly + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
          + 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).t
    -- (E-CNOT) CORE-SUBSTITUTED CNOT-field (closed poly + honest const leaves + EXPLICIT qromTableCnot sum + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
        = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
          + m * (2 * numWin)
              * (6 * (n + 2) + (n + 2) + 1
                  + 2 * Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  + (48 * (n + 3)
                      + 2 * Resource.countCNOT
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1))
          + m * (2 * numWin) * (2 * (9 * (2 ^ w - 1)))
          + ∑ j ∈ Finset.range m,
              (∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (cainxuRoutedPower N a m j) N (n + 1) w i) w 0
                + ∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                            (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N (n + 1) w i) w 0)
          + 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).cnot
    -- (E-H) CORE-SUBSTITUTED H-field (closed poly + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
        = 2 * m + m * (2 * (n + 1))
          + m * (2 * numWin) * (10 * (2 ^ w - 1) + (5 * (n + 2) + 16 * (n + 3) + 3))
          + 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).h
    -- (E-X) CORE-SUBSTITUTED X-field (closed + honest countX(marshal) + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
        = 1 + m * 2
          + m * (2 * numWin)
              * (2 * (2 ^ w - 1)
                  + ((n + 2)
                      + (2 * Resource.countX
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
                            target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1)))
          + 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).x
    -- (E-S) CORE-SUBSTITUTED S-field (only core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
        = 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).s
    -- (E-MEAS) CORE-SUBSTITUTED MEAS-field (closed poly + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
        = m * (2 * numWin) * (2 * (2 ^ w - 1) + (n + 3))
          + 4 * m * numWin
              * (comRVec (gidneyAdderMeasuredPhys
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))).meas
    -- (E-ONEQ) CORE-SUBSTITUTED ONE-Q-field (FULLY closed poly, table-INDEP lookup + honest leaves + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
        = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
              + (m * (2 * numWin)
                  * ((9 * (n + 2) + 1) + (1 + 4 * (n + 2))
                      + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + (72 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 4))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w))))
                + 4 * m * numWin
                    * (comRVec (gidneyAdderMeasuredPhys
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        (n + 2))).oneQ)
            + (3 * (m * (m - 1) / 2) + m + 2))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w))))
                + 4 * m * numWin
                    * (comRVec (gidneyAdderMeasuredPhys
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        (n + 2))).idc))
    -- (E-GATES) CORE-SUBSTITUTED GATES-field (closed + honest leaves + EXPLICIT qromTableCnot sum + closed idc + core):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
        = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
              + (m * (2 * numWin)
                  * ((15 * (n + 2) + 1) + (1 + 5 * (n + 2)) + 1 + 2 * (n + 3)
                      + (120 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countCNOT
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 5))
                + (∑ j ∈ Finset.range m,
                    (∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (cainxuRoutedPower N a m j) N (n + 1) w i) w 0)
                      + ∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                                      (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                                  N (n + 1) w i) w 0))))
                + 4 * m * numWin
                    * (comRVec (gidneyAdderMeasuredPhys
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        (n + 2))).gates)
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)))
                + 4 * m * numWin
                    * (comRVec (gidneyAdderMeasuredPhys
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        (n + 2))).idc)))
    -- (F) SUPPORT-WIDTH BOUND:
    ∧ comSupportWidth (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        ≤ m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
    -- (G) AMBIENT-WIDTH (qubits) — the recorded ambient register width:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).ambientWidth
        = m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) := by
  obtain ⟨hA, hB, hC, hD, _, _, _, hF⟩ :=
    cainxu_compiled_audit_ledger_of_gidneyAdderCore_wt
      w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hcore
  exact ⟨hA, hB, hC, hD,
    comRVec_cainxu_compiled_t_core w n numWin N a m,
    comRVec_cainxu_compiled_cnot_core w n numWin N a m,
    comRVec_cainxu_compiled_h_core w n numWin N a m,
    comRVec_cainxu_compiled_x_core w n numWin N a m,
    comRVec_cainxu_compiled_s_core w n numWin N a m,
    comRVec_cainxu_compiled_meas_core w n numWin N a m,
    comRVec_cainxu_compiled_oneQ_core w n numWin N a m,
    comRVec_cainxu_compiled_gates_core w n numWin N a m,
    hF,
    comRVec_cainxu_compiled_ambientWidth w n numWin N a m⟩

#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_core_ledger

/-! ## §6. ★★★ THE UNCONDITIONAL FINAL LEDGER.

    The ROUND-9 final ledger `cainxu_compiled_core_ledger` still carried ONE hypothesis, `hcore`
    (the measured-adder-core well-typedness), and every `E-*` resource field still referenced the
    genuinely-symbolic term `(comRVec (gidneyAdderMeasuredPhys ((n+1)+cGcPhysAnc w (n+1)) (n+2))).F`.

    Both are now DISCHARGED:
      • `hcore` is proved internally by `baseComWellTyped_gidneyAdderMeasuredPhys` at the physical
        stage width (the dim bound `adder_n_qubits (n+2) ≤ (n+1)+cGcPhysAnc w (n+1)` is an `omega`
        consequence of the layout defs, exactly as the ledger discharges it at PhysPreparedCapstone);
      • every core `.F` sub-term is SUBSTITUTED by its closed value from the proven
        `comRVec_gidneyAdderMeasuredPhys_<F>` corollaries:
            `.t = 7·(n+2)`, `.s = 0`, `.h = 5·(n+2)`, `.x = 3·(n+2)`, `.idc = 1`,
            `.cnot = 14·n+22`, `.oneQ = 15·n+31`, `.gates = 29·n+53`, `.meas = n+2`.

    The result is UNCONDITIONAL (no `hcore`) and CORE-FREE: the RHS of every `E-*` field is a fully
    explicit expression — closed polynomial in `m, numWin, w, n` + the `qromTableCnot` table-bit
    `Finset.sum`s (cnot/gates only) + honest N-dependent marshal/masked-prepare leaves. NO
    `comRVec (gidneyAdderMeasuredPhys …)` term survives anywhere in the statement. -/
theorem cainxu_compiled_unconditional_ledger
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- (A) SEMANTIC — factoring density of the identity-erased COMPILED circuit from |0…0⟩:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
            (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros
            (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (B) a nontrivial factor exists:
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) PHYSICAL RESOURCE VECTOR = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))))).physical
    -- (D) WELL-TYPEDNESS of the compiled circuit:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
    -- (E-T) UNCONDITIONAL CORE-SUBSTITUTED T-field (fully closed poly, core .t = 7·(n+2)):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
          + 4 * m * numWin * (7 * (n + 2))
    -- (E-CNOT) UNCONDITIONAL CORE-SUBSTITUTED CNOT-field (closed poly + honest leaves + EXPLICIT qromTableCnot sum, core .cnot = 14·n+22):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
        = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
          + m * (2 * numWin)
              * (6 * (n + 2) + (n + 2) + 1
                  + 2 * Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  + (48 * (n + 3)
                      + 2 * Resource.countCNOT
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1))
          + m * (2 * numWin) * (2 * (9 * (2 ^ w - 1)))
          + ∑ j ∈ Finset.range m,
              (∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (cainxuRoutedPower N a m j) N (n + 1) w i) w 0
                + ∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                            (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N (n + 1) w i) w 0)
          + 4 * m * numWin * (14 * n + 22)
    -- (E-H) UNCONDITIONAL CORE-SUBSTITUTED H-field (fully closed poly, core .h = 5·(n+2)):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
        = 2 * m + m * (2 * (n + 1))
          + m * (2 * numWin) * (10 * (2 ^ w - 1) + (5 * (n + 2) + 16 * (n + 3) + 3))
          + 4 * m * numWin * (5 * (n + 2))
    -- (E-X) UNCONDITIONAL CORE-SUBSTITUTED X-field (closed + honest countX(marshal), core .x = 3·(n+2)):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
        = 1 + m * 2
          + m * (2 * numWin)
              * (2 * (2 ^ w - 1)
                  + ((n + 2)
                      + (2 * Resource.countX
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
                            target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1)))
          + 4 * m * numWin * (3 * (n + 2))
    -- (E-S) UNCONDITIONAL CORE-SUBSTITUTED S-field (core .s = 0):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
        = 4 * m * numWin * 0
    -- (E-MEAS) UNCONDITIONAL CORE-SUBSTITUTED MEAS-field (closed poly, core .meas = n+2):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
        = m * (2 * numWin) * (2 * (2 ^ w - 1) + (n + 3))
          + 4 * m * numWin * (n + 2)
    -- (E-ONEQ) UNCONDITIONAL CORE-SUBSTITUTED ONE-Q-field (fully closed poly, core .oneQ = 15·n+31, core .idc = 1):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
        = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
              + (m * (2 * numWin)
                  * ((9 * (n + 2) + 1) + (1 + 4 * (n + 2))
                      + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + (72 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 4))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w))))
                + 4 * m * numWin * (15 * n + 31))
            + (3 * (m * (m - 1) / 2) + m + 2))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w))))
                + 4 * m * numWin * 1))
    -- (E-GATES) UNCONDITIONAL CORE-SUBSTITUTED GATES-field (closed + honest leaves + EXPLICIT qromTableCnot sum, core .gates = 29·n+53, core .idc = 1):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
        = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
              + (m * (2 * numWin)
                  * ((15 * (n + 2) + 1) + (1 + 5 * (n + 2)) + 1 + 2 * (n + 3)
                      + (120 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countCNOT
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 5))
                + (∑ j ∈ Finset.range m,
                    (∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (cainxuRoutedPower N a m j) N (n + 1) w i) w 0)
                      + ∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                                      (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                                  N (n + 1) w i) w 0))))
                + 4 * m * numWin * (29 * n + 53))
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)))
                + 4 * m * numWin * 1)))
    -- (F) SUPPORT-WIDTH BOUND:
    ∧ comSupportWidth (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        ≤ m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
    -- (G) AMBIENT-WIDTH (qubits):
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).ambientWidth
        = m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) := by
  -- discharge `hcore` internally at the physical stage width:
  have hcore : BaseComWellTyped
      (FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2)) :=
    FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyAdderMeasuredPhys
      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) n
      (by simp only [adder_n_qubits, FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc,
            FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysScratch,
            FormalRV.Shor.GidneyControlledInPlace.cGcAnc]
          omega)
  -- obtain the conditional core ledger, then substitute every core `.F` by its closed value:
  obtain ⟨hA, hB, hC, hD, hT, hCNOT, hH, hX, hS, hMEAS, hONEQ, hGATES, hF, hG⟩ :=
    cainxu_compiled_core_ledger w n numWin N a ainv0 r m
      hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hcore
  refine ⟨hA, hB, hC, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hG⟩
  · rw [hT, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t]
  · rw [hCNOT, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_cnot]
  · rw [hH, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_h]
  · rw [hX, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_x]
  · rw [hS, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_s]
  · rw [hMEAS, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_meas]
  · rw [hONEQ, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_oneQ,
        FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_idc]
  · rw [hGATES, FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_gates,
        FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_idc]

#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_unconditional_ledger

/-! ## §5½. ★★★ THE UNCONDITIONAL FINAL LEDGER — **ALL FIELDS** (idc + otherOneQ added).

    `cainxu_compiled_unconditional_ledger` above already carries `T, CNOT, H, X, S, meas, oneQ, gates`
    plus semantics (A/B), the physical resource-vector identity (C), well-typedness (D), the
    support-width bound (F) and the ambient-width / `qubits` equation (G).  The ONLY two `RVec`
    fields it did not restate explicitly are the identity count `idc` and the arbitrary-rotation
    residual `otherOneQ := oneQ − (t + s + h + x + idc)`.  This companion adds BOTH as explicit
    conjuncts so that EVERY `RVec` projection is LITERALLY present:

      • (E-IDC) `.idc = 0` — the compiled circuit is identity-erased (`comEraseId`), so the physical
        projection zeroes `idc` (`comRVec_cainxu_compiled_idc`).
      • (E-OTHERQ) `RVec.otherOneQ … = <oneQ closed RHS> − (<t> + <s> + <h> + <x>)` — the honest
        arbitrary-rotation residual, given as the CORE-FREE closed expression: `otherOneQ`'s definition
        `oneQ − (t + s + h + x + idc)` with `idc = 0` dropped and each of `oneQ,t,s,h,x` substituted by
        its exact UNCONDITIONAL closed value (from the `E-*` conjuncts of the ledger above).  Fully
        explicit — closed polynomial in `m,numWin,w,n` + honest N-dependent marshal/masked-prepare
        leaves; NO `comRVec (gidneyAdderMeasuredPhys …)` core term survives.

    Together with the fields already in `cainxu_compiled_unconditional_ledger`, the tuple therefore
    exposes EVERY resource field: `T, CNOT, H, X, S, meas, oneQ, gates, idc, otherOneQ, qubits`. -/
theorem cainxu_compiled_unconditional_ledger_full
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- the ENTIRE unconditional ledger (A/B/C/D + T,CNOT,H,X,S,meas,oneQ,gates + F + qubits):
    (factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
            (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros
            (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1)
              (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom
                      (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))))).physical
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
          + 4 * m * numWin * (7 * (n + 2))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
        = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
          + m * (2 * numWin)
              * (6 * (n + 2) + (n + 2) + 1
                  + 2 * Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                  + (48 * (n + 3)
                      + 2 * Resource.countCNOT
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1))
          + m * (2 * numWin) * (2 * (9 * (2 ^ w - 1)))
          + ∑ j ∈ Finset.range m,
              (∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (cainxuRoutedPower N a m j) N (n + 1) w i) w 0
                + ∑ i ∈ Finset.range numWin,
                  2 * qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                      (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                            (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N (n + 1) w i) w 0)
          + 4 * m * numWin * (14 * n + 22)
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
        = 2 * m + m * (2 * (n + 1))
          + m * (2 * numWin) * (10 * (2 ^ w - 1) + (5 * (n + 2) + 16 * (n + 3) + 3))
          + 4 * m * numWin * (5 * (n + 2))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
        = 1 + m * 2
          + m * (2 * numWin)
              * (2 * (2 ^ w - 1)
                  + ((n + 2)
                      + (2 * Resource.countX
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
                            target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 1)))
          + 4 * m * numWin * (3 * (n + 2))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
        = 4 * m * numWin * 0
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
        = m * (2 * numWin) * (2 * (2 ^ w - 1) + (n + 3))
          + 4 * m * numWin * (n + 2)
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
        = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
              + (m * (2 * numWin)
                  * ((9 * (n + 2) + 1) + (1 + 4 * (n + 2))
                      + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + (72 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 4))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w))))
                + 4 * m * numWin * (15 * n + 31))
            + (3 * (m * (m - 1) / 2) + m + 2))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w))))
                + 4 * m * numWin * 1))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
        = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
              + (m * (2 * numWin)
                  * ((15 * (n + 2) + 1) + (1 + 5 * (n + 2)) + 1 + 2 * (n + 3)
                      + (120 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countCNOT
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 5))
                + (∑ j ∈ Finset.range m,
                    (∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (cainxuRoutedPower N a m j) N (n + 1) w i) w 0)
                      + ∑ i ∈ Finset.range numWin,
                        2 * (22 * (2 ^ w - 1) + 2 ^ w
                            + qromTableCnot (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
                                (FormalRV.Shor.GidneyCheapModMul.biasedTableValue
                                  (N - FormalRV.BQAlgo.MultiplierInstances.modInv N
                                      (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                                  N (n + 1) w i) w 0))))
                + 4 * m * numWin * (29 * n + 53))
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)))
                + 4 * m * numWin * 1)))
    ∧ comSupportWidth (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        ≤ m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).ambientWidth
        = m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
    -- (E-IDC) IDENTITY count of the identity-erased compiled circuit — FULLY CLOSED `= 0`:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).idc = 0
    -- (E-OTHERQ) ARBITRARY-ROTATION residual `otherOneQ = oneQ − (t + s + h + x + idc)` — the
    -- CORE-FREE closed value (each of oneQ,t,s,h,x substituted by its unconditional closed form;
    -- `idc = 0` dropped):
    ∧ RVec.otherOneQ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))))
        = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
              + (m * (2 * numWin)
                  * ((9 * (n + 2) + 1) + (1 + 4 * (n + 2))
                      + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + (72 * (n + 3)
                          + 2 * Resource.countX
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                          + 2 * Resource.countI
                              (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) + 4))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (13 * (2 ^ w - 1) + 2 ^ w))))
                + 4 * m * numWin * (15 * n + 31))
            + (3 * (m * (m - 1) / 2) + m + 2))
          - (3 + (m * 9
              + (m * (2 * numWin)
                  * (2 + 2 * Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
                      + 2 * Resource.countI
                          (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                            (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))))
                + (∑ _j ∈ Finset.range m,
                    (∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w)
                      + ∑ _i ∈ Finset.range numWin,
                        2 * (2 ^ w))))
                + 4 * m * numWin * 1))
          - ((3 * (m - 1) + m * (7 * (n + 1))
                + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
                + 4 * m * numWin * (7 * (n + 2)))
              + 4 * m * numWin * 0
              + (2 * m + m * (2 * (n + 1))
                + m * (2 * numWin) * (10 * (2 ^ w - 1) + (5 * (n + 2) + 16 * (n + 3) + 3))
                + 4 * m * numWin * (5 * (n + 2)))
              + (1 + m * 2
                + m * (2 * numWin)
                    * (2 * (2 ^ w - 1)
                        + ((n + 2)
                            + (2 * Resource.countX
                                (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
                                  (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
                                  target_idx
                                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
                              + 1)))
                + 4 * m * numWin * (3 * (n + 2)))) := by
  refine ⟨cainxu_compiled_unconditional_ledger w n numWin N a ainv0 r m
      hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood, ?_, ?_⟩
  · -- (E-IDC): `idc = 0`
    exact comRVec_cainxu_compiled_idc w n numWin N a m
  · -- (E-OTHERQ): unfold the definition, substitute the closed field values.
    obtain ⟨_, _, _, _, hT, _, hH, hX, hS, _, hONEQ, _, _, _⟩ :=
      cainxu_compiled_unconditional_ledger w n numWin N a ainv0 r m
        hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood
    have hIDC : (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).idc = 0 :=
      comRVec_cainxu_compiled_idc w n numWin N a m
    unfold RVec.otherOneQ
    rw [hONEQ, hT, hS, hH, hX, hIDC]
    -- the definition carries a trailing `+ idc = + 0`; the RHS drops it:
    simp only [Nat.add_zero]

#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_unconditional_ledger_full

/-! ## §6. ★ LEDGER-INSTANCE LEAF VALUES — the honest data-dependent leaf residuals of the ledger,
    substituted at their EXACT ledger arguments (`W = n+2`, marshal `C = 2^(n+2)−N`, masked-prepare
    `p = N`).  These turn the ledger's remaining honest leaf symbols into their exact closed /
    population-count expressions.  ‼ LABELS below distinguish SINGLE-INTEGER from EXACT-BIT-EXPRESSION
    (data-dependent) leaves.  The population count `bitCountBelow` is the genuine, computable bit
    count (no fabricated integer where the count is truly bit-pattern-dependent). -/

/-- **★ Marshal `countCNOT` at the ledger instance — SINGLE CLOSED INTEGER `= 10·(n+2) + 9`.**
    The compiled ledger's `countCNOT (flagCompareMarshal (n+2) …)` leaf is a fixed integer in `n`. -/
theorem ledger_countCNOT_flagCompareMarshal (w n numWin N : Nat) (anc : Nat) :
    Resource.countCNOT
        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx anc)
      = 10 * (n + 2) + 9 :=
  FormalRV.Shor.Resource.countCNOT_flagCompareMarshal (n + 2) (2 ^ (n + 2) - N) _ _ anc

/-- **★ Marshal `countX` at the ledger instance — EXACT, DATA-DEPENDENT (population count of
    `2^(n+2)−N`).**  `= 2·bitCountBelow (2^(n+2)−N) (n+3) + 2·(n+3) + 1`.  NOT a single integer: the
    `2·bitCountBelow …` term is the population count of the add-constant `C = 2^(n+2)−N` and depends
    on the bit pattern of the modulus `N`. -/
theorem ledger_countX_flagCompareMarshal (w n numWin N : Nat) (anc : Nat) :
    Resource.countX
        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx anc)
      = 2 * FormalRV.Shor.Resource.bitCountBelow (2 ^ (n + 2) - N) (n + 3)
        + 2 * (n + 3) + 1 :=
  FormalRV.Shor.Resource.countX_flagCompareMarshal (n + 2) (2 ^ (n + 2) - N) _ _ anc

/-- **★ Marshal `countI` at the ledger instance — EXACT, DATA-DEPENDENT (population count of
    `2^(n+2)−N`).**  `= 10 + 2·((n+3) − bitCountBelow (2^(n+2)−N) (n+3))`.  NOT a single integer. -/
theorem ledger_countI_flagCompareMarshal (w n numWin N : Nat) (anc : Nat) :
    Resource.countI
        (flagCompareMarshal (n + 2) (2 ^ (n + 2) - N)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx anc)
      = 10 + 2 * ((n + 3) - FormalRV.Shor.Resource.bitCountBelow (2 ^ (n + 2) - N) (n + 3)) :=
  FormalRV.Shor.Resource.countI_flagCompareMarshal (n + 2) (2 ^ (n + 2) - N) _ _ anc

/-- **★ Masked-prepare `countCNOT` at the ledger instance — EXACT, DATA-DEPENDENT (population count
    of `N`).**  `= bitCountBelow N (n+2)`.  NOT a single integer: one `CX` per set bit of the modulus
    `N` below `n+2`. -/
theorem ledger_countCNOT_prepareMaskedP (n N : Nat) :
    Resource.countCNOT (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
      = FormalRV.Shor.Resource.bitCountBelow N (n + 2) :=
  FormalRV.Shor.Resource.countCNOT_prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N

/-- **★ Masked-prepare `countI` at the ledger instance — EXACT, DATA-DEPENDENT (population count of
    `N`).**  `= 1 + ((n+2) − bitCountBelow N (n+2))`.  NOT a single integer. -/
theorem ledger_countI_prepareMaskedP (n N : Nat) :
    Resource.countI (prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N)
      = 1 + ((n + 2) - FormalRV.Shor.Resource.bitCountBelow N (n + 2)) :=
  FormalRV.Shor.Resource.countI_prepareMaskedP (adder_n_qubits (n + 2)) (n + 2) N

#verify_clean FormalRV.Audit.CainXu2026.ledger_countCNOT_flagCompareMarshal  -- = 10·(n+2)+9 (SINGLE INTEGER)
#verify_clean FormalRV.Audit.CainXu2026.ledger_countX_flagCompareMarshal     -- EXACT, data-dependent (popcount 2^(n+2)−N)
#verify_clean FormalRV.Audit.CainXu2026.ledger_countI_flagCompareMarshal     -- EXACT, data-dependent (popcount 2^(n+2)−N)
#verify_clean FormalRV.Audit.CainXu2026.ledger_countCNOT_prepareMaskedP      -- EXACT, data-dependent (popcount N)
#verify_clean FormalRV.Audit.CainXu2026.ledger_countI_prepareMaskedP         -- EXACT, data-dependent (popcount N)

end FormalRV.Audit.CainXu2026
