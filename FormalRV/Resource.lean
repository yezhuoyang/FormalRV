/-
  FormalRV.Resource — the SEPARATE, INDEPENDENT resource-counting system.

  ## Why a separate folder

  A resource count must be an honest tree-walk over a syntactic object and
  NOTHING else.  Everything in this folder imports ONLY the circuit IRs (`Gate`,
  `BaseUCom`, …) — never the gadget constructors and never the correctness
  proofs.  Because the counters live in their own world, a resource theorem
  `countT (gadget n) = 14·n` cannot fudge the count: the number is forced by the
  syntax tree, and a skeptic can `#eval` the counter on a constructed circuit to
  check it WITHOUT reading any proof.

  ## The verification shape this enforces

  Each verified resource claim carries a TRIPLE: (1) a concrete syntactic object
  (or a generator that builds it), (2) a proof it is semantically correct against
  the spec, and (3) a proof that THESE counters, applied to THAT object, equal the
  closed form.  No formula like `3n` is ever asserted without a real object behind
  it.  The per-gadget count THEOREMS (item 3) live with their gadget (e.g.
  `Arithmetic/Cuccaro/CuccaroAdderResource.lean`, `QFT/IQFTResource.lean`); this
  folder owns the COUNTERS they use.

  ## Contents
    • `GateCount`       — TIME `countT` / `countCNOT` / `countToffoli` / `countX` /
                          `gateCount` / `depth` + SPACE `width`, on the reversible
                          `Gate` IR (with bridges to the legacy `Gate.tcount` / `gcount`).
    • `UComCount`       — TIME `gateCountU` / `cnotCountU` / `oneQCountU` + SPACE
                          `widthU`, on the unitary `BaseUCom` IR (the QFT/QPE
                          counters — previously ABSENT).
    • `UComCombinators` — count laws for the core combinators (`SWAP`, `CCX`,
                          `controlled_R`, `control`, `npar`, `npar_H`) — what lets
                          a structured circuit's count reduce to its parts'.
    • `Interface`       — the `HasResourceCount` typeclass unifying the IRs
                          (`cnot`, `gates` = time; `qubits` = space).
    • `QECCircuitCount` — TIME `cxCountC` / `measCountC` / `prepCountC` /
                          `opCountC` + SPACE `widthC`, on the QEC physical-
                          circuit IR (`QEC/Circuit/PhysCircuit.lean`) — the
                          layer at which syndrome/surgery-ancilla overhead is
                          explicit in the syntax tree and therefore counted.

  Per-gadget closed-form count theorems live with their gadgets:
  `Arithmetic/*Resource*.lean` (Gate IR), `QFT/IQFTCount.lean` (the inverse QFT:
  CNOTs = 3⌊n/2⌋+n(n−1), qubits = n), `QPE/QPECount.lean` (QPE over a black-box
  oracle), `QEC/Circuit/ExtractionCount.lean` (the compiled syndrome-extraction
  circuit of a surgery gadget: width = `surgeryPhysQubits`, CNOTs =
  `surgeryCNOTs`, measurements = `surgeryMeasPerRound`/`surgeryTotalMeas`).

    • `SysCallCount`    — the SYSTEM (L4) layer, on `List SysCall`:
                          TIME `wallclockUs` / `totalBusyUs` + per-kind op
                          counters (`countGate2q`, `countMeasure`,
                          `countDecode`, `countMagicReq`, …); SPACE
                          `qubitFootprint` / `peakSiteOccupancy` (sites via
                          `syscall_acts_on`); channel ids `decodeIds` /
                          `pfuCorrs`; syndrome volume `syndromeBitsTotal`.
                          Consumers re-pointed to these (the wallclock alias
                          `scheduleWallclockUs`, `resourceOfSysCalls`'s
                          fields, `FTSchedule.countKind`, the GE2021 PPM
                          block counts) — no parallel counting walks remain
                          at the SysCall level.  The FTQ-VM computes the
                          same quantities independently from the same
                          DEVICE-PROGRAM files (`test_resource_counts.py`).

  Migration TODO (tracked): re-home the PPM measurement/magic-T counters
  (`ppmProgramResourceSummary`, `numMeas`) and the system `CostModel` under this
  folder behind the same `HasResourceCount`-style interface.  (The lattice-
  surgery gadget-field counters are now THEOREM-tied to the syntactic
  extraction circuit via `QEC/Circuit/ExtractionCount.lean`.)
-/
import FormalRV.Resource.GateCount
import FormalRV.Resource.UComCount
import FormalRV.Resource.ControlCount
import FormalRV.Resource.UComCombinators
import FormalRV.Resource.Interface
import FormalRV.Resource.QECCircuitCount
import FormalRV.Resource.PPMCount
import FormalRV.Resource.SysCallCount
-- The SysCall counting ALGEBRA (`countWhere_seqSchedules`, `wallclockUs_parSchedules`, …)
-- still lives in `namespace FormalRV.Resource.SysCallCount`, but its FILE now sits in
-- `System/Core/` — it is a theorem file about the System schedule COMBINATORS, and the R3
-- charter keeps `FormalRV/Resource/*.lean` importing only Core/Resource/leaf-IR modules.
-- Re-exported here so `import FormalRV.Resource` still yields the laws.
import FormalRV.System.Core.SysCallCountLaws
-- The faithful literal-T count and the CONSOLIDATED multi-metric resource VECTOR over the
-- density-circuit IR `BaseCom` — the canonical shared home for paper-audit resource counts
-- (paper-audit files INSTANTIATE these; they never define their own counters).
import FormalRV.Resource.BaseComTCount
import FormalRV.Resource.BaseComResourceVector
-- The SHARED, cross-paper well-typedness transport for the generic wire-shift combinators
-- `shiftUCom` / `shiftCom` (defs now in `Core/ShiftBaseComCore`) — relocated out of the
-- Shor-specific layer so resource infrastructure is paper-agnostic.
import FormalRV.Resource.ShiftWellTyped
-- The `#verify_clean` gates for the `BaseCom` counter headlines live HERE: this umbrella file is
-- NOT under `FormalRV/Resource/`, so it may import the Verifier without violating the R3 charter
-- that keeps the counter files (`Resource/*.lean`) importing ONLY Core/Resource/leaf-IR modules.
import FormalRV.Verifier

/-! ## Axiom-cleanliness gates for the `BaseCom` counters.

    Moved out of the counter files (`Resource/BaseComTCount.lean`,
    `Resource/BaseComResourceVector.lean`) so those import only Core/Resource IRs — see
    `scripts/check_layering.py` R3.  Each headline is `{propext, Classical.choice, Quot.sound}`. -/

#verify_clean FormalRV.Resource.tGateCount_toUCom
#verify_clean FormalRV.Resource.comTGateCount_embedU_toUCom
#verify_clean FormalRV.Resource.comTGateCount_embedU_toUCom_CCX
#verify_clean FormalRV.Resource.comTGateCount_foldl_useq_acc
#verify_clean FormalRV.Resource.uRVec_toUCom_CCX
#verify_clean FormalRV.Resource.uRVec_toUCom_X
#verify_clean FormalRV.Resource.uRVec_toUCom_CX
#verify_clean FormalRV.Resource.uRVec_toUCom_t_eq
#verify_clean FormalRV.Resource.uRVec_toUCom_cnot_eq_countCNOT_CX
#verify_clean FormalRV.Resource.uRVec_toUCom_cnot_ne_countCNOT_CCX
#verify_clean FormalRV.Resource.hasResourceCount_cnot_embedU_CNOT
#verify_clean FormalRV.Resource.comRVec_useq
#verify_clean FormalRV.Resource.comRVec_meas
-- The redesigned-record headlines (reviewer infrastructure fixes 3–7):
#verify_clean FormalRV.Resource.comRVec_t_eq_comTGateCount        -- FIX 3: `.t` = legacy comTGateCount (no drift)
#verify_clean FormalRV.Resource.uRVec_wf                          -- FIX 7: t+s+h+x+idc ≤ oneQ (leaf)
#verify_clean FormalRV.Resource.comRVec_wf                        -- FIX 7: t+s+h+x+idc ≤ oneQ (whole circuit)
#verify_clean FormalRV.Resource.comRVecP_staticProgram           -- FIX 6: policy fold recovers comRVec
#verify_clean FormalRV.Resource.comRVecP_componentwiseUpper      -- FIX 6: policy fold recovers the upper bound
-- The identity-erasing COMPILER pass (round 2): `RVec.physical` is now a compiled-circuit count.
#verify_clean FormalRV.Resource.comRVec_comEraseId_eq_physical    -- comRVec ∘ comEraseId = (comRVec ·).physical (unconditional)
#verify_clean FormalRV.Resource.comEraseId_c_eval_of_wellTyped    -- the pass preserves density semantics (well-typed)
#verify_clean FormalRV.Resource.comPhysicalGates_eq              -- physical gates = raw gates − identities
-- The compiled pass is itself well-typed / support-non-increasing (round 4 task 1):
#verify_clean FormalRV.Resource.baseComWellTyped_comEraseId       -- BaseComWellTyped C → BaseComWellTyped (comEraseId C)
#verify_clean FormalRV.Resource.comSupportWidth_comEraseId_le     -- comEraseId does not increase support width
-- The FULL `Gate.toUCom` resource-vector bridge (round 6 task 2): ALL 10 fields for arbitrary Gate g,
-- accounting for the physical CCX decomposition (CCX = 7T/2H/6CNOT/15-gate):
#verify_clean FormalRV.Resource.uRVec_toUCom                       -- uRVec (Gate.toUCom dim g) = <closed record in Gate counters>
-- Reusable `Finset.sum RVec` field projections (round 7 task 3): fold any RVec-sum field-wise:
#verify_clean FormalRV.Resource.RVec.sum_t
#verify_clean FormalRV.Resource.RVec.sum_gates
#verify_clean FormalRV.Resource.RVec.sum_idc
#verify_clean FormalRV.Resource.RVec.sum_ambientWidth_le          -- ambientWidth is max-folded (NOT additive) — honest ≤ bound
-- The SHARED wire-shift well-typedness transport (relocated from the Shor layer):
#verify_clean FormalRV.Resource.wellTyped_shiftUCom               -- shiftUCom preserves UCom.WellTyped
#verify_clean FormalRV.Resource.baseComWellTyped_shiftCom         -- shiftCom preserves BaseComWellTyped
