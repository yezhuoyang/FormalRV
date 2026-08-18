/-
  FormalRV.Shor.ProgramAdapters
  ─────────────────────────────
  The ADAPTER layer for the frozen vanilla-Shor program.

  `ARCHITECTURE.md` §3 and plan R8 require the frozen program layer
  (`ShorLanguage/`, `Shor/Program/`, `Shor/Specification/`) to import no backend, proof,
  resource, paper or `Public` module — "the algorithm must be meaningful before any
  implementation exists".  Adapters are where the frozen program is CONNECTED to the repo's
  proved theorems, and they are allowed to import both sides.  That is the R7 adapter exception,
  applied to the program layer instead of to a paper folder.

  **The vanilla-side split is DONE.**  `Equiv`, `SpecTransplant`, `Denote`, `DenoteU` and
  `ConcreteCircuit` moved here from `Shor/Program/` on 2026-07-25, taking R8 from 33 breaches to
  23 — and every one of the 23 that remain is Gidney-side (`GidneyWeld` 19, `GE2021Paper` 2,
  `Gidney2025Paper` 1, `SemiClassicalWeld` 1), i.e. in modules another session is actively
  rewriting.  The vanilla frozen chain (`GateLang` → `Gadgets` → `ShorFull` → `AuditManifest`)
  is now clean: its whole import closure is itself plus `Core.Gate`, locked by
  `scripts/check_closure.py`.

  Moved modules carry an explicit `open FormalRV.Shor.Program`: they used to resolve the frozen
  layer's names by namespace, and under `autoImplicit` a lost name becomes a silent variable
  rather than an error, so the open is load-bearing.

  ## Contents

  | module | what it adapts |
  |---|---|
  | `VanillaRelaxed`  | ★ repairs the capstone's POWER-OF-TWO degeneracy, and adds the odd-`N` non-vacuity canary the layer never had |
  | `VanillaFactoring`| ★ carries the arc past the probability bound to FACTORING `N`, discharged at `N = 15` |
  | `LibraryAnchor`   | ★ makes the frozen GADGET LIBRARY load-bearing for the capstone, and names the one remaining open obligation |
  | `OpCertificates`  | ★ B3 — joins the `Contract` certificate layer to the program layer |
  | `VanillaManifest` | ★ the claim as an `AlgorithmManifest` whose NON-VACUITY IS A REQUIRED FIELD — the degenerate regime could not have been packaged as a spec |
  | `Equiv` | *(moved)* the AST ≡ repo-gate bridge — 47 syntactic `Gate`-term identities |
  | `SpecTransplant` | *(moved)* the `f`-seam adapter (plan B1.9) |
  | `Denote` / `DenoteU` | *(moved)* the frozen program's top-level and compositional denotations |
  | `ConcreteCircuit` | *(moved)* the full-detail printing view (off the build path) |

  ## Why these use `#verify_clean` and `Shor/Program/` does not

  `FormalRV/Shor/Program/` carries **41 `#print axioms`** and **zero `#verify_clean`**.
  `#print axioms` emits an *info* message: a `sorry`-backed proof there is GREEN.  Every theorem
  in this folder is gated with the real, build-failing `#verify_clean`.
-/
import FormalRV.Shor.ProgramAdapters.VanillaRelaxed
import FormalRV.Shor.ProgramAdapters.VanillaFactoring
import FormalRV.Shor.ProgramAdapters.LibraryAnchor
import FormalRV.Shor.ProgramAdapters.OpCertificates
import FormalRV.Shor.ProgramAdapters.VanillaManifest
-- moved out of the frozen layer on 2026-07-25 (see above)
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateRail
-- THE WELD, paper-agnostic (promoted out of Gidney2025/Keystone.lean 2026-07-29): one obligation
-- relating a frozen `Circ` program to a certified `EGate`, and the transports for every obligation
-- family along it.  Both papers instantiate it; neither defines it.
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateWeld
-- ★★★ THE PARAMETRIC GIDNEY-2025 PROGRAM's own proof development (started 2026-07-29).
-- `Shor/Program/Gidney2025Direct.lean` is the 1:1 transcription of the paper's 354-line Python and
-- carries, by its own header, "0 THEOREMS, 0 LEMMAS" — everything in it is a `#guard`.  Its sixteen
-- gadgets had ZERO adapter theorems.  This folder is the spec-driven, bottom-up development for it:
--   Spec.lean      TIER 0  the PURE register layout (Mathlib only; no Circ, closure 811 jobs)
--   Contracts.lean TIER 1  `Contract` at the `Circ` IR + the callee-interface obligation
--   Layout.lean    TIER 2  WELL-TYPEDNESS / WIRING / NO-ALIASING, ∀ layout, with negative controls
--   Ancilla.lean   TIER 3  ANCILLA CLEANNESS: the 3 interleaved roles + RELEASE SAFETY
--   Cost.lean      TIER 4  RESOURCE: the paper's Toffoli count, compositional (reuses CircCostLoops)
--   Certified.lean TIER 6  the AGGREGATE: one field per obligation, 2 witnesses, 4 refutations
-- ⚠ TIER 5 (functional correctness) is deliberately ABSENT: below PPM this layer verifies
-- well-typedness / wiring / resource / system-invariants, not denotational equality.
-- ⚠ Deliberately NEVER instantiates: `decide` on the instantiated `gLoop1` overflows the kernel
-- stack at the smallest valid configuration (~1.24M AST nodes).  Everything is symbolic.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Contracts
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Ancilla
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Certified
-- shared, gadget-free infrastructure (split out 2026-07-27)
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
-- ★★★★★ CALL-FREENESS AFTER INSTANTIATION DOES NOT DEPEND ON LOOP BOUNDS.  `Circ.instantiate`'s three
-- loop arms emit a `foldl`/`foldr` of `Circ.seq` handing the SAME fuel to every iteration, and
-- `hasCall (.seq a b) = a.hasCall || b.hasCall` — so a call-free body gives a call-free loop at ANY
-- trip count.  Supplies the `hasCall` mirrors of `CircBaseComBridge.lowerReadyUC_foldl_seq`/`_foldr_seq`,
-- which had none.  ⇒ the `hcall` guard does not get harder as the registers widen.
-- ⚠ The CALL-DEPTH dependence remains (`fuel_must_still_exceed_call_depth`).  Closure: 5 jobs.
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircHasCallFold
-- The Circ -> BaseCom lowering, with theorems: the controlled-phase repair, and the
-- `mzRecord` hinge onto the density-channel theory.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
-- Step 11: the gate-fragment collapse, `toBaseCom` -> one `embedU`.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
-- ★★★★★ THE TWO-RAIL BRIDGE: `Circ.denote`/`applyNat` meets `Circ.toBaseCom` on basis states.
-- Closes the structural gap an audit named — the value column and the channel column had shared
-- NO theorem at any level, so no gadget value theorem could reach a top-level statement.
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
-- ★★★★★ …and its MEASURED half: on a basis state a Z-measurement is deterministic, so the
-- release primitive Circ.mz gets density-rail content.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
-- the measured fragment's density channel: the general rule for gadgets that MEASURE, which
-- `slFwd` refuses and `Circ.applyNat` cannot see (it sends `.measure`/`.cif` to the identity)
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircRecordChannel
import FormalRV.Shor.ProgramAdapters.EGateFlatten
-- the GE2021 certificates, one module per obligation (split out 2026-07-27)
import FormalRV.Shor.ProgramAdapters.GE2021.Adder
import FormalRV.Shor.ProgramAdapters.GE2021.Runway
import FormalRV.Shor.ProgramAdapters.GE2021.QROM
-- the LEAF case of the forall-d `LowersToReader` induction (critical-path step 1), plus the
-- reusable flatten machinery it needed.  Node induction + fuel lemma still open.
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.ReleaseDefect
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LibraryTripwire
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.CoherentReader
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.WellTyped
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Flatten
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.LoweringE
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.WorkspaceE
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Cost
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircSubst
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.FunctionalAt
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Phaseup.Table
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Cost
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Deferral
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.SweepDeferral
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Shor.ProgramAdapters.GE2021.LoopLeafSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PhaseSeparation
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PhaseStage
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ProgramLowers
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Channel
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MeasuredEndToEnd
import FormalRV.Shor.ProgramAdapters.BandMarginal
import FormalRV.Shor.ProgramAdapters.BaseComFold
import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCPTP
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircGround
import FormalRV.Shor.ProgramAdapters.EflatCongr
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircForRangeChannel
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircUnitaryLine
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComAltNF
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircSCLine
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FaithfulEndToEnd
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordMarginalSplit
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadInstantiation
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.OracleInstantiation
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MultiplyPremise
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadFrameTransport
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadComposition
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MixedCleanInvariant
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadPrototypeIdentification
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeam
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RouteBCapstone
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeamApprox
-- The seam's non-negativity side condition, discharged rather than assumed: `c_eval` preserves
-- positive semidefiniteness at every `BaseCom`, so a lowered program's band marginal is a
-- sub-distribution.  Paper-agnostic; `FrozenChannelSeam` is the GE2021 instantiation.
import FormalRV.Shor.ProgramAdapters.BaseComPositivity
-- ★ Route B on the frozen program's OWN named channel.  `RouteBCapstone` quantifies over an
-- arbitrary `c : BaseCom Dm`, so nothing there binds the GE2021 program; this binds it via
-- `ge2021_program_lowers` and drops the `hPnn` obligation using `BaseComPositivity`.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FrozenChannelSeam
-- ★★ The seam's AGREEMENT hypothesis is ELIMINABLE.  Splitting `Good` by whether the two
-- distributions agree gives the transfer UNCONDITIONALLY, so the whole seam collapses to one named
-- scalar — `disagreementMass` — and no bad set has to be exhibited.  This matters because
-- `ApproxPrepGoodSet` proves a deviation bound can never supply such a set.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamDisagreement
-- ⚠★★★★★ DEFECT REGISTER.  The capstone's two halves describe DIFFERENT PROBLEM INSTANCES: the
-- frozen program is `N = 15, bits = 6` while the only setting with `EHNoWrap` proved is
-- `N = 3599, bits = 414`; and the control width (12) differs from the record-band width (6), so the
-- good sets are type-disjoint.  That is why the reference `Q` is a free parameter — and §4 proves
-- that at `Q := P, δ := 0` the seam hypotheses collapse into the conclusion.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamParameterMismatch
-- ⚠★★★★★ A LEAK IN THE SEAM MODULES ABOVE, FOUND AND CLOSED.  `ge2021FrozenChannel` takes `env`
-- FREE, and unbound `GExpr` vars silently evaluate to `0` — so at `env := []` the band constants
-- `500`/`6` name wires of a degenerate circuit.  §2 pins the shipped environment.  §5 records the
-- second leak (`hfit` admits `dim = 506` while `fullEnvG` binds `ctrl = 900`), which needs `ComOK`.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamEnvPin
-- ⚠★★★★★★ AND THE MISMATCH IS IRREPARABLE BY CHOOSING A DIFFERENT SETTING.  The capstone's own
-- positivity hypotheses force `eBaseDefaultVMul ≥ 9`, hence `S.bits ≥ 9`, for EVERY `S` and EVERY
-- parameter tuple.  The frozen program's `bits` is `6`.  ⇒ the FROZEN PROGRAM must be re-instantiated
-- at `bits ≥ 9` — a change to the object, not a proof anyone can write.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamInstanceImpossibility
-- ★★★★★ THE ANALYTIC FLOOR, PROGRAM-AGNOSTIC.  `any P whose good-control values are fibreControlMass
-- clears 1/8` — `fibreControlMass` is CIRCUIT-FREE, so this survives the retirement of the
-- semi-classical program unchanged and applies verbatim to the coherent one.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FibreFloorTransfer
-- ★★★★★ THE MATCHED ENVIRONMENT'S ARITHMETIC, VERIFIED — `bits = 63`, `N = 55`,
-- `Ninv = 8049488323073258887` with `55·Ninv ≡ 1 (mod 2^63)`, plus the uncompute-constant and shape
-- invariants.  This is the half where `fullEnvG` was once WRONG (an `Ninv` at the wrong width, which
-- all 83 shape guards missed); §4 re-runs that failure at the new width as a control.
-- ⚠ The LAYOUT half is stated as an obligation and deliberately NOT guessed: the coset registers grow
-- 18 → 189 wires, so every base constant must be recomputed.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvArithmetic
-- ★★★★★ THE MATCHED ENVIRONMENT ITSELF — a concrete `VarEnv` at `bits = 63`, `N = 55`, with ALL of
-- `GE2021Paper`'s arithmetic guards AND the full layout disjointness proved as theorems.  The widths
-- are TRANSCRIBED from the program (`cosetRegisterWidth` from `:124-126`, the address stride from
-- `gLookupAddWindowed`'s own expression at `:365`) and VALIDATED against `fullEnvG` first —
-- `cosetRegisterWidth 6 3 4 = 18` reproduces the header's own number.
-- ⚠ Still NOT established at this env: `wellScoped`, `callsWellFormed`, `hasCall`, `wellTypedWithin`.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvLayout
-- ⚠★★★★★ THE REUSE DEBT, PAID.  The two width formulas above were re-derivations: `pieceCount`
-- (`GE2021/Runway/Base.lean:80`) and the stride inside `window_zone_is_exact`
-- (`GE2021/RunwayChain/Layout.lean:133`) already existed, ∀-parameter and in the build.  This bridges
-- mine to those — `cosetRegisterWidth = pieceCount * (2·pieceLen+1)` for `0 < gSep` (the hypothesis is
-- load-bearing: they differ at `gSep = 0`) — so the matched width DERIVES from the program's own
-- piece-loop bound (`rwHiE_eval`, by `rfl`).  ★ And it BUYS tightness: the address zones tile with
-- no overlap and no waste, which `MatchedEnvLayout` never proved.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvDedup
import FormalRV.Shor.ProgramAdapters.GE2021.StraightLineLeafSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.OuterToSuperposition
import FormalRV.Shor.ProgramAdapters.GE2021.MeasuredAdderSuperposition
import FormalRV.Shor.ProgramAdapters.GE2021.ModMulSuperposition
import FormalRV.Shor.ProgramAdapters.GE2021.AdderWeldObstruction
import FormalRV.Shor.ProgramAdapters.GE2021.CallFactorsLower
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAddChain
import FormalRV.Shor.ProgramAdapters.GE2021.LiveEnvLowering
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Footprint
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WriteSet
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.ReleaseJoin
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.DensityValue
-- the exponent / semi-classical-QFT arm: ASTs + library anchors, and the resource column that
-- turns `GE2021Paper.lean:1069`'s "the semi-classical QFT is TOFFOLI-FREE" from prose into a
-- theorem at all parameters.
import FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Cost
-- Arm A's two fold levels: the `.call`-trap refutations, and the Toffoli fold algebra.  ⚠ the
-- Clifford count does NOT scale with the window count (table-dependent masked phase flips), which
-- `Fold/Cost.lean` §5 refutes in the kernel.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Cost
-- and the fold's ANCILLA column (plan item 15), unblocked by the new loop rule.  ⚠ note A-7's
-- arithmetic is confirmed (ppLow k = addrBase (k+1)) but its conclusion is NOT: the windows run
-- sequentially and release inside the window, so the overlap is deliberate wire REUSE.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.FunctionalAt
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Invariant
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.IterReady
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Witness
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
-- Step 10: the modexp fold, and the exponent arm's invisibility on the basis rail.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.ModExp
-- GADGET CORRECTNESS: the per-window VALUE step, i.e. `onePass_accumulates_of_windowInv`'s `hstep`.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValue
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValueLoaded
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.RunwayHeadroom
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.WorkspaceAt
-- ...and the SAME fold counted on the EGate rail, where the per-window hypothesis has a different
-- discharger (`toffoli_unaryQROMAt` is already forall-parameter there) -- so this route does NOT
-- wait on plan item 17, unlike the `costN?` one.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.EGateCost
-- and the TOP fold: the modexp's Toffoli count is numMults x the multiplication's, with the
-- semi-classical QFT's zero contribution PROVED (consumed from ExpArm/Cost) rather than assumed.
import FormalRV.Shor.ProgramAdapters.GE2021.Modexp.Cost
-- the whole program's wiring column: `classicalSlotsOK` + `wellScoped`, paired with `hasCall`.
import FormalRV.Shor.ProgramAdapters.GE2021.FullProgram.Layout
-- the final readout: the ONE stage of the exponent arm with a live cross-IR route, welded to an
-- `EGate` measure-sweep at all parameters (first consumer of `toEGate_forRange_fixed`).
import FormalRV.Shor.ProgramAdapters.GE2021.Readout.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Readout.Functional
-- the coset-prep arm, split by OBLIGATION (SYNTAX -> CERTIFICATE), easiest first:
--   Bodies      : every gadget's AST + `rfl` library anchor + the well-typedness Bool facts
--   Anchor      : cross-IR only (the ASTs moved out; it used to carry three obligations)
--   Functional  : the value column, transported along Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
-- ...and the first VALUE theorems about any Arm-B gadget, transported along that cross-IR result.
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Functional
--   Workspace   : the ancilla column -- relocAdder's addend/carry/frame/gap obligations,
--                 transported along the cross-IR result rather than re-derived
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Workspace
-- ★★★ THE SEAM: the first module importing BOTH the frozen program layer and the GE2021 circuit
-- corpus.  Converts "no seam exists" into ONE named obligation (`ProgramSeam`, two fields), with
-- all five end-to-end conjuncts transported along it.  Architecture copied from
-- Audit/GidneyEkera2021/Capstone/GE2021CapstoneBundles.lean.
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.EndToEnd
import FormalRV.Shor.ProgramAdapters.SpecTransplant
import FormalRV.Shor.ProgramAdapters.Denote
import FormalRV.Shor.ProgramAdapters.DenoteU
-- COMPOSITION-tier witnesses for the Contract layer's own additions.  `Contract/` carries no
-- `#verify_clean` by design (importing the gate would break its "imports nothing from FormalRV"
-- invariant), so the gates for `Transfer`'s workspace composition rules and for the density
-- `Interp` live here, together with the witnesses that each FIRES on a real program.
import FormalRV.Shor.ProgramAdapters.Workspace.Witness
import FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness
-- ★★★★★ THE IDEAL-QFT SIBLING'S CERTIFICATE COLUMN.  `Shor/Program/GE2021IdealQFT.lean` is GE2021's
-- algorithm with the QFT swapped from the semi-classical (control-recycled, `cif`-controlled) read
-- to the ideal coherent (`ctrl`-controlled) one — the object main.tex:533 says the paper's success
-- analysis actually assumes.  `QFTSwap` proves the swap is exactly that and nothing more: both
-- ladders are the same loop skeleton at the same angle, and the ideal arm is FEED-FORWARD FREE
-- while the shipped arm is not (a discriminating pair, so neither half is vacuous).
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
-- ★ The RESOURCE column for the same sibling: parametric confinement of the coherent ladder to
-- `[expWire, expWire + numMults*wExp)` (width n_e) via the previously-unconsumed `confinedTo` kit
-- in `Contract/Instances/CircSyntax.lean`, plus the footprint contrast against the recycled read
-- (6 exponent qubits and no records, vs 2 exponent qubits and 6 records) with negative controls.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Resource
-- ★ The GATE-COST column, from `Circ.costN?` (GateLang.lean:1095) -- a paper-agnostic AST traversal
-- -- plus `CircCostLoops`.  Proves the per-step law (a QUANTUM control doubles a phase correction's
-- rotations and shifts its index) and what the traversal returns on both exponent reads.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost
-- The SEMANTIC-READINESS column: every non-QFT gadget resolves exactly as the frozen program's
-- (one universally-quantified theorem, covering the two-window multiplier, QROM/lookup, runway
-- adder and coset prep), plus `lowers` discharged at the shipped instantiation AND at every
-- parameter setting, with the hcall guard checked satisfiable.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
-- The END-TO-END factoring statement for the ideal-QFT program: a REFACTOR of
-- Seam/FaithfulEndToEnd onto the new object, reusing the circuit-side capstone unchanged.
-- TIER 0: the PURE specification of the ideal-QFT exponent read (Mathlib only, zero theorems),
-- fixed BEFORE any proof so no obligation can be shaped to fit one.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
-- ...and the module that DISCHARGES the spec and ledgers what remains.  Reuses the repo's already
-- proved two-register Griffiths-Niu theorem, which collapses the residue to ONE lowering statement.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction
-- ★ THE SKELETON: every stage's obligation in certificate form (Pre/Rel/Phase as FIELDS) plus the
-- weld conditions, so the remaining work is a fixed list of known shape.  The frame/core split was
-- validated numerically first (.recycle_design/validate_idealqft_spec_chain.py, 5 checks each with
-- a failing negative control).
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain
-- Filling the skeleton in: Rz acts by a PHASED map (the gate no signed certificate can hold), the
-- diagonal + X certificates, and two of the five stage obligations discharged at atom level.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances
-- ★ THE HONEST SPEC COUNT: the program reaches 33 gadgets (27 unitary, 6 channel), computed from
-- the call graph and checked.  Replaces a roadmap that "closed" with two oversized obligations.
-- TIER 0: one specification per gadget, proof-free.  Grows one gadget at a time; the count of
-- what remains is in GadgetLedger.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger
-- ⚠⚠ **WIRING DEFECT, FIXED 2026-08-03.**  `GriffithsNiu` was an ORPHAN: no module imported it, so
-- the default target's import closure never reached it and its two `#verify_clean` gates NEVER RAN
-- in a root build.  A green root build said nothing about it.  Found by census, not by the build —
-- which is the whole point: `lake build` cannot report a module it was never asked to build.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu
-- ★★★★★★ THE LAST OBLIGATION, DIAGNOSED AND PINNED.  `ProgramSeam` takes `Pref` as a PARAMETER, so
-- the existentially-quantified seam is PROVABLY EQUAL to its own `lowers` field — `Circ.skip`
-- satisfies it.  This module pins `Pref` to the coherent two-register QFT read (one observable, two
-- runs) and sharpens what is left to a probability-free CHANNEL equation that factors over stages.
-- TIER 0 (circuit level), ZERO THEOREMS: the spec for the coherent inverse-QFT stage, fixed
-- BEFORE any proof about it.  Six of the program's seven stages still have no channel theorem.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
-- TIER 0, ZERO THEOREMS: the whole-program STAGE LEDGER — end-to-end correctness as a finite
-- list of per-stage obligations plus a composition, instead of one opaque seam.
-- TIER 0, ZERO THEOREMS: a named reference channel for each of the SIX remaining stages, so every
-- leaf of the ledger is statable.  Measuring stages get `Com.meas` references, not `embedU`.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
-- The stage ledger's `isTheNest` field, discharged at the shipped program (previously
-- unsatisfiable for every stage list — see the module header).
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest
-- ⚠ THE SAME LEDGER, MOVED ONTO THE OBJECT THAT ACTUALLY LOWERS.  `StageNest` discharges
-- `isTheNest` at the RAW program, where `stagesLower` is UNSATISFIABLE: six of the eight stages
-- are `Circ.call` leaves and `toBaseCom` sends `.call` to `none`, so `IdealProgramCertified` is
-- uninhabited there for EVERY stage list (`no_stage_list_certifies_the_raw_program`).  This module
-- re-states the ledger at `Circ.instantiate … 60000 …` and discharges `stagesLower` there.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst
-- `Circ.cphase` IS the repo's `controlled_Rz` — the cell-level bridge from the program
-- language's controlled phase to the proved controlled-phase theory.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering
-- The `LowersToUnitary` loop rule, generalised to `useq`-chain cells (the ideal read cell is
-- `(forRange t. cphase) ⨾ H`, not a single `embedU`, so the original rule did not apply).
import FormalRV.Shor.ProgramAdapters.SignedLoopGen
-- Anti-vacuity for the eight reachable gadgets that carried none.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel
-- ★ The SEMANTIC content test for the parameter-only obligations: name a parameter tuple that
-- FAILS the spec.  Replaces `GadgetSpecLedger` §6's `fun _ => rfl`-closability proxy, which missed
-- every `∃`-shaped and every `omega`-shaped tautology — including four of the ledger's own repairs.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest
-- The per-block bit-reversal reconciliation, as a classical index map on the record band.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap
-- ⚠ SCOPE: a whole-program `realizes` against `P_phys` is FALSE, not open.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
-- The band seam strengthened by a `comOps` count rather than a shape test.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps
-- M6+M7: the shipped ideal read stage lowers to an explicit unitary fold, and that fold IS the
-- repo's inverse-QFT countdown with its wires reversed.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
-- ★★★ THE READ STAGE, PER BLOCK, ON THE SHIPPED TERM.  `realisesRef` is UNCONDITIONAL: the residue
-- `DisjointWindowCommute` turned out to be a REUSE MISS -- RecycledTwoRegFaithful.mapShift_comm_pad /
-- _padctrl are already generic in the ambient dim and in register B, so only the A-side base shift
-- was missing.  4 of IdealReadCertified's 5 fields discharged; refIsNotIdentity remains OPEN, and
-- `idealRead_certified_of_refNotIdentity` builds the certificate FROM that one field so this cannot
-- be misread as the certificate itself.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap
-- The Ekera-Hastad lookup table, constructed parametrically (the shipped `arrs "T"` is a
-- deliberate TEST VECTOR, not the arithmetic).
-- ★ THE SPEC LEDGER: one uniform entry per reachable gadget (TIER 0, zero theorems).
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors
-- ⚠ NOT IMPORTED: `IdealQFT/PhysInstance.lean` instantiates the program at the 63-bit
-- environment and the KERNEL OVERFLOWS on it (`Lean exited with code 3221226505`,
-- STATUS_STACK_BUFFER_OVERRUN).  The file is kept on disk as the measured record; it must not
-- enter the build graph until the instantiation is made tractable.  See G5/G7 in
-- .recycle_design/IDEALQFT_GLOBAL_SPEC_MAP.md.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
-- ★★★★★★ THE CIRCUIT COLUMN: `PairChan` for the ideal-QFT program's readout tail, the two
-- structural rules it needed (`pairChan_seq` / `pairChan_forRange`), `Circ.mzRecord` at pair
-- strength (OUTSIDE `dFrag`), and the MEASURED boundary — a Hadamard has no pair channel, so the
-- whole-program form of G25's conjunct (3) is FALSE rather than open.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn
-- ★ THE COLUMN ON THE RAIL THAT ADMITS `H`.  `PairChan` forces basis-to-basis, which a Hadamard
-- provably violates, so it can never be the ideal-QFT column; `Hband_then_dFrag` gives the
-- superposition form instead.  Lands it on the SHIPPED, INSTANTIATED coset prep, hypothesis-free.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn
-- ★ maskedPhaseFlips' ACTION, discharged at shipped parameters -- the FIRST instantiation of
-- `mpfBody_channel_npar`, which had ZERO consumers, so its eight hypotheses had never been shown
-- jointly satisfiable.  Carries its own mask-discriminates non-vacuity.
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge
