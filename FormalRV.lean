/-
  FormalRV — formally-verified resource estimation for fault-tolerant
  Shor's algorithm.

  This root imports the whole library, organized by concern.  Start at
  `FormalRV.Shor.Main` for the headline theorem; see `README.md` for the
  four-layer architecture and the verification status of each part.
-/

-- ★ The main theorem (Shor order-finding success probability), re-exported.
import FormalRV.Shor.Main

-- Definitions: Gate IR + classical/quantum semantics.
import FormalRV.Core
-- L2 logical arithmetic gadgets + correctness.
import FormalRV.Arithmetic
-- L1 algorithm: Shor order finding + QPE.
import FormalRV.Shor
-- Classical number theory: the order→factoring reduction that makes Shor actually factor.
import FormalRV.NumberTheory
-- Quantum phase estimation + quantum Fourier transform (general; siblings of Shor).
import FormalRV.QPE
import FormalRV.QFT
-- Separate, independent resource-counting system (Time: gates/depth; Space: qubits).
import FormalRV.Resource
-- L4 QEC codes.
import FormalRV.QEC
-- Pauli-rotation IR: circuits → ±{π, π/2, π/4, π/8} rotations → parallel layers → PPM.
import FormalRV.PauliRotation
-- L3 Pauli-product measurement + magic factories.
import FormalRV.PPM
-- Lowering the measurement-augmented IR (EGate, Gidney/Berry measured uncompute) to PPM.
import FormalRV.Shor.EGatePPMLowering
-- Lattice surgery.
-- System invariants / scheduling / architecture.
import FormalRV.System
-- The four inter-layer contract interfaces.
import FormalRV.Framework
-- The generic PROOF-OBLIGATION layer: the abstraction boundary between what must be proved and the
-- proof of it, parameterised over gadget / IR / state / call-site / cost profile so every audited
-- paper reuses one vocabulary.  `Contract.Obligation` contains no theorem at all (a consumer can
-- import an obligation while provably importing no proof of it) and nothing from `FormalRV`; only
-- `Contract.Instances.*` names an IR.  See `FormalRV/Contract/README.md`.
import FormalRV.Contract
-- The two INSTANCES, in the default target so their `#verify_clean` gates actually run.  Neither
-- was reachable from a build root before: the Phase-1B pilot's 12 gates and the `legacyImpl…_eq`
-- weld had never been compiled by CI (`ControlledModAdd.lean:19-24` said so), which is the same
-- defect `Shor/Program/GidneyChain.lean` was written to fix for the Gidney welds.
--   * `ControlledModAdd.Generic` — the pilot's seven predicates ARE the generic ones (10 `↔`).
--   * `AdderContractBackends`    — the `Adder` interface unbundled into separate certificates,
--                                  instantiated at BOTH real backends (Cuccaro and Gidney), which
--                                  is the plan's B2.4 "a second backend satisfies the same spec
--                                  without changing it".  Pulls `AdderContract`.
import FormalRV.Arithmetic.ControlledModAdd
import FormalRV.Arithmetic.ControlledModAdd.Generic
import FormalRV.Arithmetic.AdderContractBackends
--   * `ModAddReg.Gidney.Certified` — the GIDNEY 2025 keystone (the register-register MEASURED
--     modular adder) on the same layer, for the second paper.  10 `#verify_clean` gates.
--     ⚠ IN THE ROOT FOR THE REASON THE COMMENT ABOVE GIVES: an unreachable certificate tree is a
--     tree whose gates CI never runs, which is the defect this block already had to fix once.
--     ★ It is the first instance to be stated by INSTANTIATING `Contract` rather than by declaring
--     its own vocabulary (the pilot predates `Contract/`), and the first to carry a `ResetSafe`
--     role that is genuinely not `ReturnsZero` — the measured-vs-reversible split of B2.3.
import FormalRV.Arithmetic.ModAddReg.Gidney.Certified
--   * `ProgramAdapters.Gidney2025.Keystone` — the SEAM: the four certificate families transported
--     from the `EGate` object onto the frozen `Circ` program, via `CircEGateRail`'s
--     `SimulatesVia Prod.fst` rail and `EGateFlatten.applyNat_eq_of_eflat_eq`.  R8 puts it
--     adapter-side (`Shor/Program/` may not import proofs).  Conditional on ONE decidable weld.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Keystone
--   * `...Gidney2025.Weld`      — the seam's ONE obligation, discharged by kernel `decide` on two
--     70-atom lists, at three widths, WITH two negative controls (a mismatched width or modulus
--     does NOT flatten equally).  Replaces `Gidney2025Direct`'s `#guard`, which is `unsafe
--     evalExpr` over a `partial def` and therefore evidence rather than proof.
--   * `...Gidney2025.Instances` — ★ THE PAYOFF: functional / clean / reset-safe / borrowed / T-count
--     on the FROZEN `Circ` PROGRAM, with no remaining hypothesis, at `bits = 3`.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Weld
import FormalRV.Shor.ProgramAdapters.Gidney2025.Instances
--   * `...ProgramAdapters.EraseH`      — `H` is the identity on bit values, so erasing it preserves
--     `Circ.denote`.  This is what lets an X-BASIS measured gadget (`H ; mz`) reach the weld rail
--     at all: `mzFragment` requires `basisDefined`, which rejects `H`.  Affects BOTH papers.
--   * `...Gidney2025.Shipped`          — ★ the gadget the program ACTUALLY invokes (carry-discarding
--     `gidneyModAddRegMeas`, not the welded `Keep` mirror): functional + workspace, by kernel
--     `decide` over the flattening, lifted to `Circ.denote`.  With a negative control.
import FormalRV.Shor.ProgramAdapters.EraseH
import FormalRV.Shor.ProgramAdapters.Gidney2025.Shipped
--   * `...Gidney2025.Forall`  — ∀-WIDTH welding, via the GE2021 precedent: `toEGate` has its own
--     `forRange` arm, so the SYMBOLIC gadget body lowers directly and `eflat_foldl_seq` carries
--     the induction.  No fuel lemma, no structural mirror — those are needed only for a
--     SELF-recursive gadget (`unaryQROMSeg`), not for a `forRange`.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Forall
import FormalRV.Shor.ProgramAdapters.Gidney2025.ForallCertificates
import FormalRV.Audit.Gidney2025.Capstone.CleanChainVacuity
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFoldDisjoint
-- ★★★ M4, first increment: the repaired capstone's ARITHMETIC bundle is INHABITED at a concrete
--     non-degenerate RSA modulus (N = 15 = 3·5), with the mask/register constraints TIGHT — the
--     matched partner of `CleanChainVacuity`, which refutes the PRE-repair shape of that same
--     bundle.  Also pins the analytic residual to one open inequality (`1/2 ≤ success mass`) by
--     PROVING the deviation side exactly.  In the default target so CI runs it.
import FormalRV.Audit.Gidney2025.Capstone.CleanJointWitness
-- The ADAPTER layer for the frozen vanilla-Shor program.  Four repairs, all `#verify_clean`-gated
-- (`Shor/Program/` itself has 41 `#print axioms` and ZERO `#verify_clean`, so a `sorry` there is
-- green — these use the real gate):
--   * `VanillaRelaxed`   — the capstone in `Shor/Program/` combines strict `BasicSetting` with
--                          `2N ≤ 2^bits`, which FORCES `2^bits = 2N`, i.e. N a power of two.  It
--                          could never be applied to an odd modulus.  Proved in-kernel here
--                          (`strict_hyps_exclude_odd`) and repaired at the relaxed setting the
--                          repo's own headline uses, plus the odd-N canary the layer lacked.
--   * `VanillaFactoring` — carries the arc past the probability bound to FACTORING N, discharged
--                          at N = 15.
--   * `LibraryAnchor`    — the denotation never consulted `shorGadgets`, so the manifest's library
--                          digest guarded an object the capstone did not depend on.  Fixed, with
--                          the one remaining gap named (`LibraryFaithful`).
--   * `OpCertificates`   — B3: the `Contract` certificate layer now discharges the headline's
--                          oracle interface, so a future backend needs only certificates.
import FormalRV.Shor.ProgramAdapters
-- ★ The CARRY-RUNWAY windowed multiplier's VALUE stack.  Six of that folder's seven modules were
-- ORPHANED — outside this closure, therefore not compiled by the default build and carrying zero
-- `#verify_clean` — while `RunwayLayout` (the circuit defs + `wellTyped`) was live.  So every
-- runway VALUE proof, including `runwayWindowedMul_residue_of_segPadded` (the coset multiplier
-- computes `(a·y) mod N` with NO free no-overflow hypothesis), was unchecked.  The aggregator adds
-- 27 gates and an anti-vacuity witness for `segPadded`.  Measured before wiring: the orphan cluster
-- is self-contained — every external dependency was already live.
import FormalRV.Shor.RunwayWindowed
-- Per-paper reader-facing audit (import-only; #check + #print axioms).
import FormalRV.Audit
-- Teaching entry point: standard textbook Shor + surface-code lattice surgery (START HERE).
import FormalRV.Shor.StandardShor
-- The audited PROGRAM layer: the Shor success bound `≥ κ/(log₂ N)⁴` restated over the frozen AST
-- program (`SpecTransplant.astShorProgram_correct`), which transitively pulls the circuit language
-- (`GateLang`), the gadget library (`Gadgets`) and the gate-for-gate weld against the repo's own
-- `modmult_MCP_gate` (`Equiv`).  `AuditManifest` adds the frozen-program `#guard` digests (they fail
-- the build if the audited program or its gadget list drifts), pulling `ShorFull`.
-- These are in the default target ON PURPOSE: otherwise nothing protects the weld from regression.
-- (`Program.ConcreteCircuit` stays out — it is a printing demo, per the Codegen convention below.)
-- The frozen vanilla chain: GateLang -> Gadgets -> ShorFull -> AuditManifest, whose
-- closure is itself plus Core.Gate (locked by scripts/check_closure.py).  Its `#guard`s
-- fail the build if the audited program or its gadget list drifts.
import FormalRV.Shor.Program.AuditManifest
-- `Denote` closes the loop: it gives the FROZEN program `ShorFull.shorProgram` a top-level
-- denotation (a structural matcher that reads the oracle arguments out of the program text) and
-- restates the success bound ABOUT that denotation (`Denote.shorProgram_succeeds`). Its `#guard`s
-- are the non-vacuity control — mangled programs must denote `none` — so it belongs in the default
-- target for the same reason `AuditManifest` does.
-- `DenoteU` refines `Denote`: it denotes the frozen program STAGE BY STAGE into the repo's own
-- `npar_H` / `npar`+`control` / `map_qubits` / `QFTinv` / Born-sum, and PROVES (`rfl`) that the
-- composition is `SQIRPort.QPE_var_lsb` — so `Denote`'s assumption A1 shrinks to a three-entry
-- name dictionary and A2 (LSB re-indexing) is discharged. Same default-target reasoning.
-- `GidneyChain` pulls the two Gidney programs and their ENTIRE weld chain into the default
-- target: 55 `cmp!` gate-for-gate welds, ~20 `rfl` welds against repo objects, and the
-- program-level guards. None of it was reachable from here, so `lake build` never compiled any
-- of it and CI could not catch a broken weld. It caught none when the `GateLangX` merge rewrote
-- `GidneyWeld.lean`. See that file's header for the open R8 layering question this exposes.
import FormalRV.Shor.Program.GidneyChain
-- ★ The two paper-faithful parametric programs, their shared cost model, and the randomized
-- gadget tests.  These carry ~250 `#guard`s between them (welds, resource counts against each
-- paper's own published model, well-typedness, and the fuzz corpus), and a `#guard` only fails
-- the build if the module is actually built -- so they belong in the root import list, not on the
-- side.  Before this they were built only when named explicitly.
import FormalRV.Shor.Program.Gidney2025Paper
-- The QUBIT side of Gidney 2025, which nothing modelled until now: `Cost` has no width field and
-- `Circ` has no allocator, so the paper's headline (a qubit claim) had no object.  Reproduces the
-- published `Qubits` column exactly on all seven rows as `m + 2f + 2ℓ + len m`, and pins the four
-- mutually inconsistent qubit numbers the paper carries at n = 2048.
import FormalRV.Shor.Program.Gidney2025Layout
-- The Gidney-2025 algorithm on the SHIPPED PYTHON's own nesting: one outer loop over the residue
-- primes, six subroutines inside it, on a REUSED register map.  Carries the three structural
-- pieces a cost model is blind to (the superposition mask, the final measurement, the working-
-- register swap) and the data-flow guards that catch what resource counting cannot.
import FormalRV.Shor.Program.Gidney2025Vocab
import FormalRV.Shor.Program.Gidney2025Direct
-- INLINING the extracted program — the prerequisite for putting any semantics on it.  `toEGate`
-- sends an un-inlined `Circ.call` to the identity, so a value theorem about `gOnePrime` before
-- expansion is a theorem about `skip`.  Carries the subset-stratification fuel bound, which
-- `Descent.CallInv`'s whole-environment version cannot supply here: `envD` contains a
-- self-recursive gadget (`unaryQROMSeg`), so NO rank stratifies it.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Release
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Core
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityGadgets
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityStepChannels
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
-- The FEED-FORWARD-FAITHFUL image of the same frozen program.  `Circ.toBaseCom` discards the
-- classical slot, so a `cif` reading a slot written under a nonzero `Circ.embed` branches on the
-- wrong wire (`ProgramAdapters/CircBaseComFF.lean` §3, proved).  This is the repaired lowering
-- instantiated at `gShor`; it is an EXISTENCE result only — see that module's scope note.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityFF
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LookupValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.CascadeCircuitValue
-- ★★★★★★ THE SIGN-CARRYING SEMANTICS.  Every channel theorem above concludes
-- `c_eval C (pureOf dim f) = pureOf dim (dSem …)`, and `pureOf` is INVARIANT UNDER A SIGN — so no
-- theorem of that shape can constrain a vent phase, which is the paper's optimization #4 and the
-- part of the circuit `main.tex:1295` says the author's own simulator cannot check.
-- `SignedBasisAction` is the different target semantics `DensityParametric.lean:4395-4400` says is
-- required: it carries `π` (what `dSem` records) AND `σ` (what `dSem` discards), composes, and
-- transports to superpositions, where a sign is a RELATIVE phase rather than a global one.
-- `pureOf_is_blind_to_the_sign` proves the obstruction for EVERY signed action, not just for `Z`.
import FormalRV.Shor.ProgramAdapters.SignedBasisAction
-- ...and the MEASURED half.  Gidney's `mx_rz` is an X-basis measure-and-reset, and per outcome `b`
-- it multiplies each branch by `(-1)^(b AND flag)` — the kickback the paper defers into a vent.
-- `release_branch_superposition` is that statement on an arbitrary superposition, where the
-- kickback is a RELATIVE phase.  ⚠ `release_then_correction_is_phase_clean` ISOLATES, rather than
-- assumes, the remaining obligation: that the vent table really equals the kickback of the release
-- that wrote it.  `omitting_the_vent_is_not_phase_clean` shows that hypothesis carries weight.
import FormalRV.Shor.ProgramAdapters.SignedRelease
-- ★★★★★★ THE M6 INTERFACE, PROVED AS A COMPOSITION.  `PreparesMaskedState` is the paper's
-- |psi~_1> (main.tex:478-484); `preparesMaskedState_of_phaseClean` derives it from a signed action
-- that is value-correct and phase-clean on the support.  `maskedFinal_by_outcome` regroups it into
-- |psi_2> (main.tex:532-538): for each measured value the surviving exponents are EXACTLY the
-- paper's R(v), every one with the SAME coefficient.  `output_fibre_inj` is the anti-interference
-- fact that makes that true, and `output_fibre_not_inj_without_hWM` shows `W <= M` is load-bearing.
import FormalRV.Shor.ProgramAdapters.SignedMaskedState
-- ★★★★★★ THE JOIN.  `comUnitary` extracts the composite unitary of a MEASUREMENT-FREE lowering,
-- and `c_eval_of_comUnitary` proves the extraction faithful — so `Circ.toBaseCom`'s image, which is
-- what the frozen program actually lowers to, is conjugation by a `BaseUCom` whose SIGNED action
-- the rail above can read.  `circ_preparesMaskedState` carries a `Circ` all the way to |psi~_1>.
-- `comUnitary_refuses_measurement` is why `SignedRelease` is a separate module.
import FormalRV.Shor.ProgramAdapters.SignedCircBridge
-- ★★★★★★ THE LOOP RULE.  Every G25 gadget is loops, and `toBaseCom` sends all three loop forms to a
-- `foldl` of `useq` over `cskip`, so ONE fold rule (`signedBy_foldl`) covers them all.  `SMap`
-- bundles (sign, permutation); `SMap.comp`'s XOR-with-threaded-address IS the paper's vent
-- accumulation.  `signedBy_cnot_loop` instantiates it at `cxCascade`'s shape — the rail's first
-- REAL gadget.  `signedBy_z_loop_sign_fires` shows a Z-bearing loop's sign is genuinely non-trivial.
import FormalRV.Shor.ProgramAdapters.SignedLoop
-- ★★★★★★ THE SIGN, ON THE REPO'S OWN RELEASE KRAUS OPERATORS.  `Direct/Release.lean` already proves
-- the release cell is a trace-preserving channel on an ARBITRARY rho (`mxChan_kraus`,
-- `mxChan_kraus_complete`) — but it contains ZERO occurrences of `f_to_vec`, and a sign is invisible
-- without a vector.  This adds exactly that: `kPlus`/`kMinus` both RESET the wire and differ ONLY by
-- `(-1)^(f j)` — Gidney's measurement-based-uncomputation kickback, on the operators already proved
-- to form the channel.  Nothing in Release.lean is re-derived.
import FormalRV.Shor.ProgramAdapters.SignedReleaseKraus
-- ★★★★★★ `hclean` CLOSED for the reversible fragment, `hval` REDUCED to the existing value column.
-- `Arithmetic/Correctness.lean:229 uc_eval_toUCom_acts_on_basis` already says a well-typed `Gate`
-- sends |f> to |Gate.applyNat g f> — i.e. sign identically FALSE, permutation exactly `applyNat`.
-- So `preparesMaskedState_of_gate` carries NO phase hypothesis at all, and its only obligation is a
-- `Gate.applyNat` value statement — the form every gadget contract in this repo already uses.
-- The two negative controls pin the boundary: `Gate` has no Z and no measurement, so the vent and
-- the releases are provably outside this closure, which is exactly the residue the rail exists for.
import FormalRV.Shor.ProgramAdapters.SignedGateValue
-- ★★★★★★ HOW FAR THE `Gate` ROUTE REACHES, MEASURED OVER `envD` AND PINNED BY `#guard`:
-- 8 of the 41 reachable gadget bodies are `straightLine`, and exactly those eight are
-- `applyNatDefined`.  The other 33 contain H / measure / cif / call / a table read, which `Gate`
-- ({I,X,CX,CCX,seq}) cannot express — so their `hval` is NOT closable this way at any effort.
-- ⚠ This corrects the repo's own earlier note that `applyNatDefined` holds for "exactly two".
import FormalRV.Shor.ProgramAdapters.SignedGadgetCensus
-- ★★★★★★ THE PER-GADGET CONTRACT.  `SignedGadget dim aenv env off c m` = `c` lowers to a
-- measurement-free `BaseCom` whose composite unitary has permutation `m.pm` and sign `m.sg`.
-- Against `PreparesMaskedState`: `hval` is `m.pm = spec`, `hclean` is `m.sg ≡ false`.  Composes
-- along `seq` and `embed` (reusing `CircBaseComBridge.toBaseCom_seq`) and, via `SignedLoop`, the
-- three loop forms.  `signedGadget_refuses_mz` proves the record is UNSATISFIABLE for a measured
-- gadget, so the 33 are outside it by construction rather than by omission.
import FormalRV.Shor.ProgramAdapters.SignedGadgetContract
-- ★★★★★★ THE FIRST CLOSED GADGET.  `cxCascade`'s `hclean` is DISCHARGED (sign `fun _ => false`) and
-- its `hval` is against `cxCascadeSpec` — an EXECUTABLE closed form, not another circuit's action.
-- Pure reuse: `cxCascadeBody_correct` (Inline:1403), `cxCascadeBody_is_library` (:795),
-- `cxCascadeSpec_nontrivial` (:1431) and `toGate?_applyNat` (CircTwoRailBridge:273) already existed;
-- the only new step is the rail shift from `Circ.applyNat` to `Gate.applyNat`.
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures
-- ★★★★★★ ONE ABSTRACTION FOR ALL 41.  Measured over `envD`: after inlining, 11 of the 41 gadgets are
-- straight-line, 1 is phase-only, and 29 CONTAIN A MEASUREMENT — they differ by CLASS, not one by
-- one, so closing them individually would be the same three proofs forty times.  `BranchAction A s m`
-- (`A·|f> = (s·(-1)^(m.sg f))•|m.pm f>`) has all three as instances: a unitary block is `s = 1`, and
-- `kPlus`/`kMinus` are the release's two branches with the SAME scale and permutation but different
-- signs.  `branchAction_comp` composes ANY two, measured or not, so a whole gadget is ONE instance.
import FormalRV.Shor.ProgramAdapters.SignedBranch
-- ★★★★★★ THE MEASURED-CLASS TEMPLATE.  The two release branches differ ONLY in their sign, so
-- `branchAction_release` collapses them into ONE statement indexed by the outcome bit `b`, whose
-- sign is `b && f j` — Gidney's kickback exactly.  Folding it with the already-proved
-- `branchAction_foldl` makes an ENTIRE descending release sweep ONE `BranchAction`, which is
-- `mxDescending`, `mzDescending` and the three `gidneyMeas*Rev` leaves simultaneously.  The 29
-- measured gadgets therefore share ONE obligation instantiated 29 times, not 29 obligations.
import FormalRV.Shor.ProgramAdapters.SignedReleaseLoop
-- ★★★★★ TWO MORE CLOSED GADGETS by the IDENTICAL three-step pattern: `finalCxCascade` and
-- `accYSwapG` (the latter at its inlined form, which is where its value theorem lives).  Every
-- value theorem quoted already existed (`finalCxCascadeBody_applyNat` Inline:2260,
-- `accYSwapGBody_applyNat` :2525); the only new step per gadget is the rail shift.
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures2
-- ★★★★★ `loadConst` and `prepMaskedP` CLOSED.  Neither had a total spec — the repo had their
-- POINTWISE value (`_at`) and their FRAME (`_frame`) separately — so §1 stitches them with the
-- SAME `funext` + `List.find?` case split that `cxCascadeBody_correct` (Inline:1403) uses, then the
-- same three closure steps.  `prepMaskedPSpec` is gated on the flag, and the control shows it.
import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures3
-- ★★★★★★ THE GLOBAL PICTURE.  Two observations retire the per-gadget scaffolding:
--   (1) `hval` never needed a hand-written spec — `Gate.applyNat g` IS an executable description of
--       the value, so `signedGadget_uniform_straightLine` closes ALL 11 sign-free gadgets at once;
--       the pretty specs (`cxCascadeSpec`, `loadConstSpec`, `prepMaskedPSpec`) are readability.
--   (2) Gidney's circuit has exactly TWO kinds of factor — a unitary block and an X-basis release —
--       so `Factor` + `branchAction_factorList` folds ANY list of them into ONE `BranchAction`.
--       That covers the 11 (all blocks), the sweeps (all releases) and the 29 (mixed), with no case
--       analysis on which gadget it is.  `branchAction_release_sweep` becomes a corollary.
import FormalRV.Shor.ProgramAdapters.SignedFactorList
-- ★★★★★★ THE WELD POINT — and a DESIGN FLAW caught before it was paid for.  `PreparesMaskedState`
-- is `uc_eval u * maskedInit = maskedFinal`, i.e. about a UNITARY — but `gApproxModexp` HAS
-- measurements (29 of its 41 gadgets do), so no such `u` exists and that interface could never have
-- welded to the real circuit.  `PreparesMaskedStateUpTo A s` carries the branch's SCALE instead;
-- `s` is branch-uniform so it is a global amplitude, never a relative phase.  The old interface is
-- the `s = 1` case, so nothing is orphaned.  `branch_reaches_psi2` runs pre-to-post in one step,
-- and §3 exhibits ONE witness satisfying BranchAction + hval + hclean JOINTLY.
import FormalRV.Shor.ProgramAdapters.SignedEndToEnd
-- ★★★★★★ `hval` FOR A FOLD, BY INVARIANT.  Computing the composite `pm` of |P| prime rounds does not
-- scale; `foldl_comp_pm_invariant` makes `hval` a PER-STEP obligation instead, and
-- `hval_of_accumulation` is the accumulator instance the paper's loop4 needs.
-- ⚠ GRANULARITY TRAP, pinned as a theorem (`invariant_step_fails_mid_gadget`): the invariant
-- `g = enc e (acc n)` is FALSE between the factors of one gadget — mid-gadget the ancillas are
-- dirty — so it must be instantiated at GADGET boundaries, never per factor.  Two levels:
-- `SignedFactorList` folds factors into a gadget, this folds gadgets.
import FormalRV.Shor.ProgramAdapters.SignedValueInvariant
-- ★★★★★★ `hval` FOR MODULAR ACCUMULATION — a DESIGN FLAW REPAIRED, and the arithmetic PROVED.
-- `hval_of_accumulation`'s step was quantified over ALL gadgets (`∀ n k`), i.e. it demanded that
-- EVERY gadget advance the accumulator identically — false the moment the list has distinct
-- gadgets, which `loop4` does (one per window, each adding its own `C_{j,k}`).  `hval_of_advance`
-- gives each gadget its own `adv k`.  Then `foldl_modAdd` proves the closed form
-- `foldl (x + c k) % M = (a + Σ c k) % M` — this IS main.tex:384-397's `Ṽ` — and `hval_modAccum`
-- composes them, so a list of modular-add gadgets satisfies `hval` against the paper's own sum.
import FormalRV.Shor.ProgramAdapters.SignedModAccum
-- ★★★★★★ THE THIRD LEVEL.  `Ṽ` is a DOUBLE sum (main.tex:384-397), and the levels are not
-- interchangeable: inside `loop4` the machine is canonical after each window gadget, but
-- `loop1`/`loop3` mutate `Q_dlog`/`Q_residue` and restore them only at the PRIME-ROUND boundary.
-- So: factors (not canonical between) < windows (canonical) < rounds (canonical).
-- `foldl_modAdd_nested` is the arithmetic of the outer two — it IS `Ṽ` — and `round_advance` is
-- stated over an ARBITRARY base map so one round's conclusion is the next round's hypothesis.
import FormalRV.Shor.ProgramAdapters.SignedNestedAccum
-- ★★★★★★ THE ENCODING MUST BE INJECTIVE — a gap between the Lean and the prose, closed.
-- `maskedFinal_by_outcome` is true as an equation about an INDEXED SUM with no hypothesis on `enc`.
-- But its READING — "|psi_2> is uniform on R(v)" — fails if two index pairs denote the same basis
-- vector, because then the terms ADD (`enc_collision_doubles_the_amplitude` exhibits `2c`).
-- `EncInjective` is therefore load-bearing for the reading, and is now a stated hypothesis:
-- `maskedFinal_indices_injective`.  Together with `output_fibre_inj` (no two MASK values collide)
-- it is what makes the state uniform.  §2 gives a concrete injective encoding so it is satisfiable.
import FormalRV.Shor.ProgramAdapters.SignedEncoding
-- ★★★★★★ THE SPECIFICATION LAYER — spec-driven, so the rest is a CHECKLIST.  `AccumSpec` is a
-- standalone structure with exactly two fields: `value` (the gadget adds its constant mod M AND
-- lands back CANONICAL — the `del_by_equal_to(0)` obligation, stated where it cannot be forgotten)
-- and `phase` (the vent obligation, per gadget).  `endToEnd_of_specs` is the CLOSURE THEOREM:
-- once `AccumSpec` holds for every gadget, the circuit half is done — no further design, machinery
-- or arithmetic.  Both fields are shown load-bearing by counterexample in §4.
import FormalRV.Shor.ProgramAdapters.SignedSpec
-- ★★★★★★ THE SPEC, INDEXED BY THE EXPONENT — an `E = 1` flaw found by STRESS-TESTING the spec.
-- `endToEnd_of_specs`'s `henc` forces every in-range exponent to equal one fixed `e`
-- (`old_closure_forces_E_one` exhibits it), so it covered a SINGLE exponent — useless for period
-- finding, which is about the relation BETWEEN exponents.  Cause was in the SPEC: `AccumSpec`'s
-- contribution `c` was one number, but `loop4` adds `r_{i,k}(e)·C_{i,k}`, which varies with `e`.
-- `AccumSpecAll` reads the contribution AT the exponent; `henc` then disappears and `E` is free.
import FormalRV.Shor.ProgramAdapters.SignedSpecAll
-- ★★★★★★ THE SPEC AS A CHAIN OF HOARE TRIPLES, pre/post DISTINCT — found by MEASUREMENT.
-- `.recycle_design/validate_g25_spec_probe.py` instruments the exact simulator at every canonical
-- point of `approx_modexp`: the rest of the machine IS a function of the exponent alone (Q1 OK at
-- all points) and the state IS determined by (exponent, resultValue) (Q3 OK) — but it is a
-- DIFFERENT function at every point (Q2 DIFFERS 7/7 and 9/9), because `Q_dlog` holds `S_i(e)` and
-- `Q_residue` holds `r_i(e)` mid-round.  So ONE `enc` on both sides is unsatisfiable except at the
-- two ends.  `StepSpec encPre encPost` fixes it; `stepSpec_chain` matches post to pre along the list.
import FormalRV.Shor.ProgramAdapters.SignedStepSpec
-- ★★★★★★ THE UNIVERSAL GADGET OBLIGATION — spec-driven ENFORCED STRUCTURALLY, not by convention.
-- All five specification errors so far were theorems that were TRUE about the WRONG statement, and
-- a convention cannot catch that.  `GadgetCert` is a RECORD carrying `Pre`, `Rel` and the proofs as
-- FIELDS, so a gadget cannot enter the chain without exhibiting the specification it satisfies, and
-- reading a certificate tells you what was proved without reading any proof.  `GadgetCert.comp`
-- REQUIRES `A.Matches B`, so "post of one implies pre of the next" is an argument you cannot omit —
-- exactly the mismatch the probe found.  `StepSpec`/`AccumSpecAll` retrofit as instances (§3).
import FormalRV.Shor.ProgramAdapters.SignedGadgetCert
-- The SAME structural discipline, generalised from +/-1 signs to arbitrary PHASES.  `GadgetCert`'s
-- `sg` field is a Bool, so it cannot express a QFT ladder step (exp(-i.pi/2^k) is not +/-1 for
-- k >= 1); `PhaseCert` carries an ANGLE instead, composing by addition where signs composed by xor.
-- Every `GadgetCert` embeds via `PhaseCert.ofGadgetCert`, so there is still ONE entry point.
import FormalRV.Shor.ProgramAdapters.PhaseCert
-- ★★★★★★ EVERY CLOSED GADGET AS A `GadgetCert` — the enforcement applied backwards AND forwards.
-- Backwards: `GadgetCert.ofSignFree` routes all five previously-closed gadgets through one entry
-- point, each carrying its closed-form spec as the certificate's `Rel`.
-- Forwards: the enforcement immediately FOUND something — `release_alone_forces_degenerate_Pre`
-- proves a bare release CANNOT be certified, because its sign `b && f j` does not vanish on the
-- states it exists to handle.  Only release-AND-vent together can be, and `releaseVentCert` is that
-- pair, with the vent equation as the constructor's hypothesis — the only place it can live.
import FormalRV.Shor.ProgramAdapters.SignedCertInstances
-- ★★★★★★ THE CONSOLIDATED SPECIFICATION.  Walking the chain backwards found ONE remaining gap:
-- `GadgetCert.Rel` is a RELATION (so a gadget may under-specify) but the weld needs an EQUATION, and
-- nothing bridged them — `cert_pm_eq` does, pointwise.  `ProgramSpec` then bundles every remaining
-- obligation in one structure, and `programSpec_closes` proves that PRODUCING ONE CLOSES THE
-- CIRCUIT HALF.  Note there is no `hclean` field: it was discharged inside `GadgetCert.phase`,
-- which is why the certificate had to carry it.  `trivialProgramSpec` shows the structure is
-- inhabited, so the closure theorem is not about nothing.
import FormalRV.Shor.ProgramAdapters.SignedProgramSpec
-- ★★★★★★ THE VENT EQUATION, CHARACTERISED — satisfiable IFF the released wire is a function of the
-- rest.  The release RESETS the wire, so the vent must recover the PRE-release flag from a state
-- that no longer contains it.  SUFFICIENT: given `phi` blind to that wire with `f j = phi f`, the
-- correction `b && phi ·` is CONSTRUCTED (`vent_of_flagRecoverable`) — no table, no assumption.
-- NECESSARY: two states agreeing off the wire but differing at it admit NO vent
-- (`vent_forces_flagRecoverable`).  So the last obligation of the measured class is a VALUE fact —
-- "the wraparound qubit really is the borrow bit" — on a rail the repo already has.
-- ⚠★★★★★★ REPAIRED 2026-08-02: this constructor first took the flag hypothesis UNCONDITIONALLY, and
-- that form is CONTRADICTORY at every wire — `φ` cannot both ignore wire `j` and equal it
-- (`flagRecoverable_unconditional_is_contradictory`; equivalently no `τ` exists at all,
-- `unrestricted_vent_is_unsatisfiable`).  All 29 measured gadgets were routed through an empty
-- hypothesis.  The obligation now carries the REACHED SET `P`, and `MeasuredObligation` additionally
-- demands that `P` contain a state whose released wire is SET — without which the certificate would
-- cover only the states the release is not for.  The old non-vacuity witness proved its two facts
-- SEPARATELY and never checked them against the constructor's own hypotheses, which is exactly how
-- the unsatisfiable form survived; `ventWitness_is_jointly_satisfiable` now checks them jointly.
import FormalRV.Shor.ProgramAdapters.SignedVentClosure
-- ★★★★★★ THE OBLIGATION REGISTRY — all 41 gadgets, class, spec and status IN ONE PLACE, and
-- UNCHEATABLE.  The classification is COMPUTED from `envD` and pinned by `#guard` (11 signFree /
-- 1 phaseOnly / 29 measured, with the names pinned too), so a changed gadget body breaks the build
-- rather than leaving the registry stale.  And `ClosedGadget` carries the actual `GadgetCert` plus
-- `classOk : classifyName name = cls`, so a gadget cannot be listed as closed without exhibiting a
-- certificate, nor mislabelled into an easier class (`cannot_register_measured_as_signFree`).
import FormalRV.Shor.ProgramAdapters.SignedObligationRegistry
-- Three more gadgets certified — and the first whose value theorem is NOT total.  `finalCxCascade`
-- and `accYSwapG` go through `ofSignFree` on verified gates.  `powerProduct` cannot: `ppBody_value`
-- gives the pp band ONLY, under a clean-band hypothesis, and no total spec is stitchable because
-- `ppBody_frame_below` is ONE-SIDED.  So its certificate uses `Pre` for the clean band and a `Rel`
-- that constrains only the band — which is what `GadgetCert` was designed for, and
-- `powerProductCert_rel_underdetermines` records the consequence: a partial certificate may sit in
-- the middle of a chain but can never close one.
import FormalRV.Shor.ProgramAdapters.SignedCertInstances2
-- ★★★★★★ THE MEASURED CLASS IS NOT 29 UNIFORM OBLIGATIONS.  Computed from the frozen bodies and
-- pinned: 29 = 18 `releaseOnly` + 10 `releasePaired` + 1 `ventOnly` (`ventCorrectAt`).  A
-- release-only gadget (`mxDescending` = `forRange: H ⨾ mz`) contains NO phase correction, so by
-- `release_alone_forces_degenerate_Pre` it has NO certificate on the states it exists to handle —
-- its vent is applied by the CALLER, and the certifiable unit is the composite.  ⚠ `hasVent` must
-- look for a `cif` carrying a PHASE, not for a `cif`: `Circ.mz = measure ⨾ cif (X q)`, so every
-- release has one, for the reset.  The three-way split was found by asserting a TWO-way one and
-- watching the exhaustiveness `#guard` fail.
import FormalRV.Shor.ProgramAdapters.SignedMeasuredSplit
-- ⚠★★★★★★ THE VENT IS DEFERRED, so the per-cell `releaseVentCert` is the WRONG SHAPE for the frozen
-- program.  The only `ventCorrectAt` call (`Gidney2025Direct.lean:1111`) passes mBase = tgtBase =
-- helpBase+1 and stride = tgtStride = 3 — the `Z` lands on the very wire that was measured and RESET.
-- It cancels because `unloop3` runs in between and RESTORES the value ("fires exactly where unloop3's
-- helper again holds P_{j-1}").  `DeferredVent` makes the interval `U` explicit; the obligation is
-- `hrestore : (U.pm (update f m false)) tgt = f m` plus sign-freedom of `U`, and
-- `DeferredVent.sign_cancels` discharges the phase from those two alone.  ⚠ With `U = id` the
-- equation collapses to `f m = false` (`identity_interval_forces_clear_wire`) — i.e. the per-cell
-- model is exactly the degenerate case, so the interval is load-bearing, not a detail.
import FormalRV.Shor.ProgramAdapters.SignedDeferredVent
-- ★★★★★★ THE FIRST MEASURED GADGET CELL CLOSED.  `powerProductRelease`'s cell is `H m ⨾ measure m ⨾
-- cif m (CZ (ppBase+S) (addrBase+i) ⨾ X m)`: the vent is ADJACENT and its CZ lands on two wires other
-- than the released one, so the flag `φ f = f (ppBase+S) && f (addrBase+i)` genuinely ignores it.  The
-- vent equation is then the pure arithmetic recurrence `ppSpec k addr (S+2^i) = ppSpec k addr S &&
-- addr i`, ALREADY PROVED at `GE2021/Unlookup/Value.lean:174`.  ⚠ SCOPE: one cell at fixed (i,S); the
-- forRange fold over cells is NOT done.
import FormalRV.Shor.ProgramAdapters.SignedPPRelease
-- ⚠★★★★★★ THE REGISTRY WAS CHEATABLE, AND IS NOW LINKED.  `ClosedGadget`'s only cross-field invariant
-- was `classOk` (the class LABEL), leaving `cert` unconstrained by `name` — so the identity
-- certificate could be registered as `cxCascade`.  `theRegistryCheat` COMPILES that counterexample, so
-- the false "uncheatable" claim cannot quietly return.  `RealizedGadget` adds the missing field,
-- `realizes : SignedGadget dim [] env 0 body cert.map`, tying the cert's map to the frozen body, and
-- all five sign-free gadgets are re-registered through it.  Nothing new had to be proved: the five
-- `*_signed_contract` theorems already concluded at exactly those maps and `*Body_is_library` already
-- anchored each body to `envD` by `rfl`.  ⚠ Impossibility of a wrong entry is NOT proved — that needs
-- `f_to_vec ≠ 0`, which the repo lacks; §4 reaches "same unitary, same vector" and stops there.
import FormalRV.Shor.ProgramAdapters.SignedRegistryLink
-- ★★★★★★ THE ENFORCING ABSTRACTION — a spec that CANNOT BE STATED without its circuit.  Every vacuity
-- in this layer had one shape: a spec drifting free of the circuit (`GadgetCert` has NO circuit field;
-- `ClosedGadget` never related `cert` to `name`; `PairedObligation` never joined its conjuncts;
-- `straightLine_preparesMaskedState` ignored its own `Circ`).  Repairing them one at a time does not
-- stop the next one, so `CircuitCert` makes `body : Circ` a FIELD and `realizes : RealizedBy dim env
-- body map` MANDATORY.  `RealizedBy` is an INDUCTIVE (`unitary` from `LowersToUnitary`, `seq` from
-- the existing `signedGadget_seq`), so it has no back door: a new kind of gadget needs a new
-- constructor, which is a visible edit.  `circuitCert_spec_holds_on_the_circuit` extracts from ANY
-- certificate that the body lowers, the map IS its signed action, and the spec holds — the theorem
-- that could not even be STATED for `GadgetCert`.
-- ⚠⚠ CORRECTED: I claimed `RealizedBy`'s lack of a measured constructor meant "a body containing
-- `measure` cannot be realized", so the 29 measured gadgets could not be certified.  An adversarial
-- attack falsified it.  `comUnitary` does refuse `Com.meas`, but `Circ.toBaseCom` DISCARDS subterms
-- before emitting any `Com`: it lowers only the TAKEN `.ite` arm, and never visits an EMPTY loop body.
-- `measure_can_lower_to_a_unitary` pins the counterexample by `rfl`.  Worse, the consequence fails at
-- the very gadget I named — `powerProductRelease` is two loops over `k` then an unconditional
-- `X (ppBase)`, so at `k = 0` it lowers measure-free AND its map is a real bit flip, passing `acts`
-- too.  The TRUE invariant is about the LOWERING, not the syntax; the dodge is blocked by
-- `AtomicCert.notMeasured` (see `SignedSpecChain`).
import FormalRV.Shor.ProgramAdapters.SignedCircuitCert
-- ★★★★★★ THE SPEC CHAIN — and the two holes `CircuitCert` still left.  (1) `body : Circ` could be ANY
-- term, so a certificate might describe a circuit invented to make the proof go through; `AtomicCert`
-- pins it with `srcOk`/`inlined` against `envD`, and `certChain_body_is_frozen` PROVES by induction
-- that anything a chain certifies has only frozen gadget bodies at its leaves.  (2) an inert gadget
-- satisfies everything trivially — not hypothetical: `Gidney2025Vocab.lean:284-288` records
-- `ventCorrectAt` once being an EXACT IDENTITY that its guard certified anyway — so `acts` demands
-- `∃ f, Pre f ∧ map.pm f ≠ f`.  ⚠ `acts` is an ATOM-ONLY obligation: a compute/uncompute pair really
-- IS the identity (`uncompute_pair_is_inert`), and G25 is built from such pairs, so requiring it of
-- composites would reject the paper's own structure — a guard at the wrong granularity certifies
-- nothing.  `preInhabited` + `relDetermines` kill the last two content-free shapes (`Pre := False`,
-- `Rel := True`), and both lift to chains.  `relDetermines` is also exactly what `cert_pm_eq` needs.
import FormalRV.Shor.ProgramAdapters.SignedSpecChain
-- ★★★★★★ THE CHAIN REACHES THE END-TO-END CLAIM.  `programSpec_closes` was true of an ARBITRARY
-- matrix: `ProgramSpec.A` is a field and `hbranch` merely asserts it matches a map, so nothing tied
-- the end-to-end theorem to `envD`.  `CircuitProgramSpec` has NO operator field — the operator is
-- EXTRACTED from the chain's lowering — and `circuitProgramSpec_closes` concludes three things at
-- once: the body is a `FrozenComposite`, it lowers to `u`, and `u` carries `maskedInit` to the
-- paper's |ψ₂⟩ fibres.  ⚠ THE HYPOTHESES ARE NOT YET MET BY THE FROZEN PROGRAM, and that is proved
-- rather than asserted: `realizedBy_requires_a_unitary_lowering` + `comUnitary_rejects_meas` show no
-- measured gadget can enter a chain, and `approx_modexp` contains 29 of them.  So this is the ROUTE,
-- walked so far only by a witness; `FrozenComposite` also does not pin the leaf ORDER.
import FormalRV.Shor.ProgramAdapters.SignedCircuitProgram
-- ★★★★★★ BLOCKER 2's CORE ARROW — the measured route, with the operator ANCHORED to the lowering.
-- The obvious fix (let a certificate carry an operator `A` plus a proof it acts as the map) would
-- REINTRODUCE the `ProgramSpec.A` hole, so `BranchOp C A` is an inductive relation whose every
-- constructor mirrors a `BaseCom` constructor — `A` is forced by `C`'s structure, never supplied.
-- A RELATION, not a function: `k` measurements give `2^k` branches.  ⚠ `Circ.mz` lowers to TWO
-- `Com.meas` on one wire (`.measure` then `.cif`), so mismatched branches exist — they are the `0`
-- operator by `proj_mul_proj_ne`, which no `BranchAction` satisfies, so they self-filter.
-- `releaseCell_realizes`: the cell's lowering has a branch acting as `releaseMap j o` at `relAmp`.
import FormalRV.Shor.ProgramAdapters.SignedBranchRealize
-- ⚠★★★★★★ BLOCKER 1, DIAGNOSED — NOT CLOSED.  `CircuitCert.comp` needs `B.env = A.env`, but atoms
-- carry per-gadget parameter envs and `loadConst`/`prepMaskedP` both bind `W`, `cxCascade`/
-- `finalCxCascade` both bind `n`.  One env gives one value per name
-- (`shared_env_forces_equal_param`), and envs are compared as LISTS so even disjoint names fail
-- (`disjoint_param_envs_are_still_unequal`) — which is why `CertChain.step` has never been applied to
-- two real gadgets.  Root cause: an atom is modelled on the RAW body, not the EXPANDED CALL SITE
-- (`callSiteBody`), which carries no parameters and so lives in the shared caller env.
-- `toBaseCom_substE` is already proved and is the master key; the ONE missing piece is an
-- env-weakening congruence for `toBaseCom`, which does not exist in this repo.
import FormalRV.Shor.ProgramAdapters.SignedChainEnv
-- ★★★★★★ BLOCKER 1 CLOSED — TWO REAL GADGETS CHAINED.  ⚠ My diagnosis above named the missing piece as
-- an env-weakening congruence and said none existed.  The OBSTRUCTION was right; the REMEDY was wrong.
-- `toBaseCom_substE_litSub` (already proved) at `env = []` gives `β ++ [] = β`, so a gadget's
-- SUBSTITUTED body at the EMPTY env IS its raw body at its own parameter env — no weakening needed,
-- because the substituted body has no parameters to look up.  Every gadget certifies at `env = []`,
-- `henv` becomes `[] = []`, and `cxThenLoadConst` is the first composite of two frozen gadgets, with
-- `cxThenLoadConst_body` proving its body is the CONCATENATION.  I had searched for a congruence in
-- `env` when the repo held a substitution lemma ELIMINATING `env`.
import FormalRV.Shor.ProgramAdapters.SignedCallSite
-- ★★★★★★ THE CONSOLIDATED SPEC CHAIN — ONE certificate for both kinds of gadget, and the per-gadget
-- obligation as a TYPE.  `CircuitCert` (unitary, via `RealizedBy`) and the release cell's
-- `RealizedBranch` were two rails that could not compose, so `approx_modexp` — which interleaves
-- unitary blocks with release cells — had no single object.  `UCert` carries `(A, s)` and uses
-- `RealizedBranch`, covering both; `realizedBranch_seq` closes the rail under sequencing.
-- ⚠ WIDENING IS NOT WEAKENING: `A` is a FIELD but never free — `realizes`'s first conjunct pins it to
-- the body's own lowering via `BranchOp`, which is exactly what `ProgramSpec.A` lacked.
-- `GadgetObligation` answers "what do we prove per gadget": the call site, the certificate, and the
-- three anti-vacuity guards; producing one IS closing that gadget (`gadgetObligation_closes`).
-- ⚠ `releaseCellUCert` is the first MEASURED certificate but covers only the `+` outcome — the `−`
-- branch is provably not phase-clean alone (`releaseCell_minus_is_not_phase_clean`), which is the vent
-- obligation showing up in the type rather than being assumed away.
import FormalRV.Shor.ProgramAdapters.SignedUnifiedCert
-- ★★★★★★ THE FIRST COMPLETE MEASURED GADGET — `mxDescending`, realized on the unified rail.
-- `SignedUnifiedCert` opened the measured route but could only apply it to a release CELL, and no
-- `envD` entry IS a bare cell.  `mxDescending_is_a_release_sweep` closes that by `rfl`: the frozen
-- body (`Gidney2025Vocab.lean:137-140`) IS `forRange k < W (releaseCellE …)`, a loop of release cells.
-- Of the three pieces needed, two already existed — `toBaseCom_forRange_foldl` (the lowering of a
-- loop is a left fold of `useq` over `cskip`) and `branchAction_release_sweep` (the matching fold of
-- release actions).  Only `branchOp_foldl` was missing, and it is nine lines of induction.
-- ⚠ TWO THINGS IT DOES NOT SAY.  (1) It is a VALUE-rail statement: `mxDescending` is NOT phase-clean
-- and cannot be — it is `releaseOnly` (1 of 18), contains no correction, and its sign fires on any
-- set wire (`mxDescending_sign_fires_on_a_set_wire`), so a `Pre := True` `UCert` is impossible and the
-- vent belongs to its caller.  (2) `mxWire` is written `0 + (… - (0 + k))` deliberately: `off` is `0`
-- and the fold binds the loop variable to `lo.eval env aenv + k`, and `0 + k` is NOT definitionally
-- `k` in `Nat` — writing `k` there makes the assembly fail to unify.
import FormalRV.Shor.ProgramAdapters.SignedMeasuredGadget
-- ★★★★★★ THE MIXED CHAIN — a UNITARY gadget and a MEASURED gadget in ONE certificate.  `cxThenMx` is
-- `cxCascade ⨾ mxDescending`: the operator is derived from the CONCATENATED body's own lowering, the
-- body is proved to be the concatenation (`cxThenMx_body`), and the spec holds on it
-- (`cxThenMx_spec_on_circuit`).  That is the shape `approx_modexp` is made of.  The measured rail
-- reaches `env = []` by `realizedBranch_substE_lit` — the same `toBaseCom_substE_litSub` route the
-- unitary rail used, and it needs NO capture side condition because literals have no free variables.
-- `UFrozen`/`UAtom`/`UChain` restate the frozen guarantee at the CALL SITE (the object that
-- composes), and — unlike an earlier draft where the guarantee was proved but never instantiated —
-- `cxThenMx_is_a_chain` and `cxThenMx_body_is_frozen` apply it to the real composite.
-- ⚠ THE MEASURED HALF IS THE ALL-`+` BRANCH ONLY: one branch of `2^W`.  That is not a cheat but it is
-- not the general case either — `mxDescending` has no correction, so `mx_all_plus_is_clean` and
-- `mx_one_minus_is_not_clean` bound the result from both sides and the other branches need the
-- caller's vent.  `SignedReleaseLoop`'s own header warns against quoting the all-`+` case as general.
import FormalRV.Shor.ProgramAdapters.SignedMixedChain
-- ★★★★★★ THE ADDER BRIDGE — the frozen cells ARE the verified ripple-carry cells, all three by `rfl`.
-- `gidneyFirst`/`gidneyInterior`/`gidneyLast` had no closed-form spec on the G25 side and I was about
-- to write three.  Grepping first found `FormalRV/Arithmetic/RippleCarryAdder/` — a whole verified
-- Gidney adder this layer had never referenced, with `read_idx i = 3i`, `target_idx i = 3i+1`,
-- `carry_idx i = 3i+2` and per-cell `…_applyNat` lemmas already pinned to closed-form post-states.
-- The frozen bodies are those gates, gate for gate and index for index, so §2 INHERITS the specs
-- rather than re-deriving the arithmetic.
-- ⚠★★★★★★ AND A BOUNDARY DEFECT, found NUMERICALLY before any of this was proved
-- (`.recycle_design/validate_gidney_adder_cells.py`, 32/32 and 64/64 with a discriminating negative
-- control): `3*(i-1)+2` is `Nat` subtraction, so at `i = 0` it truncates to `2 = 3i+2` and the
-- incoming-carry `CX` has CONTROL = TARGET, which CLEARS the wire.  `gidneyInterior` is safe — its
-- call site guards with `ite (nonzero i) … gidneyFirst`.  **`gidneyLast` is NOT**: `gidneyForward n =
-- gidneyForwardProp (n-1) ⨾ gidneyLast (n-1)` has no guard, so at `n ≤ 1` the carry the `CCX` just
-- computed is destroyed (`gidneyLast_zero_destroys_the_carry`, vs `gidneyLast_one_keeps_the_carry`).
-- ⇒ `gidneyForward` is correct only for `n ≥ 2`.  The imported `…_applyNat` lemmas stay TRUE at
-- `i = 0` (their post-states carry the same truncation) — the defect is in the ARITHMETIC reading.
-- ★ AND THE CHAIN IS CLOSED END TO END: frozen `envD` body ⇒ `…L` circuit ⇒ `toGate?` ⇒ transcribed
-- gate ⇒ verified adder cell ⇒ closed-form post-state (`gidney{First,Interior,Last}_frozen_to_spec`),
-- every arrow `rfl`.  ⚠ REUSE AGAIN: the three bodies as `Circ` and their `rfl` anchors to the frozen
-- library ALREADY existed (`GE2021/StraightLineLeafSemantics.lean:50-99`, `the_four_are_library`) — I
-- was about to redefine them; only the `toGate?` link was actually missing.
import FormalRV.Shor.ProgramAdapters.SignedAdderBridge
-- ★★★★★★ `powerProductRelease`'s CELL ON THE DENSITY RAIL — the vent discharged from ARITHMETIC.
-- Pure composition of two things already proved: `ppRelease_flag_recoverable` (the released ancilla
-- holds the AND of the CZ's two controls, from the power-product recurrence `ppSpec_add_two_pow` —
-- no circuit) and `MeasuredANDUncompute.measANDUncompute_basis` (Gidney's AND-uncompute maps `|f⟩⟨f|`
-- EXACTLY to the cleared state at the DENSITY layer, under `hf : f c = (f a && f b)`).  The second's
-- hypothesis is literally the first's conclusion.  ⇒ STRONGER than `mxDescendingUCert`, which held
-- only on the all-`+` branch: here BOTH outcomes are covered, because the CZ fixup cancels the
-- kickback — the `releaseOnly` vs `releasePaired` distinction showing up in what is provable.
-- ⚠ TWO THINGS NOT CLAIMED, both recorded as theorems rather than prose: (1) the frozen lowering is
-- NOT syntactically `measANDUncompute` — `.measure` and the following `.cif` emit TWO `Com.meas`,
-- and although the extra projection is idempotent that identification is not proved here;
-- (2) `ppReleaseCell_flag_holds_on_every_branch` supplies the per-branch HYPOTHESIS of
-- `measANDUncompute_perfect`, it does not conclude the superposition is uncomputed.
import FormalRV.Shor.ProgramAdapters.SignedPPReleaseDensity
-- ★★★★★★ THE DOUBLE MEASUREMENT IS REDUNDANT — closing the gap the previous module flagged, and the
-- SUPERPOSITION form.  The frozen `Circ.mz`-shaped lowering measures the released wire TWICE
-- (`.measure` emits `Com.meas q cskip cskip`, the following `.cif` emits another), while
-- `measANDUncompute` has ONE.  And `Com.meas n cskip cskip` IS `DensitySem.measure n`, the dephasing
-- channel — so the question is whether dephasing before measuring the SAME wire changes anything.
-- `measure_then_meas_redundant` proves it does not: cross terms die by orthogonality
-- (`proj_mul_proj_ne`), diagonal terms collapse by idempotence (`proj_mul_proj`).
-- ⇒ REUSABLE FOR ALL 29 MEASURED GADGETS — every one lowers with the same doubled measurement.
-- ⚠ It needed `proj q dim b` SELF-ADJOINT, to collapse `PᴴPᴴ` into `Pᴴ`; the repo proved `proj0`/`proj1`
-- Hermitian INLINE (`DensityPtrace.lean:274-277`) but never named the padded fact, so §1 supplies it
-- from `pad_u_conjTranspose`.  §3 then feeds the per-branch flag condition to
-- `measANDUncompute_perfect`: a SUPERPOSITION is uncomputed with every branch at the SAME amplitude,
-- so no relative phase and no which-path information survive the release.  That is the physically
-- meaningful statement — the machine is never in a basis state.
import FormalRV.Shor.ProgramAdapters.SignedDoubleMeas
-- ★★★★★★ THE `mx_rz` CELL'S CHANNEL — the `c_equiv` route `CircMzFragment` explicitly RULED OUT.
-- That module is the repo's machinery for this exact fragment and names `powerProductRelease`; on the
-- term mismatch it concluded "`mzChan_ne_egate_toCom_mz` shows the two rails' TERMS differ … ⇒ No
-- `c_equiv`, no `EGate.toCom`", and worked around it by restricting to the `pureOf` column with
-- `dSem` as carrier.  The term refutation is CORRECT and is not contradicted here — but
-- `measure_then_meas_redundant` shows the two terms denote the SAME CHANNEL, so the `c_equiv` route
-- was available after all.  `mxRzCell_channel_drops_bare_measure` is general in the phase fixup `P`
-- and the offset, so it covers EVERY `mx_rz` cell in the frozen program, and `mxRzCell_transfer`
-- turns it into a transfer rule: anything proved of the one-measurement channel holds of the frozen
-- cell's.  ⚠ TERM ≠ CHANNEL — §3 keeps both facts side by side so neither reading can collapse.
import FormalRV.Shor.ProgramAdapters.SignedMxRzChannel
-- ★★★★★★ THE RECORDED X-BASIS RELEASE — the cell an earlier round called "unrepresentable".
-- `gLoop3Step` limb 6 ends `H q ⨾ measure q s ⨾ cif s (X q)` with the SLOT `s` different from the
-- WIRE `q`, and the whole density column for the step was RETRACTED on that basis.  The retraction
-- was wrong twice over: the slot/wire divergence is an artefact of `Circ.toBaseCom` (which discards
-- the slot), not of the physics; and the program never DISCARDS the record — `gUnloop3Step` reads
-- slot `s` to form the paper's pass-2 XOR guard.  On `toBaseComFF` the cell is an ordinary
-- classical-quantum step: `pureOf f ↦ ½ • pureOf g + ½ • pureOf (g with the record bit set)`, with
-- `g = update f (off+q) false` THE SAME in both summands — two pure, half-weight branches that
-- differ only in the record wire.  ★ And `mxAt_named_sign` writes the coherence factor down:
-- the record-1 branch amplitude is exactly `(−1)^{f q}` times the record-0 branch's, at the VECTOR
-- level, where a density statement cannot see it.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordedRelease
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordFragment
-- ★★★★★★ THE RETRACTION UNDONE AT THE STEP LEVEL: `dFragR (gLoop3StepOn …) = true` and
-- `dFragR (gUnloop3StepOn …) = true`, ∀ argument expressions, on the record-aware FF rail.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.RecordedStepFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PerPrimeRecordChannel
-- ★★★★★★ `hP` DISCHARGED — the step `Unlookup/MeasuredRelease.lean:159-161` names as outstanding:
-- "the remaining hypothesis of those theorems is `hP` … For `powerProductRelease` that correction is
-- a `CZ`, and discharging `hP` is the next step."  `measBitUncompute_perfect`
-- (`MeasuredLookupUncompute.lean:207`) takes four inputs and ALL FOUR are already proved: `φj` is
-- `ppReleaseFlag`; `hP` is `f_to_vec_CZ` (a `CZ` IS the diagonal `(-1)^{f a ∧ f b}`); `hφ` is
-- `ppReleaseFlag_ignoresWire`; and `hbit` is `ppRelease_flag_recoverable`.  So the frozen release
-- cell's density correctness ON A SUPERPOSITION closes by composition, through the library's own
-- headline theorem rather than around it.
-- ★ AND THE DIVISION OF LABOUR IS EXPLICIT (`hbit_is_the_arithmetic_step`): `hP`/`hφ` are structural,
-- while `hbit` is the power-product recurrence `ppSpec_add_two_pow` — the ONLY new mathematics in the
-- chain, and the one obligation the physics library could not discharge for itself.
import FormalRV.Shor.ProgramAdapters.SignedPPReleaseHP
-- ★★★★★★ THE `phaseOnly` CLASS'S ENTRY POINT — it was never missing, it is a different ROLE.
-- `SignedObligationRegistry` recorded `maskedPhaseFlips` as "the one class with no entry point yet".
-- ⚠ THAT FRAMING WAS WRONG, and the type says why: every certificate must discharge
-- `phase : map.sg f = false`, and a CZ layer's sign is `f a && f b`, which FIRES whenever both
-- power-product wires are set (`phaseOnly_has_no_sign_free_certificate`).  So no certificate with an
-- inhabited precondition can exist for it — same shape as `release_alone_forces_degenerate_Pre`.
-- It is not a gadget awaiting an entry point; it is the object that CANCELS other gadgets' signs, and
-- it enters the design as the correction `P` of a measured uncompute — the `hP` slot
-- `SignedPPReleaseHP` filled one step earlier without recognising it as this class's entry.
-- ⇒ the three classes are three ROLES, not three difficulty levels (`the_three_roles`): `signFree`
-- contributes no sign and is certifiable alone; `measured` contributes a kickback and is certifiable
-- only PAIRED; `phaseOnly` IS the correction, and its not being certifiable alone is not a gap.
-- ★ The sign is STATE-DEPENDENT (`phaseOnly_sign_is_state_dependent`), so it cannot be dismissed as a
-- global phase — which is exactly why it must be cancelled by a matching release.
import FormalRV.Shor.ProgramAdapters.SignedPhaseOnlyEntry
-- ★★★★★★ THE DISCHARGE LEDGER — which gadgets are closed, against which FIXED spec, ON WHICH RAIL.
-- Each entry is a THEOREM naming the gadget's specification with the existing discharge as its proof,
-- so an entry cannot be added without the reference typechecking — the ledger cannot drift from the
-- proofs the way a table of names would.  Specs are the repo's, unchanged.
-- ⚠ THE RAIL IS PART OF THE OBLIGATION.  `Circ.applyNat` sends `.measure`/`.cif` to the IDENTITY, so a
-- spec stated on it for a MEASURED gadget is VACUOUS — `applyNat_is_blind_to_measurement` states that
-- as a theorem, and every measured entry is therefore on `c_eval` or `RealizedBranch` instead.
-- ⚠ AND THE LEDGER IS PARTIAL BY CONSTRUCTION: `#guard ledgerCovered.length == 7` against
-- `g25Reach.length == 41`, with every covered name checked to BE a frozen gadget.  The loop, modular
-- adder and compare families are NOT claimed — counterparts were found for them but the welds were
-- not verified end to end.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger
-- ★★★★★★ LEDGER ROUND 2 — NINE more gadgets discharged against their FIXED specs, 16 of 41 total.
-- `loadConst`/`prepMaskedP`/`finalCxCascade`/`accYSwapG` (circuit-linked certs), `powerProduct`
-- (⚠ band-only, needs `hclean` — `ppBody_frame_below` is ONE-SIDED), `gidneyForwardProp`/
-- `gidneyForward` (already welded in `Inline.lean`; the latter's `2 ≤ n` IS the boundary defect),
-- `gidneyMeasFirstRev`/`gidneyMeasInteriorRev` (frozen body anchored by `mfRevBody_is_library`).
-- ⚠ `Circ.applyNat` is sound for `powerProduct` ONLY because it is SIGN-FREE; for a measured gadget
-- that rail is vacuous (`applyNat_is_blind_to_measurement`).  ⚠ AND THE `EGate` RAIL IS BOOLEAN — it
-- makes `mz` an unconditional reset whose density justification is CONDITIONAL, so the last two are
-- VALUE statements, not channel statements, and must not be quoted as the latter.
-- ⚠ `gLoop2Step` is recorded BRIDGEABLE, NOT discharged: its spec theorem exists but carries layout
-- side conditions whose supply by the frozen call sites is unchecked — `gLoop2Step_is_not_claimed`
-- keeps the counterpart-vs-discharge distinction in the build rather than in prose.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger2
-- ★★★★★★ LEDGER ROUND 3 — FOUR more (20 of 41), and TWO OF THEM COMPUTE THE SUM.  Rounds 1–2
-- discharged gadgets against post-states and action maps; `gidneyAddMeasured` and `gidneyAddNoCarry`
-- are stronger in KIND: `gidney_target_val (n+2) (denote … call "gidneyAddMeasured" …) =
-- (a+b) % 2^(n+2)` — the frozen call node's target register HOLDS the sum, an arithmetic identity
-- rather than a map identity.  Plus `gidneyMeasReverse` (`2 ≤ n`) and `lookupPP`.
-- ⚠ THE PRECONDITIONS ARE CALLER OBLIGATIONS: the `adder_input_F` shape hypotheses are NOT discharged
-- by any frozen call site, so "this gadget is correct given its interface" and "the program meets
-- that interface" stay distinct — `addMeasured_preconditions_are_caller_obligations` keeps that in
-- the build.  ⚠ AND THE GUARD CAUGHT AN OVERCLAIM OF MINE: I listed `gidneyModAddRegMeasKeep`, whose
-- weld is real, but it is NOT among the 41 reachable gadgets — `ledgerCovered3.all (· ∈ g25Reach)`
-- rejected it.  A discharge of a gadget the program never calls is not progress on the program.
-- Three more (`mzDescending`, `conditionalAddPNC`, `gLoop2Step`) were claimed discharged by the survey
-- and DOWNGRADED to bridgeable on adversarial verification.  Residual: 21.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger3
-- ★★★★★★ LEDGER ROUND 4 — two more sums (22 of 41), and the GADGET-LEVEL / PROGRAM-LEVEL boundary
-- NAMED.  `addConstMeasured` computes `(d+v) % 2^(n+2)`; `conditionalAddPNC` computes
-- `((if s.1 flag then pc else 0) + v) % 2^(m+2)` — the first entry whose SPEC CONTAINS THE GADGET'S
-- OWN CONTROL FLOW rather than abstracting it away.  Both parametric, both on `Circ.denote`.
-- ⚠★★★★★★ AND THE BOUNDARY: every `*_call_computes` entry (rounds 3–4) is stated at VARIABLE
-- arguments, `Circ.call "<name>" [GExpr.var …]`.  The frozen program does NOT call them that way —
-- `gLoop2Step`/`gUnloop2Step` pass COMPOUND expressions, and `Circ.expand1` substitutes the argument
-- GExprs into the body (`ledger_entries_use_variable_arguments`), so the expanded term at a real call
-- site is a different `Circ` and the `expand_call_*` anchors' `rfl` does not fire there.
-- ⇒ these are GADGET-LEVEL discharges ("the gadget computes this, given its interface"), NOT
-- program-level ("the call sites meet that interface").  Found by adversarially verifying a record
-- that claimed the stronger status; `the_compound_callers_are_reachable` anchors it to real callers.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger4
-- ★★★★★★ LEDGER ROUND 5 — FIVE more (27 of 41), including a LOOP STEP that computes its round.
-- `gLoop2Step`: on the FROZEN `Circ.expand envD 6 (Circ.call "gLoop2Step" …)` the `dlogBase` band
-- holds `loop2StepTwoPhase (m+2) threshold v` — the paper's own compression step, COMPUTED.  Plus
-- `gidneyMeasLastRev` (completing the reverse trio), `mzDescending` (the whole released band comes
-- back CLEAR, ∀ index), and `gLoop3`/`gLoop4Step` on the density channel.
-- ⚠⚠ THE TWO CHANNEL ENTRIES ARE PHASE-BLIND.  They conclude `c_eval C (pureOf f) = pureOf (dSem …)`,
-- and `dSem` IS DIAGONAL — `dSem (Circ.CZ a b) = dSem Circ.skip` by `rfl` (`dSem_cannot_see_a_CZ`).
-- So they cannot distinguish these gadgets from the same gadgets with every phase correction deleted,
-- and BOTH contain phase corrections.  They are VALUE statements, not phase-layer correctness, and
-- the theorem is in the file so that substitution can never be made silently.
-- ⚠ Three candidates were CLAIMED discharged by the sweep and downgraded on adversarial verification:
-- `gUnloop2Step` and `gLoop1` to bridgeable, `gLoop3Step` to OPEN (no fixed spec at all).
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger5
-- ★★★★★★ LEDGER ROUND 6 — the five remaining TOP-LEVEL LOOPS (32 of 41): `gLoop1`, `gLoop2`,
-- `gUnloop2`, `gLoop4`, `gUnloop3`, each on the density channel at every `dSafe` layout, parametric
-- in dimension, offset, every argument `GExpr` and the environment.
-- ⚠ THIS IS ONE THEOREM FAMILY, NOT FIVE INDEPENDENT RESULTS — all five are `dFrag_channel_dSem`
-- applied to the gadget's own `dFrag` witness.  Five ledger rows is honest (five distinct frozen
-- gadgets, each with its own obligations) but the mathematics is one theorem instantiated.
-- ⚠⚠ AND THE WHOLE ROUND IS PHASE-BLIND.  `dSem` is DIAGONAL, so each entry holds VERBATIM for the
-- same gadget with every phase correction DELETED — `round6_is_blind_to_the_vent` says exactly that
-- of `gUnloop3`, the gadget carrying `ventCorrectAt`.  That is the precise limit of this rail, and it
-- is why the vent needed `SignedDeferredVent`/`SignedPPReleaseHP` rather than falling out of a
-- channel statement.  ★ Each entry DOES also give TOTALITY (`toBaseCom … = some C`), which `dSem`
-- alone does not (`round6_also_gives_totality`) — two facts per gadget, only one of them diagonal.
-- ⚠ Four more gadgets have the SAME `*On_channel` shape available and are deliberately NOT claimed
-- here: taking nine rows from one family would misrepresent breadth as depth.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger6
-- ★★★★★★ LEDGER ROUND 7 — five more (37 of 41): `gidneyModAddSub`, `gidneyModAddBack`,
-- `gUnloop3Step` (quoted `*On_channel`), plus `gUnloop2Step` and `gidneyCompareRaw` obtained by
-- APPLYING the general `dFrag_channel_dSem` at a new instance — the same move the repo's own
-- `modAddSubOn_channel` makes.  The header distinguishes "quoted" from "instantiated" rather than
-- blurring them.
-- ⚠ A GUARD WEAKNESS, RECORDED IN THE FILE: I first listed `gLoop3Step` in the covered set while
-- writing only FOUR discharge theorems.  The `#guard`s check that every listed name is a real frozen
-- gadget and that none repeats — they do NOT check that a theorem exists for it.  The guard is weaker
-- than the claim it appears to police.  `gLoop3Step` was replaced by `gidneyCompareRaw` (its
-- `*On_channel` exists but carries 30+ layout hypotheses to transcribe).
-- ⚠⚠ AND THE PHASE-BLINDNESS RECURS: `gUnloop3Step` takes `ventE` as an ARGUMENT, and its entry holds
-- verbatim with that vent deleted.  ★ `the_last_two_need_the_phase_rail` proves the residual is a
-- CHANGE OF KIND, not a count: `dSem (Circ.Z q) = dSem Circ.skip`, so a channel entry for
-- `ventCorrectAt`/`ventPhaseup` would say the gadget does nothing — true on that rail, and worthless.
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger7
-- ★★★★★★ LEDGER ROUND 8 — the last FOUR (41 of 41).  ⚠ Only four remained, so this round does not
-- reach five: `gLoop3Step` and `gidneyCompare` get full diagonal-channel + totality entries;
-- `ventPhaseup` and `ventCorrectAt` are labelled TOTALITY ONLY, because `dSem` sends every `Rz` to
-- the identity (`ventCorrectAt_semantic_half_is_empty`), so their semantic half says the gadget does
-- nothing.  The totality half — that they LOWER at every `dSafe` layout — is the content.
-- ⚠ A SEARCH FAILURE, CORRECTED IN FILE: I first recorded `ventPhaseup` as "structural only, no
-- `dFrag` exists".  `ventOn_dFrag` DOES exist — under the name `ventOn`, not `ventPhaseupOn`.
-- Searching for the name I expected rather than the object nearly cost the stronger entry.
-- ★ §4 STRENGTHENS ROUND 7's GUARD: `LedgerEntry.anchored` forces a listed name to resolve in `envD`
-- to a body the entry names, and the covered list is now DERIVED from entries rather than
-- hand-written.  ⚠ Its limit is stated too: it still cannot force a semantic theorem to exist,
-- because the discharges span four rails and no single field can type them.
-- ⚠⚠ `coverage_is_not_verification`: 41/41 is a COUNT, not a claim.  Unestablished — the phase layer
-- (except `SignedPPReleaseHP`), the caller obligations (`adder_input_F`, `dSafe`, `2 ≤ n`), and the
-- program-level composition (entries use variable arguments; the program passes compound ones).
import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger8
-- ⚠★★★★★★ AUDIT OF THE LEDGER — 41/41 COVERED, but only 24/41 SEMANTIC.  Asked whether the specs are
-- FULLY discharged, the answer is NO, and this module makes the shortfall machine-checked.  The five
-- tiers PARTITION the 41 (`#guard`: disjoint, exhaustive, all in `g25Reach`):
--   A ARITHMETIC (6)  — the value computed is stated
--   B VALUE/POST-STATE (18) — the output pinned as a function of the input
--   C DIAGONAL CHANNEL (14) — ⚠ NOT semantic: holds verbatim with every phase correction DELETED
--   D TOTALITY ONLY (2) — `ventPhaseup`, `ventCorrectAt`; only "it lowers" survives
--   E ROLE (1) — `maskedPhaseFlips`, which provably cannot have a sign-free certificate
-- `only_24_are_semantic` and `tierC_cannot_see_a_correction` make the A+B / C+D boundary a THEOREM
-- rather than a judgement call.  `the_one_phase_complete_entry` exhibits the single phase-complete
-- entry (`powerProductRelease`) as the model for closing the gap.
-- ⚠ AND A PLACEHOLDER I CAUGHT IN MY OWN AUDIT: the first draft stated problem 2 as `∀ _ : Unit, True`
-- — the exact content-free shape this development spent rounds eliminating, written inside the module
-- meant to police it.  Replaced by `adder_input_shape_is_a_real_restriction`.
import FormalRV.Shor.ProgramAdapters.SignedLedgerAudit
-- ★★★★★★ WHY PARTIAL FILLING WAS POSSIBLE — and the design that forbids it.
-- ⚠ THE HONEST DIAGNOSIS: this layer ALREADY had an enforcing abstraction.  `CircuitCert`/`UCert`
-- make the circuit a field and force `value` + `phase`; partial filling is impossible there.  Rounds
-- 1–8 DID NOT USE IT — they used a `List String` ledger plus free-form theorems, whose `#guard`s
-- check names and never content, so a diagonal-channel statement and an arithmetic one were
-- interchangeable as "a discharge".  The defect is not that a rule was broken but that I built the
-- rule and then reached for a looser instrument because it scaled faster.
-- ★ THE FIX: `Discharge name grade` is an inductive whose CONSTRUCTORS are the four strengths.  There
-- is no constructor letting a diagonal proof inhabit `.arithmetic`, so "partially filled" becomes a
-- property of the TERM, not of prose.  `the_name_list_cannot_express_strength` shows the old ledger
-- literally could not distinguish `gLoop2Step` (arithmetic) from `gLoop3` (diagonal).
-- ★★★★★ AND TWO GAPS ACTUALLY CLOSED: `ventCorrectAt`/`ventPhaseup` were "totality only" because
-- `dSem` cannot see a `Z`.  They never needed a `dSem` statement — like `maskedPhaseFlips` their
-- content is that they REALISE A DIAGONAL, visible on the unitary rail via `f_to_vec_Z_uc_eval`.
-- `the_upgrade_is_not_relabelling` proves the two rails give OPPOSITE answers on the same gadget.
-- ⇒ the remaining gadget gap is EXACTLY Tier C, fourteen gadgets (`the_remaining_gap_is_fourteen`),
-- and closing it is mathematics: each needs the vent composition `SignedPPReleaseHP` does.
import FormalRV.Shor.ProgramAdapters.SignedGradedDischarge
-- ★★★★★★ FIVE TIER-C GADGETS UPGRADED — because they contain NO PHASE GATE AT ALL.  Tier C's weakness
-- is that `dSem` identifies a correction with `skip`; but blindness only costs something if there is
-- something to be blind to.  `hasPhase` COMPUTED over the frozen bodies at fuel 9 finds SIX phase-free
-- gadgets; five are claimed: `gLoop2`, `gUnloop2`, `gUnloop2Step`, `gidneyModAddSub`,
-- `gidneyModAddBack`.  For these the diagonal entry is the complete GATE content — nothing hidden.
-- ★ THE CHECK DISCRIMINATES, and that is why it is trustworthy: `gidneyCompare` is NOT phase-free
-- (its `Z ⨾ mz` tail) while its sibling `gidneyCompareRaw` is, and the loops carrying lookups are not.
-- Nine of fourteen stay in Tier C on the computation's say-so, not mine.
-- ⚠⚠ AND THE GAP THIS DOES NOT CLOSE IS NAMED AT THE MOMENT OF THE UPGRADE, not discovered later:
-- `c_eval C (pureOf f) = pureOf (…)` constrains the channel on the BASIS COLUMN only.  `|f⟩⟨f|` do not
-- span, so off-diagonal `|f⟩⟨g|` behaviour is unconstrained — and for a measured gadget that is
-- exactly where decoherence lives.  These five are PHASE-COMPLETE ON THE BASIS COLUMN, not
-- channel-correct.  Calling them channel-correct would repeat the error this thread exists to stop.
import FormalRV.Shor.ProgramAdapters.SignedPhaseFreeUpgrade
-- ★★★★★★ THE ENTIRE PHASE LAYER IS FOUR GADGETS.  Rather than attack the nine remaining Tier-C
-- gadgets one at a time, compute where the phase COMES FROM: `hasPhase` on each gadget's OWN body
-- (callees not inlined) over all 41 gives exactly `["maskedPhaseFlips", "powerProductRelease",
-- "ventCorrectAt", "gidneyCompare"]` (`the_four_phase_sources`, `rfl`).  Everything else in
-- `approx_modexp` writes no phase gate at all.
-- ★ THE SEVEN LOOPS DELEGATE: `hasPhase (ownBody) = false` while `hasPhase (expanded) = true` for
-- each, so their phase is inherited, never their own — and ALL FOUR SOURCES ARE ACCOUNTED on a rail
-- that sees phase (`every_phase_source_is_accounted`): the CZ diagonal, the Z diagonal, `gidneyCompare`'s
-- single Z tail, and `powerProductRelease`'s vent DISCHARGED from the power-product recurrence.
-- ⚠ WHAT REMAINS IS ONE OBLIGATION, NOT NINE: the FOLD — that `Circ.expand`'s substitution and the
-- loop folds carry an accounted part to an accounted whole.  Same fold
-- `SweepDeferral.shipped_sweep_defers` already performs for the release sweep.
-- ⚠ AND `only_one_source_is_cancelled`: of the four, only `powerProductRelease`'s phase is proved to
-- CANCEL; the other three are CHARACTERISED (their diagonal is known).  "Accounted" ≠ "cancelled".
import FormalRV.Shor.ProgramAdapters.SignedPhaseSources
-- ★★★★★★ THE DELEGATION MAP — ⚠ THREE upgrades, not five, and the count moves by exactly what was
-- proved.  Computing the transitive phase-SOURCE set of each delegating loop:
--   gLoop1 / gLoop3 / gLoop3Step   → [powerProductRelease]                     ← the CANCELLING source
--   gLoop4 / gLoop4Step / gUnloop3Step → + gidneyCompare, maskedPhaseFlips
--   gUnloop3                        → + ventCorrectAt as well
-- Only `powerProductRelease`'s phase is PROVED to cancel (`only_one_source_is_cancelled`); the other
-- three sources are CHARACTERISED — their phase is INTENDED, not spurious.  So the first three loops
-- move to "all phase sources cancelling", a strictly stronger status; the other four cannot, and
-- stretching them to reach five would have been the exact failure this thread exists to stop.
-- ★ `#guard` also pins that NO loop reaches an unaccounted source — the delegation is closed.
-- ⚠⚠ AND THE STRENGTH IS CAPPED HONESTLY: "all sources cancelling" is NOT "the loop's phase cancels".
-- The cancellation is proved PER CELL under `ppReached`; a loop applies many, and crossing that needs
-- the FOLD (`the_fold_is_still_required`).  Upgrading the other four is a DIFFERENT and larger
-- obligation — proving the applied phase is the INTENDED one, which needs the correction's arithmetic.
import FormalRV.Shor.ProgramAdapters.SignedPhaseDelegation
-- ★★★★★★ PROBLEM 3 CLOSED (MECHANISM) — gadget contracts transport to COMPOUND call sites.
-- `SignedCallSite` used `toBaseCom_substE_litSub`, which needs LITERAL arguments; the frozen program
-- passes compound ones (`add (mul n3 (add (v "bits") n1)) n2`), so that route stopped there.  The
-- GENERAL `toBaseCom_substE` handles it, and both its side conditions are met: `arrSyms = []` because
-- only `.idx` introduces an array symbol (`arrSyms_nil_of_idxFree`, proved by induction over `GExpr`),
-- and `AvoidsB` (capture-freedom) is decidable per call site.  `callsite_transport` is the arrow the
-- ledger entries were missing: a frozen `Circ.call` with compound arguments lowers to the callee's
-- body at `sigmaEval σ env ++ env`.
-- ⚠ MECHANISM ONLY: each entry still needs its own `AvoidsB` discharged and its contract's environment
-- matched.  Problem 3 changes from "the entries do not transport" to "two decidable checks per entry".
-- ⚠⚠ AND A VACUOUS THEOREM I CAUGHT IN THIS VERY MODULE: the first draft of §1 concluded
-- `e.arrSyms = [] ∨ e.arrSyms ≠ []` — EXCLUDED MIDDLE, true for every `e`, both hypotheses unused.
-- A tautology dressed as a lemma, inside the module whose subject is avoiding tautologies.  Replaced
-- by the real induction; `idxFree_rejects_idx` shows the hypothesis is a genuine restriction.
import FormalRV.Shor.ProgramAdapters.SignedCallSiteTransport
-- ★★★★★★ FIVE TRANSPORTS INSTANTIATED — the "two decidable checks per entry" discharged, five times.
-- Computing `loopBinders` over each callee's OWN body shows five gadgets bind nothing at all:
-- `conditionalAddPNC`, `addConstMeasured`, `gidneyAddMeasured`, `gidneyModAddSub`, `gidneyModAddBack`.
-- For a binder-free callee `AvoidsB σ []` is vacuously true — nothing exists to capture — so the only
-- remaining obligation is `arrSyms = []`, and each of the five becomes a transport at ANY arguments,
-- compound included: the frozen call site lowers to the callee's body at `sigmaEval σ env ++ env`.
-- ★ Vacuity is CORRECT here, not evasion: the condition exists to rule out capture, and the
-- binder-freeness is `rfl` against the frozen bodies (`the_five_are_binder_free`), not assumed.
-- ★ AND THE CHECK DISCRIMINATES: `gidneyAddNoCarry`, `mzDescending`, `mxDescending` each bind `"k"`,
-- so `AvoidsB` is a REAL obligation for them and they are EXCLUDED — this repo has already been bitten
-- by a binder capture (`gLoop1`'s `j` moved an emitted control wire), so they wait for a proper check.
-- ⚠ AND A DRAFT DEFECT CAUGHT IN THIS MODULE: the first version carried `hd` and `hnb` as HYPOTHESES,
-- which would have made each "instance" `transport_of_no_loop_binder` renamed — five restatements
-- passing for five results.  Both are now discharged by `rfl` against `envD`; only `harr`, which is
-- about the CALLER's arguments, stays quantified.
-- ⚠ AND A SECOND AUDIT OF MY OWN OUTPUT: all five instances are CONDITIONAL on `harr`, and a
-- conditional transport never fired at an argument list the program actually writes is a mechanism
-- restated, not a result.  So §5 discharges `harr` at `gLoop2Step`'s REAL arguments, giving
-- `transport_conditionalAddPNC_at_gLoop2Step` — UNCONDITIONAL, at a frozen call site, with genuinely
-- compound arguments (`modulus * 2^(n-cl)`), so it is not the literal case `SignedCallSite` handled.
-- ★ The argument list is `#guard`-pinned against the frozen body via `callSites`, with a negative
-- control (perturb one argument ⇒ the guard fails), so it cannot be a convenient fabrication.
-- ⚠⚠ WHAT IT IS NOT: transport moves the LOWERING, not a contract's conclusion.  Using a specific
-- contract still needs its stated environment to equal `sigmaEval σ env ++ env` — an equation between
-- environments, decidable at a concrete call site, NOT a further theorem about the circuit.
-- ⚠ SCORE: FIVE conditional transports + ONE fired end-to-end.  The other four await their own call
-- sites' argument lists; that is the same per-site discharge, not a new mechanism.
-- ⚠⚠⚠ REFUTED BY A LATER AUDIT — see `SignedTransportDefect` below.  `transport_conditionalAddPNC_at_gLoop2Step`
-- and all five conditional instances are `none = none`: `toBaseCom` REFUSES `.call`, and every one of
-- these callees has a call-containing body.  The theorems are true and CONTENTLESS.  Read the erratum
-- before quoting anything from this module.
import FormalRV.Shor.ProgramAdapters.SignedTransportInstances
-- ★★★★★★ EVERY CALL SITE IN THE FROZEN PROGRAM TRANSPORTS — 93/93, audited for vacuity.
-- Rather than repeat the previous round's hand-instantiation four more times, this enumerates EVERY
-- `(caller, callee, args)` triple in `g25Reach` and evaluates both of `callsite_transport`'s side
-- conditions at each: 0 of 93 fail.  So the transport applies program-wide, not at chosen sites.
-- ★ REUSE CHECKED FIRST: `CallInv.lean` has `AvoidsB.mono`/`.filter`/`AvoidsB_of_ground`; the last is
-- closest but needs `GroundSub` — NO free variables — and the frozen arguments are all `var "n"`-style,
-- so it cannot fire.  `avoidsBCheck` + `avoidsB_of_check` fill the genuinely absent general case.
-- ⚠⚠ THE 93/93 WAS AUDITED FOR VACUITY BEFORE BEING BELIEVED — `theDef` falls back to a dummy with
-- `params = []` and `List.zip` truncates silently, either of which passes both checks on an EMPTY list:
--   (1) no callee hits the fallback, and the fallback IS detectable (negative control);
--   (2) `params.length = args.length` at every site, so `zip` truncates nothing;
--   (3) 92/93 have a non-empty zip — the exception is `gidneyFirst`, a real 0-parameter gadget;
--   (4) `AvoidsB` is NON-TRIVIAL at 60 sites (15 distinct callees actually bind a loop variable).
-- ★ And the checker discriminates: it rejects `("n", var "k")` against `["k"]` AND the compound
-- `("n", k+1)`, so an argument cannot escape by being arithmetic.
-- ★★★★★★ §4 names FIVE more unconditional transports at real frozen call sites, each argument list
-- `#guard`-pinned against the frozen body with a perturbation negative control.  The fifth is
-- `gidneyAddNoCarry` at `gLoop1`, whose callee BINDS `"k"` — the case the previous round EXCLUDED as
-- needing a real capture check.  It is discharged here, not bypassed: a `#guard` confirms the check
-- would have FAILED had the program passed `k`.
-- ⚠⚠ RESIDUE UNCHANGED: transport moves the LOWERING, not a contract's conclusion.  "93/93 transport"
-- is NOT "93 contracts hold at the program" — that still needs each contract's environment matched.
-- ⚠⚠⚠ AND THE HEADLINE ITSELF IS REFUTED — see `SignedTransportDefect` below.  BOTH "93/93" and the
-- five §4 instances fall: (a) 42 of the 93 equate `none` with `none`; (b) the denominator EXCLUDED the
-- failing sites — the top-level `gOnePrime`/`gApproxModexp`/`gShor` are plain `Circ` defs, not
-- `GadgetDef`s, and 12 of their 32 sites FAIL `arrCheck` on `.idx` arguments.  True figure: 12/125.
-- ★ What survives and was independently confirmed: `avoidsB_of_check`, `arr_of_check`,
-- `callSites_complete`, `hasCall_agrees_with_exhaustive`, and the negative controls.
import FormalRV.Shor.ProgramAdapters.SignedTransportGlobal
-- ⚠⚠★★★★★★ ERRATUM — the two defects above, recorded as THEOREMS rather than deleted.
-- DEFECT 1 (vacuity): `Circ.toBaseCom` refuses `.call`/`.inv`/`.prim` (`GateLangLower.lean:148-151`)
-- and `.seq` propagates `none`; `substE` maps a call to a call.  So a callee whose body still CONTAINS
-- a call lowers to `none` on BOTH sides of the transport equation.  All six gadgets I fired have
-- call-containing bodies (`the_six_i_fired_do_not_lower`), so all six theorems are `none = none`.
-- Measured: only 51 of 93 sites have a callee that lowers at all.
-- ⚠ `#verify_clean` DOES NOT DETECT THIS — axiom-cleanliness is not non-vacuity.
-- DEFECT 2 (denominator): counting the top level adds 32 sites of which 12 FAIL, because the program
-- passes `Pm1[i]`/`Pmod[i]` to `gLoop2`/`gLoop3`/`gUnloop2`/`gUnloop3` and `arrCheck` rejects `.idx`
-- by construction.  `the_corrected_count` pins 125 sites / 12 failures — and 125 is still a LOWER
-- bound, since `gGradientPrep` and `gQftMeasure` are `envD` gadgets outside `g25Reach`.
-- ★★★★★★ THE REPAIR: `transport_at_site_some` states the conclusion as an equation between REAL
-- lowerings (`= some c`), so a `none = none` instance CANNOT satisfy its hypothesis — the vacuity is
-- excluded by the statement rather than checked for afterwards.
-- ⚠ AND A CONSEQUENCE FOUND WHILE RECORDING IT: `loopBinders` is NOT hereditary through `.call`
-- (`loopBinders_sees_nothing_through_a_call`), which is harmless only while the call arm is `none`.
-- Making transport contentful by expanding first makes `loopBinders d.body` the WRONG, too-small
-- binder set — so repairing defect 1 changes which `AvoidsB` obligation is the correct one.
import FormalRV.Shor.ProgramAdapters.SignedTransportDefect
-- ★★★★★★ THE DEFECT REPAIRED — five transports that lower to a REAL `BaseCom`, at frozen call sites.
-- ★ REUSE, NOT RE-PROOF: the missing ingredient was TOTALITY, and it already existed —
-- `CircBaseComBridge.lean:375` `lowerReady` (a decidable guard returning `false` on exactly the
-- `.call`/`.inv`/`.prim` that `toBaseCom` refuses) and `:409` `lowerReady_sound` (it implies `isSome`
-- at EVERY environment and offset).  No induction had to be written.
-- ★★★★★★ WHY THESE CANNOT BE VACUOUS: `transport_nonvacuous` concludes `∃ c, LHS = some c ∧ RHS = some c`.
-- A `none = none` instance CANNOT satisfy an existential demanding a real `BaseCom` — the vacuity is
-- excluded BY THE STATEMENT rather than checked for afterwards.  That is the erratum's lesson applied.
-- ⚠★★★★★★ AND THE HYPOTHESIS DISCRIMINATES: `the_six_vacuous_gadgets_fail_the_hypothesis` proves all
-- six previously-vacuous gadgets have `lowerReady = false`, so they are provably OUT of reach of this
-- theorem; `the_five_used_here_pass_the_hypothesis` proves the five used DO pass.  The guard separates
-- the two classes rather than rejecting everything — so this is a repair, not a restatement.
-- ★ The five sites span the release cell (`powerProductRelease` at `lookupPP`), a PHASE source
-- (`maskedPhaseFlips` at `ventPhaseup`), the MEASURED rail (`mzDescending` at `gLoop3`), the VENT
-- (`ventCorrectAt` at `gUnloop3`), and `cxCascade` at `gLoop1` — whose argument is `expBase + j*w1`,
-- mentioning `j`, the exact variable whose capture once moved an emitted control wire.
-- ⚠⚠ AND A SECOND OVERSTATEMENT I CAUGHT AND CORRECTED IN THIS SAME MODULE: an earlier header said
-- these "CANNOT be vacuous".  The existential blocks `none`; it does NOT block `Com.cskip`.
-- `toBaseCom` seeds every `forRange` fold at `some Com.cskip`, so a LOOP body at trip count 0 lowers
-- to the EMPTY program and satisfies the existential while saying nothing.  Four of the five §2
-- callees have loop bodies.  §6 therefore PROVES my own `cxCascade` instance degenerates that way:
-- `cxCascade_degenerates_at_zero_width` + `the_transport_env_at_empty_is_the_degenerate_one` show that
-- at `env = []` the width `w1` is unbound, evaluates to 0, and the witness IS `cskip`.
-- ★★★★★★ THE ONE THAT IS CONTROLLED: `powerProductRelease`'s body ends in an UNCONDITIONAL `X`
-- (`GidneyPrograms.lean:452`), so `seq_lowers_to_useq` gives a `useq` head at EVERY environment and
-- `powerProductRelease_lowering_is_not_skip` rules out `cskip` outright — the transport at `lookupPP`
-- is fully non-degenerate (`transport_powerProductRelease_is_nondegenerate`).
-- ⚠⚠ REMAINING DISTANCE, STATED: 51 of the 93 gadget sites — but the honest denominator is AT LEAST
-- 125, not 93 (`the_coverage_is_fiftyone_of_at_least_onetwentyfive`).  An earlier draft wrote
-- `42 + 51 = 93` as a partition, which would have re-committed the very defect the imported
-- `SignedTransportDefect` records.  The other 42 need FULL expansion first — at which point
-- `loopBinders d.body` becomes the wrong (too small) binder set, so the capture obligation itself
-- changes.  And the 12 top-level `.idx` failures are a SEPARATE defect no amount of totality repairs.
import FormalRV.Shor.ProgramAdapters.SignedTransportNonvacuous
-- ⚠★★★★★★ ERRATUM ON THE ABOVE + THE STRENGTHENING — the lowering NAMES A GATE.
-- ⚠ FOUND BY READING THE REPO'S OWN RETIRED CONTROL: `GE2021/Fold/ModExp.lean:445` deleted
-- `expPrep_density_is_not_the_identity` because "every non-empty loop has a `useq` head whatever its
-- body lowers to" — the head comes from the FOLD SEED, not the body.  So `≠ cskip` is content-free,
-- and `powerProductRelease_lowering_is_not_skip` (true) was READ as more than it says.
-- ★ `an_empty_body_loop_still_has_a_useq_head` reproduces that as a THEOREM: a loop over `skip` lowers
-- to `useq (useq cskip cskip) cskip` — nested `useq`, `≠ cskip`, and ZERO gates.  The weak test fails
-- to discriminate, proved rather than described.
-- ★★★★★★ THE STRENGTHENING: `Circ.X q` lowers to `Com.embedU (BaseUCom.X (off + q.eval env aenv))`, a
-- NAMED gate (`GateLangLower.lean:67`).  `powerProductRelease`'s body ends in an unconditional `X`, so
-- `powerProductRelease_lowering_ends_in_an_X_gate` pins its lowering to a term ENDING in that gate, and
-- `transport_powerProductRelease_carries_an_X_gate` carries it through to the frozen `lookupPP` call
-- site — at the wire the program passes (`.var "ppBase"`), not one of my choosing.
-- ★★★★★★ AND THE LOOP CASE IS CLOSED TOO, via the `itersPos` idiom: `forRange_one_iteration` (reusable)
-- gives `cxCascade_carries_a_cnot_at_width_one` — a named `CNOT` from `cBase` to `tBase`.  Combined
-- with the width-0 degeneracy this is a FULL CHARACTERISATION
-- (`cxCascade_is_degenerate_exactly_at_width_zero`): `transport_cxCascade_at_gLoop1` is degenerate
-- exactly when `gLoop1` passes `w1 = 0`, and carries a real gate otherwise.
-- ⚠ LEDGER: of the five instances, TWO are now gate-witnessed (`powerProductRelease` ∀ env,
-- `cxCascade` at width ≥ 1).  `maskedPhaseFlips`, `mzDescending`, `ventCorrectAt` have loop bodies and
-- no gate witness yet — and `≠ cskip` is NOT available for them either, since §2 shows it separates
-- nothing.  `forRange_one_iteration` is the tool; they need their own concrete environments.
import FormalRV.Shor.ProgramAdapters.SignedTransportGateWitness
-- ★★★★★★ THE GATE LEDGER COMPLETED — all five instances characterised, none left on `≠ cskip`.
-- ★ REUSE: all three remaining bodies turned out to be `forRange`, so `forRange_one_iteration` from the
-- previous module covered them — no new loop machinery.  Witnesses use only `rfl` against
-- `GateLangLower`'s arms (`.measure`→`Com.meas`, `.cif`→`Com.meas`, `.X`/`.Rz`→`Com.embedU`).
--   `mzDescending`   @ `gLoop3`      — a `Com.meas` PAIR + conditional `X` at width 1; `cskip` at 0.
--   `ventCorrectAt`  @ `gUnloop3`    — a `Com.meas` GATING `Rz(-π)`: the vent's correction is shown to
--     be a CLASSICALLY CONTROLLED phase, matching the paper's `qpu.cz(Q_helper, phase_mask)`.
--   `maskedPhaseFlips` @ `ventPhaseup` — the interesting one.
-- ⚠★★★★★★ `maskedPhaseFlips` AT `aenv = []` EMITS NOTHING.  `ArrEnv` is `List (String × (Nat → Nat))`
-- and a missing array reads as constant `0`, so `bitOf 0 mH = false` and EVERY cell takes the `skip`
-- arm.  ⇒ my own `SignedTransportNonvacuous` §2.3 annotation calling it "a PHASE SOURCE" is FALSE at an
-- empty `aenv`; pinned by `maskedPhaseFlips_is_gateless_at_empty_aenv` rather than edited away.
-- ★★★★★★ With `Tbar` populated the SAME program emits the CZ decomposition, so
-- `maskedPhaseFlips_lowering_depends_on_the_table` proves THE CLASSICAL TABLE REACHES THE CIRCUIT —
-- a data-dependence fact no `≠ cskip` argument could establish.
-- ⚠ AND A THIRD HIT OF THE SAME TRAP, CAUGHT IN SELF-AUDIT: `∃ u, … Com.embedU u` does not say what
-- `u` IS — an identity `UCom` satisfies it.  So `maskedPhaseFlips_emits_the_cz_decomposition` pins the
-- five named gates via `czChain`, and `the_cz_chain_contains_cnots` exhibits its two CNOTs.
-- ⚠ LEDGER HONESTY: 5/5 characterised, but only `powerProductRelease` is UNCONDITIONAL — the other
-- four need width ≥ 1 or a set table bit (`only_one_of_the_five_is_unconditional`).  That is a
-- property of the PROGRAM (a zero-width loop really does emit nothing), not a weakness of the proofs.
import FormalRV.Shor.ProgramAdapters.SignedTransportGateLedger
-- ⚠★★★★★★ THE 12 `.idx` SITES ARE A SOUNDNESS BOUNDARY, NOT A TECHNICALITY — and the repair.
-- `SignedTransportDefect` left open whether `arrCheck` is bureaucratic.  IT IS LOAD-BEARING:
-- `transport_is_false_at_an_idx_argument` exhibits a COUNTEREXAMPLE — with an `.idx` argument the two
-- sides of the transport equation put the SAME GATE ON DIFFERENT WIRES (`X 5` vs `X 0`).  So the
-- equation is FALSE there, not merely unproved, and the 12 frozen sites are OUTSIDE `toBaseCom_substE`'s
-- truth.  A wire-index error is exactly the class that once made every window of loop1 read window 0's
-- table (`GidneyPrograms.lean:1796`), which no gate COUNT would reveal.
-- ⚠ ROOT CAUSE, one hard-coded `[]`: `sigmaEval σ env = σ.map (fun p => (p.1, p.2.eval env []))`
-- (`CallInv.lean:639`) — arguments are evaluated BLIND to the array environment.
-- ★★★★★★ THE REPAIR, DEMONSTRATED: `sigmaEvalA` threads `aenv` through, and
-- `the_repair_closes_the_counterexample` shows both sides become `X 5`.  `sigmaEvalA_at_empty` proves
-- it is CONSERVATIVE — identical to `sigmaEval` wherever `arrCheck` already holds — so no covered site
-- changes.  ⇒ the fix is a one-argument change, NOT a weaker side condition and NOT a new circuit theorem.
-- ⚠ HONEST LIMIT: that is a demonstration on ONE instance.  Generalising means re-proving
-- `toBaseCom_substE` (`CircBaseComCongr.lean:377-497`) with `sigmaEvalA` — its loop cases carry
-- `AvoidsB.filter`/`stable_of_avoids`/`envEq_bind` arguments that all need `aenv` threaded.
-- ⚠★★★★★★ AND THE OTHER OPEN CLASS NEEDS A DIFFERENT TOOL: the 42 sites need full expansion, and
-- `Circ.expand` is the WRONG function — the repo already proves it is not capture-safe
-- (`GE2021/IdealQFT/CertInstances.lean:3039`); `instantiate` is the capture-safe one
-- (`GateLang.lean:1161`).  Pinned so the next round does not spend itself on `expand`.
-- ★ `the_three_classes_are_distinct`: the shortfall is THREE different problems (a soundness repair, an
-- expansion+rebinding problem, and the contract gap) — not one uniform backlog.
import FormalRV.Shor.ProgramAdapters.SignedTransportArrDefect
-- ⚠★★★★★★ THE REPAIR IS SMALLER THAN I SAID — the GExpr layer is ALREADY aenv-general.
-- ⚠ TWO CORRECTIONS TO MY OWN PREVIOUS MODULE, both found by searching before building:
--   (1) `sigmaEvalA` DUPLICATED EXISTING INFRASTRUCTURE.  `σ.map (fun p => (p.1, p.2.eval env aenv))`
--       is already the RHS of `Contract/Instances/CircSyntax.lean:609`'s `CircIR.eval_subst`, and
--       `CircSubst.lean:149`'s `sigmaEval_eq_of_arrFree` IS the bridge lemma I was about to prove.
--   (2) I called threading `aenv` an open repair "not yet proved".  The GExpr layer is DONE:
--       `eval_subst` carries NO `arrSyms` hypothesis and already covers `.idx`
--       (`the_gexpr_layer_covers_idx`) — exactly the case `arrCheck` excludes.
-- ★★★★★★ `toBaseCom_substE_A` / `transport_at_site_A`: the REPAIRED statement (transport phrased with
-- the aenv-aware map) is ALREADY A THEOREM wherever `arrCheck` holds — proved by reusing the existing
-- lemma plus the bridge, with NO induction re-run.  So adopting it costs nothing on the 51 covered
-- sites: it is a strict EXTENSION, not a fork.
-- ★ `the_two_phrasings_agree_where_arrcheck_holds` (conservative) + `the_extension_is_proper` (they
-- DO differ at `.idx`, so the extension can actually close something) — both directions pinned.
-- ⚠⚠ AND WHAT REMAINS, NAMED EXACTLY: not "re-prove the substitution theory" (my previous
-- description, which was wrong) but only the CIRC-level LOOP cases, whose `AvoidsB.filter` /
-- `stable_of_avoids` / `envEq_bind` bookkeeping is phrased over `sigmaEval`.  Each needs an aenv-aware
-- analogue, then ONE re-run of the induction with `harr` deleted.
-- ⚠ THE 12 SITES ARE STILL OPEN — `toBaseCom_substE_A` still takes `harr`
-- (`the_twelve_sites_are_still_open`).
import FormalRV.Shor.ProgramAdapters.SignedTransportArrRepair
-- ★★★★★★ THE 12 `.idx` SITES CLOSE — via `instantiate`, with NO SIDE CONDITIONS AT ALL.
-- ★ THE FIND, again by reading the repo rather than proving: `Circ.instantiate` (`GateLang.lean:1171`)
-- takes an `ArrEnv` and substitutes `args.map (fun e => GExpr.lit (e.eval env aenv))` — it evaluates
-- arguments against the REAL array environment, then substitutes LITERALS.  That one line settles both
-- obstacles: a `.lit` has no array symbol (so `arrCheck` holds for ANY argument, `.idx` included) and
-- no free variables (so `AvoidsB_of_ground` discharges capture-freedom against ANY binder set).
-- ★★★★★★ `instantiate_transport`: a call site transports with NO hypotheses, for ANY arguments.
-- `sigmaEval_litArgs` is the step that makes it a REPAIR rather than a change of subject — `sigmaEval`
-- of the literalised arguments IS the aenv-aware map of the originals, i.e. exactly the value the
-- aenv-blind `sigmaEval` could not compute.  `the_literalised_route_is_correct` lands on wire 5, where
-- the aenv-blind route gave wire 0.
-- ⚠ NO CONTRADICTION with `transport_is_false_at_an_idx_argument`: that is about `expand1`, which
-- substitutes the argument EXPRESSION; this is about `instantiate`, which substitutes its VALUE.
-- `the_two_substitutions_differ` pins that they are different objects and both statements are true.
-- ⚠⚠ SELF-AUDIT CAUGHT THE SAME TRAP A FOURTH TIME: `instantiate_transport` quantifies over `body`, so
-- it is `none = none` whenever the body still calls.  `instantiate_transport_some` excludes that by
-- construction (existential over a real `BaseCom`, totality from the reused `lowerReady_sound`).
-- ⚠ WHAT REMAINS: this removes the ARGUMENT-EVALUATION obstacle — and with `AvoidsB` now free, the 42
-- sites' capture worry is answered by the same tool.  Still open: the enclosing top-level programs
-- contain calls and lower to `none` until fully instantiated at a concrete fuel, and transport still
-- moves the LOWERING rather than a gadget contract's conclusion.
import FormalRV.Shor.ProgramAdapters.SignedInstantiateTransport
-- ★★★★★★ THE FROZEN TOP-LEVEL PROGRAM STAYS LOWERABLE UNDER INSTANTIATION — residual is FUEL ONLY.
-- ⚠ FIRST, A CORRECTION: `instantiate_transport` (previous module) DUPLICATES
-- `CircBaseComCongr.lean:633`'s `beta_call_instantiate_toBaseCom`, whose docstring ALREADY said "No
-- side conditions.  `Circ.instantiate` evaluates the arguments to LITERALS before substituting, which
-- is exactly what makes it capture-safe."  Same insight, same conclusion, proved before I got there.
-- `beta_call_transport` re-exports it.  ⚠ FOURTH round running where the decisive object already
-- existed — the lesson is now "assume the piece exists and go find it", not merely "search first".
-- ★★★★★★ WHAT IS NEW: the CHAIN existed (`lowerReadyUC` → `lowerReadyUC_instantiate` →
-- `lowerReady_of_lowerReadyUC` → `lowerReady_sound`) but its LIBRARY HYPOTHESIS was never measured.
-- Measured here: `envD` has 139 gadgets and exactly TWO fail `lowerReadyUC` — `cosetPrep` and
-- `perPrimeBody`.  So the hypothesis is FALSE for `envD` as a whole.
-- ★★★★★ BUT NEITHER IS REACHABLE from the frozen program: the top level reaches 46 gadgets and ALL 46
-- pass, as do `gOnePrime`/`gApproxModexp`/`gShor` themselves.  `envReady` (the filtered environment)
-- discharges the hypothesis BY CONSTRUCTION, and `envReady_retains_the_reached_gadgets` checks the
-- restriction loses nothing the program uses — without which it would silently change the subject.
-- ⇒ `gShor_stays_lowerReadyUC` / `gOnePrime_stays_lowerReadyUC`: the frozen top-level program is
-- lowerable AT EVERY FUEL, and `gShor_lowers_when_fuel_suffices` composes the whole chain.
-- ⚠ THE ONLY RESIDUAL is `hasCall = false` — that the fuel sufficed.  That is a DECIDABLE property of a
-- concrete instantiation, not another theory gap; materially different from where this thread began
-- (`toBaseCom` refuses `.call`, full stop).  ⚠ NOT discharged at `gShor`: instantiating it unrolls
-- every loop and I have not evaluated it.
-- ★★★★★★ IT IS SATISFIABLE THOUGH, and shown so on a frozen gadget: `cxCascade_call_lowers` runs the
-- entire chain end to end at fuel 2, with `at_zero_fuel_the_call_remains` confirming the fuel is what
-- discharges it.  ⚠ A DRAFT OF THAT SECTION STATED `hasCall = false ∨ hasCall = true` — EXCLUDED
-- MIDDLE, written while documenting a thread about vacuity; replaced by the witness.
import FormalRV.Shor.ProgramAdapters.SignedTopLevelLowering
-- ★★★★★★ THE TOP-LEVEL LOWERING CLOSES — and a FUEL TRAP found by measuring rather than assuming.
-- ⚠⚠ THE TRAP: the previous round's residual was `hasCall = false`, and the obvious move is the repo's
-- recorded heuristic "fuel = `g25Rank` + 1" (max rank 6 ⇒ 7).  APPLIED TO `Circ.instantiate` THAT IS
-- WRONG, AND WRONG SILENTLY.  Measured on the frozen `gOnePrime`: `instantiate` still has calls at fuel
-- 8, 12, 16, 20 AND 24; `expand` is call-free at 7 and not at 6.
-- ★ THE REASON, from the two definitions: `expand (fuel+1) c = expand fuel (c.expand1 genv)` and
-- `expand1` inlines EVERY call in one pass, so its fuel counts ROUNDS = CALL DEPTH ⇒ `maxRank + 1` is
-- exactly right.  `instantiate` decrements at EVERY CONSTRUCTOR (`.seq` recurses at `fuel`), so its
-- fuel is a STRUCTURAL DEPTH budget, unrelated and far larger.
-- ⇒ the recorded heuristic is about `expand` and DOES NOT TRANSFER.  Using it with `instantiate` leaves
-- calls ⇒ `toBaseCom = none` ⇒ vacuous — the failure mode of the last five rounds, reachable by an
-- off-by-a-lot fuel choice.  `the_fuel_heuristic_does_not_transfer` pins the discriminating pair.
-- ★★★★★★ AND THE LOWERING ACTUALLY CLOSES: `expanded_gOnePrime_lowers` — the frozen per-prime program,
-- fully expanded at fuel 7, lowers to a real `BaseCom` UNCONDITIONALLY (no fuel or `hasCall`
-- hypothesis, ∀ aenv/env/off/dim).  `at_six_the_expansion_is_not_lowerReady` shows the fuel is
-- load-bearing rather than the guard being weak.
-- ⚠ THE CAPTURE CAVEAT, DISCHARGED BY MEASUREMENT: `expand` is capture-unsafe in general, which is why
-- `instantiate` exists.  But capture needs `¬ AvoidsB`, and `no_frozen_call_site_captures` measures ZERO
-- violations across ALL 125 frozen call sites.  So the cheap route is sound HERE — a checked property
-- of this program, NOT a general licence to use `expand`.
-- ⚠ STILL A LOWERING, NOT A CONTRACT: it does not say the `BaseCom` computes modular exponentiation.
import FormalRV.Shor.ProgramAdapters.SignedFuelDiscipline
-- ★★★★★★ THE FIRST RESOURCE COUNT DERIVED FROM THE FROZEN PROGRAM ITSELF — and it CROSS-CHECKS.
-- Every resource number in this repo so far came from a COST LEDGER or a paper transcription.  Now
-- that the frozen program expands to a call-free circuit, it has a cost in its own right:
--   `(gOnePrime 0).cost? tinyEnv tinyA`                     = NONE
--   `(expand envReady 7 (gOnePrime 0)).cost? tinyEnv tinyA`  = some {t:=35, toff:=5, cliff:=120,
--                                                                    rot:=0, meas:=19}
-- ⇒ the UN-expanded program has NO cost at all — `costN?` refuses a `.call` exactly as `toBaseCom`
-- does, so expansion is what makes the resource system apply, not a convenience.
-- ★★★★★★ THE CROSS-CHECK: `meas := 19` comes from `Circ.costN?`'s algebra; an INDEPENDENT rail —
-- fully instantiate the call-free expansion so every loop unrolls, then count `.measure` constructors
-- syntactically — also gives 19.  Different definitions, different recursion, different loop handling,
-- agreeing on the frozen object (`the_two_measurement_rails_agree`), with the counter shown to
-- discriminate so it is a real agreement rather than two constants.
-- ⚠ A TRAP I HIT: `Circ.costN? n` — the `n` is CONTROL DEPTH, not fuel.  `.H` under any control is
-- uncostable, so `costN? 7` returns `none` for a reason unrelated to the program.  I read that briefly
-- as the ledger disagreeing with the expansion; it was my own misuse.  `cost?` is `costN? 0`.
-- ⇒ THREE different numbers now all look like a bound: `expand`'s fuel (call depth), `instantiate`'s
-- fuel (structural depth), `costN?`'s argument (control depth).  `costN_argument_is_control_depth` pins it.
-- ⚠ SCOPE: counts at `tinyEnv`/`i = 0`, NOT the paper's parameters, and nothing here says the counted
-- circuit computes modular exponentiation — that is still the open contract gap.
import FormalRV.Shor.ProgramAdapters.SignedLoweredResource
-- ⚠★★★★★★ THE FEED-FORWARD CAVEAT, CHECKED ON THE FROZEN PROGRAM — both triggers ABSENT.
-- The lowering result inherits a recorded caveat: `toBaseCom` is FEED-FORWARD UNFAITHFUL — it indexes
-- the classical layer by WIRE, dropping a measurement's RECORD SLOT (`toBaseCom_drops_the_record_slot`,
-- and `two_different_slots_lower_the_same` shows it is genuinely blind).  `lowerReady_sound` is
-- TOTALITY, not faithfulness, so "it lowers" does NOT mean "the lowering behaves like the program".
-- ★ There are exactly TWO decidable divergence triggers, and BOTH are measured absent on the frozen
-- program: (1) 0 of 19 measurements record to a slot other than their own wire; (2) 0 of 24 `cif`
-- conditions read a wire that is never measured.  10 distinct wires carry the 19 measurements, i.e. the
-- recycling the paper describes.  `the_checks_catch_a_separated_slot` shows the checks discriminate.
-- ★★★★★ A THIRD RAIL: `measPairs` also gives 19, joining `costN?`'s cost algebra and `measSyn` —
-- three traversals written for different purposes agreeing on the frozen object.
-- ⚠⚠ WHAT THIS IS NOT: these are NECESSARY conditions, not faithfulness.  ORDER is unchecked — a `cif`
-- occurring BEFORE the measurement of its wire passes both checks and still diverges, and
-- `order_is_not_checked` exhibits exactly that program.  "0 and 0" invites the stronger reading and
-- this thread's whole history is that shape, so the weaker claim is the one recorded.
import FormalRV.Shor.ProgramAdapters.SignedFeedForwardCheck
-- ⚠★★★★★★ THE ORDER CAVEAT CLOSED — and TWO DEFECTS IN MY OWN PREVIOUS CHECK, found by closing it.
-- ⚠ DEFECT 1 — THE PREVIOUS CHECK WAS OFFSET-BLIND.  `Circ.embed o b` shifts every wire in `b`, and
-- `instantiate` PRESERVES `.embed` rather than flattening it.  The unrolled frozen program has FOUR
-- non-zero embeds (offsets 3 and 18), so `SignedFeedForwardCheck`'s raw-index comparison was between
-- numbers in DIFFERENT FRAMES.  Its "0 of 24" was computed the wrong way; offset-aware it is 1.
-- ⚠ DEFECT 2 — AND THAT 1 WAS AN ARTIFACT OF MY OWN DEGENERATE PARAMETERS.  The violation (wire 8) is
-- invariant under dlogBase/helpBase/ell/W1/addrBase/ppBase/resBase/accBase, which LOOKED structural.
-- It is not: at `bits = 3, n = 3, D = 2` the violation set is EMPTY.  `tinyEnv` used `bits = n = D = 1`,
-- at which a loop does not run — the measurement writing that wire never happens while the `cif`
-- reading it still does.  THE EMPTY-LOOP DEGENERACY AGAIN, this time in my diagnostic parameters.
-- ★★★★★★ AT NON-DEGENERATE PARAMETERS ALL THREE CHECKS ARE CLEAN
-- (`all_three_feedforward_checks_are_clean`): 0 measurements record to a foreign slot, 0 `cif`s read a
-- never-measured wire, and 0 `cif`s precede their own measurement — the last being exactly the caveat
-- `SignedFeedForwardCheck` declared unchecked.  The scan is shown to fire on a condition-before-measure
-- program, so the zeros are a property of the program and not of the checker.
-- ⚠ CONSEQUENCE FOR THE RESOURCE MODULE: `SignedLoweredResource`'s counts (t=35, toff=5, cliff=120,
-- meas=19) are at the DEGENERATE point.  Corrected at `goodEnv`: t=70, toff=10, cliff=161, rot=0,
-- meas=26 (`the_corrected_cost`).  ★ What SURVIVES is the CROSS-CHECK — the cost algebra and the
-- independent syntactic counter still agree (26 = 26).  The agreement was the claim; the numbers were
-- always parameter-relative and one parameter point was badly chosen.
import FormalRV.Shor.ProgramAdapters.SignedFeedForwardOrder
-- ★★★★★★ `LoweringCert` — THE SIX VACUITY DEFECTS BLOCKED BY DESIGN, ONE FIELD EACH.
-- This thread produced six ways to state a true-but-empty theorem, each caught by AUDIT after the fact.
-- Documentation does not stop that; a structure whose fields cannot be supplied vacuously does.
--   D1 `none = none`                → `com` is a FIELD + `hLowers : … = some com`
--   D2 `some Com.cskip`             → `hOps : 0 < comOps com`
--   D3 `useq` head / `≠ cskip`      → `hOps` (a `useq` of `cskip`s has ZERO ops)
--   D4 `∃ u, … Com.embedU u`        → `com` is a FIELD, not an existential
--   D5 degenerate parameters        → `hLoops : loopsRun … = true`
--   D6 under-fuelled expansion      → `hCallFree : … .hasCall = false`
-- ★ TWO DESIGN MOVES DO THE WORK: (a) the witness is a FIELD, so the whole `∃`-hiding class disappears
-- — you cannot write the certificate without producing the actual `BaseCom`; (b) non-triviality is a
-- COUNT, not a SHAPE — `comOps` counts `embedU`/`meas` leaves, so it retires both `≠ cskip` and the
-- `useq`-head test at once (the repo had already retired one of those for being satisfied by a
-- gateless loop).
-- ★ D7 (offset-blind wire comparison) is not a property of the lowering, so it cannot be a field; it is
-- blocked instead by exposing ONLY `wiresOf`, which threads `.embed` offsets — reuse is automatically
-- correct and an offset-blind traversal must be written deliberately.
-- ★★★★★★ INHABITED: `cxCert` discharges all six fields by `rfl` on a REAL frozen gadget
-- (`cxCascade` at width 1, lowering to a named `CNOT`).  A structure nothing satisfies blocks defects
-- by blocking everything; this one is cleared by actual work.
-- ★ §6 proves each historic defect CANNOT inhabit it: the degenerate witnesses have `comOps = 0`, a
-- zero-width loop fails `loopsRun`, and `gOnePrime` at fuel 6 fails `hCallFree`.
-- ⚠⚠ AND THE CERTIFICATE IMMEDIATELY CAUGHT SOMETHING: the whole `gOnePrime` FAILS `hLoops` at BOTH
-- parameter sets tried, so no `LoweringCert` for it can currently be written.  THAT IS THE DESIGN
-- WORKING.  Two readings remain undistinguished — a structurally-empty loop (⇒ `hLoops` is too blunt
-- and should be scoped) or a loop meant to run that does not (⇒ a real program defect).  Recorded as an
-- open question rather than resolved by weakening the field, which is the move this thread exists to
-- prevent.
import FormalRV.Shor.ProgramAdapters.SignedLoweringCert
-- ⚠⚠★★★★★★ VERIFIED DEFECT IN EXISTING WORK — the frozen phase census sees ZERO of 25 `Rz` gates.
-- A repo-wide sweep for the seven shapes returned hits outside my modules; this is the one I verified
-- MYSELF, with the number measured.
-- `Gidney2025Direct.lean:2818/:2828/:2844` define `rzCount` / `rzAngles` / `rzSites`.  NONE has an
-- `.embed` arm and NONE has a `forRange`/`forRangeH`/`forRangeDown` arm — all three fall through to
-- `| _ => 0`, so an `Rz` inside a loop or an embedded frame has its ENTIRE SUBTREE DROPPED.
-- ⚠ NOT a convention: `measSlots` at `:2836`, between two of them, DOES carry an `.embed` arm with a
-- comment explaining the `runAt` slot convention.  The `Rz` traversals simply omit it.
-- ★ MEASURED on the frozen per-prime program expanded at fuel 7: shipped count 0, complete count 25.
-- ZERO OF TWENTY-FIVE.  On the fully-unrolled program (loops gone, embeds remaining) it is 7 of 8, so
-- both omissions are load-bearing separately (`unrolling_isolates_the_embed_omission`).
-- ⚠ SCOPE — VERIFIED: the arms are missing and the count is 0 where it should be 25.  NOT VERIFIED:
-- whether each of the ~10 downstream guards is thereby FALSE.  A guard asserting an ABSENCE passes for
-- the wrong reason when the census is blind — a defect in the evidence, not automatically in the
-- conclusion.  Each consumer needs its own audit.
-- ★★★★★★ THE STRUCTURAL FIX: `hasRzExh` is written with one arm per constructor and NO catch-all, so
-- Lean's exhaustiveness check refuses a version that forgets one, and `rzCountComplete_is_complete`
-- proves a traversal finds an `Rz` wherever the predicate says one exists.
-- ⚠⚠ `the_shipped_traversal_fails_completeness` proves the shipped version does NOT satisfy that
-- obligation — false for it, not merely unproved — which is what makes the gate real rather than a
-- style preference.  Had this obligation existed, the missing arms would have been a proof failure
-- instead of a silent zero.
import FormalRV.Shor.ProgramAdapters.SignedTraversalCompleteness
-- ★★★★★★ `foldAll` — TOTAL TRAVERSAL BY CONSTRUCTION: the recursion is not the caller's to write.
-- ⚠ FIRST, A CORRECTION TO MY OWN HEADLINE.  The 0-of-25 above is on `Circ.expand` output, where loops
-- are intact.  The GUARDS instantiate first (`Gidney2025Direct.lean:2903` uses fuel 200000), which
-- unrolls every loop — and measured on that actual input, shipped and complete BOTH give 24 with ZERO
-- embeds surviving.  So the defect is REAL and LATENT, and the guard I checked is NOT wrong.
-- "Incomplete traversal" and "wrong guard" are different claims; only the first is established.
-- ★★★★★★ THE FORCING DESIGN: a traversal drops a subtree because its author writes the recursion and
-- forgets an arm.  So `foldAll` takes the recursion away — it is THE recursion over `Circ`, written
-- once with one arm per constructor and NO catch-all.  A caller supplies only LEAF handlers
-- (`LeafOps`), and there is no way to express "skip this subtree" because the caller never sees a
-- recursive position.  `.embed` offsets are threaded BY the recursion, so no caller can be
-- offset-blind either.
-- ★ Three consequences: a forgotten constructor is a COMPILE ERROR in one place, not a silent zero at
-- a call site; adding a constructor to `Circ` breaks exactly this definition; and every traversal
-- inherits both completeness and offset threading rather than re-implementing them.
-- ★★★★★★ `foldAll_is_total` PROVES it: folding with the constant-1 handler reproduces an INDEPENDENT
-- no-catch-all `leafCount` at every offset, so no subtree is skipped.  That is the property the shipped
-- `rzCount` lacks and cannot even state (`the_shipped_recursion_is_not_total`).
-- ★ §4 rebuilds the `Rz` census on the fold: `rzSitesVia` sees the gates under an embed and under a
-- loop that the shipped version reports as 0, and gives 25 on the frozen expanded program.
import FormalRV.Shor.ProgramAdapters.SignedCircFold
-- ⚠⚠★★★★★★ THREE RAILS DISAGREE ABOUT WHETHER `.embed` SHIFTS A CLASSICAL SLOT.
--   `Circ.runAt`   (`GateLang.lean:885`)      — `.cif c` reads slot `c`      — NOT shifted
--   `Circ.toBaseCom` (`GateLangLower.lean:82`) — emits `Com.meas (off + c)`   — SHIFTED
--   `GidneyWeld.flatC` (`GidneyWeld.lean:167`) — emits `cifOn (d + c)`        — SHIFTED
-- `runAt`'s `.embed` arm changes only `off`, and `off` never reaches the classical index: `measure`
-- writes `wr s.c (c.eval env aenv)` and `cif` reads `rd s.c (c.eval env aenv)`, both offset-free,
-- while the QUBIT side uses `off + q.eval env aenv`.  The other two shift both.
-- ⚠ NOT AUTOMATICALLY A BUG — each rail is INTERNALLY CONSISTENT.  `Circ.mz q = measure q q ⨾ cif q …`
-- uses the same expression for wire and slot, so `runAt` uses unshifted `q` on both halves and
-- `toBaseCom` uses `off + q` on both.  They agree on WHICH measurement feeds WHICH conditional and
-- differ only on the NUMBER naming it; the frozen program never separates slot from wire (0 of 19).
-- ⚠⚠ THE HAZARD IS CROSS-RAIL.  `the_two_rails_name_the_same_conditional_differently`: ONE program,
-- `runAt` conditions on slot 2 while `toBaseCom` emits `Com.meas 7`.  ⇒ a numeric classical address
-- proved on one rail CANNOT be carried to the other, and neither can a disjointness argument.
-- ★ `the_rails_agree_without_an_embed` confines the disagreement to classical ops under a NON-ZERO
-- embed — and `the_frozen_program_is_in_the_hazard_zone` shows the frozen program has four of them,
-- so the confinement condition is NOT satisfied there.
-- ⚠ RECORDED AS A TRANSFER BARRIER, NOT A REFUTATION: I have not audited which existing theorems
-- actually cross the rails.  Nothing here says any of them is wrong.
import FormalRV.Shor.ProgramAdapters.SignedSlotConvention
-- The MATHEMATICS the circuit is supposed to implement, which nothing else in this layer checks.
-- `Residue` transcribes the paper's own reference implementation of approximate residue arithmetic
-- and validates it on an instance where the deviation bound is non-vacuous — with a negative
-- control showing that Assumption 1's prime search is load-bearing (swap one prime out of six and
-- the deviation degrades by 10^5).  `Phaseup` defines the EXOR-polynomial table that drives the
-- paper's phaseup and checks that the transform inverts at every address.
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Shor.Program.Gidney2025Phaseup
import FormalRV.Shor.Program.GE2021Paper
-- ★ The IDEAL-QFT sibling of the frozen GE2021 program.  GE2021 costs a control-RECYCLED,
-- semi-classical-QFT circuit (main.tex:530) but analyses success on an IDEAL QFT (main.tex:533);
-- those are different objects, because a coherent QFT cannot act on measured-and-reused qubits.
-- `GE2021IdealQFT` is the analysed one, differing from `GE2021Paper.ge2021FullShor` by one gate
-- constructor (`cif` → `ctrl`) plus the un-pinning of the exponent-window index.  PROGRAM ONLY;
-- its correctness lives in `ProgramAdapters/GE2021/IdealQFT/`.
import FormalRV.Shor.Program.GE2021IdealQFT
-- ★ THE CARRY-LOOKAHEAD ADDER (Draper–Kutin–Rains–Svore, quant-ph/0406142), parametric, and the
-- QCLA-substituted sibling of the frozen GE2021 program.  Cain–Xu 2026 App. F costs their
-- time-efficient RSA architecture by replacing GE2021's ripple-carry adder with this one and
-- treating the adder-level speedup as a proxy for the whole circuit, without performing the
-- substitution on a circuit (main.tex:751, 755).  `QCLA` builds the adder — both placements, both
-- operand strides, `#guard`-validated exhaustively including ancilla cleanliness.  `GE2021QCLA`
-- performs the substitution: the SAME `Circ` term against an environment in which one `GadgetDef`
-- is shadowed, differentially tested against the ripple adder it replaces.  PROGRAM ONLY — the
-- semantic proofs and the layer-width analysis are separate.
import FormalRV.Shor.Program.QCLA
import FormalRV.Shor.Program.GE2021QCLA
-- ★ TOFFOLI LAYERS, WIDTHS, DEPTH AND BATCH COUNT for `Circ` — the repository had no circuit-depth
-- notion on the program language at all, and every parallelism claim is a claim about layer
-- widths.  Cliffords are extracted alongside Toffolis because they carry data dependencies
-- (GE2021's lookup writes its rows through CNOTs); they occupy no layer but propagate ready-times.
import FormalRV.Shor.Program.Layering
import FormalRV.Shor.Program.CostSymTests
import FormalRV.Shor.Program.ProgramFuzz
-- Qualtran physical-parameter bridge.
import FormalRV.Qualtran
-- The verifier: airtight Shor-on-LP-code obligation + the #verify_clean enforcement gate.
import FormalRV.Verifier
-- Code emission: device-program / QASM serializers (library modules; demos are standalone).
import FormalRV.Codegen
-- ★ The DESCENT layer: the program AST compiled DOWN, with the semantics inherited.
--   `Descent/PPMCompile.lean` walks the `Circ` AST to a PPM program by inductive rules
--   (non-Clifford leaves reduced to Clifford+T by the existing `gateRots` dictionary), proves
--   that compilation IS the already-verified `Gate` route (`rots?_eq_toGate?`), and transports
--   `lowerGate_denote` along it to get compilation correctness on every measurement branch —
--   plus the SOURCE ANCHOR `toPPM?_magicT`, which an erasing compiler cannot satisfy.
--   Carries the first `#verify_clean` gates below the logic level (`PauliRotation/` and `PPM/`
--   have zero between them).
import FormalRV.Descent.PPMCompile
-- ★ The PARAMETRIC compiler.  `PPMCompile`'s `rots?` evaluates every `GExpr` to a `Nat`, so its
--   output is GROUND — one artifact per parameter tuple, which is backwards: `m` is a parameter,
--   not a constant.  `Parametric.lean` maps the parametric AST to a PARAMETRIC PPM program
--   (`PPMSym`: the `Circ` skeleton with symbolic gate leaves — loops stay loops, `m` stays `m`),
--   and `toPPMSym_elab` proves the square commutes: instantiating the parametric compilation
--   gives exactly the ground one, so every semantic theorem transfers with no new semantics.
import FormalRV.Descent.Parametric
-- ★★★★★ THE SAME COMPILER FOR THE **COHERENT** FRAGMENT.  `toPPMSym` refuses `H`, `Rz`,
--   `ctrl`, `measure` and `cif` — which is every constructor a QFT is made of, and the reason
--   every shipped PPM listing is of the modular multiplier with the QPE wrapper removed.
--   `toPPMSymN` compiles all of them, delegating each leaf to an object that was already
--   validated (`gateRots`, `hRots`, `cpRungRots`, `lowerRotN`'s depth-parametric cascade).
--   It is what puts GE2021's ideal-QFT program on the surgery-schedule path.
import FormalRV.Descent.CoherentPPM
-- ★ CLAIM C: the CIRCUIT-LEVEL approximate-QFT error bound.  `Core/ApproxQFT` proved the
--   per-rotation drop error and the arithmetic of the dropped tail — both about SCALARS.  The
--   lift to a bound on the whole compiled circuit did not exist.  `prod_dist_le` is that step
--   (telescoping over a product of norm-≤1 gates), `rotationMat_sub_one_norm_le` supplies the
--   per-gate matrix bound it consumes, and `aqft_circuit_error_le` assembles them into
--   ‖compiled − exact‖ ≤ 2π/2^c.
import FormalRV.Descent.ApproxError
-- The four normalisation/expansion passes that shrink the frozen program to the compilable
-- fragment.  Each carries per-rule lemmas with LOCAL obligations and is fully #verify_clean-gated.
-- Each header states its own honest scope after an adversarial audit (2026-07-28) found four
-- docstring overclaims; those are corrected in-file rather than removed from the tree.
import FormalRV.Descent.PushEmbed
import FormalRV.Descent.CtrlElim
import FormalRV.Descent.CtrlGadget
import FormalRV.Descent.Prims
import FormalRV.Descent.CallInv
-- Claim C, with every hypothesis discharged: unitary => contraction (C1), the ladder as a
-- List.prod (C2), and the per-gate drop bound at full dimension via the diagonal form (C3).
import FormalRV.Descent.UnitaryNorm
import FormalRV.Descent.LadderProd
-- Claim D: the measured + proved bit-reversal conjugation between the MSB-first uc_eval world and
-- the LSB-first rotation IR.  `dictionary_needs_conjugation` proves plain equality is FALSE.
import FormalRV.Descent.DictionaryLeg
-- The JOIN.  `LadderIdentify` exhibits the concrete `rs : List PhaseRot` (`ladderRots n t`) that
-- makes `AQFTCompile.compileRot` DEFINITIONALLY the gate the repo's real
-- `SQIRPort.inverse_qft_phase_ladder` emits, so the claim-C error bound becomes a statement about
-- the real object.  `RealDictionary` proves `uc_eval (bit_reversal_swaps n) = revPerm n` on the
-- nose -- the MSB/LSB dictionary at the repo's real cascade.
-- PER-TARGET both are about repo objects; the FULL-LAYER statements still carry a file-local
-- matrix approximant (`approxCountdownMat`, `countdownLSB`) on one side -- see those headers.
import FormalRV.Descent.LadderIdentify
import FormalRV.Descent.RealDictionary
-- THE WELD: closes the last file-local stand-in in the C/D chain.  `bandedQFTinvLayer n c` is a
-- real `BaseUCom n` circuit (the compiler OUTPUT, which had no name before), and
-- `real_QFTinv_layer_banded_error_circuit` bounds it against the repo's real
-- `SQIRPort.real_QFTinv_layer` -- both sides `uc_eval` of real circuits, no matrix approximant.
import FormalRV.Descent.LayerWeld
-- ★★★ THE WHOLE-PROGRAM CAPSTONE.  `QPEBounds` proves the axis side condition of
-- `lowerShorQPE_denote` PARAMETRICALLY (the repo's only prior instance discharged it `by decide`
-- at n=7, which does not scale).  `MeasureStage` is the measurement sweep.  `ShorCapstone` runs
-- shorProgram's OWN QPE loop body through expand -> pushEmbed -> ctrlOne -> toGate?, obtaining a
-- width-21 T-count-693 `Gate`, and instantiates `lowerShorQPE_denote` at it: H-layer + CONTROLLED
-- modular multiplier + banded inverse QFT, matrix-exact on every measurement branch.
-- Honest scope is in that module's header (banded IQFT; concrete parameters; applyMat not uc_eval).
import FormalRV.Descent.QPEBounds
import FormalRV.Descent.MeasureStage
import FormalRV.Descent.ShorCapstone
import FormalRV.Descent.ShorCapstoneWF
-- ★★★ FAITHFULNESS: closes `ShorCapstone` §D.6.  `elimCtrl_applyNat` was proved but gated on
-- `ElimOK`, which nobody had discharged for the frozen program.  At the frozen parameters the
-- loop range is k in {0,1}, so nine of the ten conjuncts are closed computations; the tenth
-- (`GIndep`) needed a "not captured" constructor `CtrlElim` lacked (it ships only weakenings).
-- Result: the control-eliminated circuit ACTS as the frozen program's own stage-2 loop.
import FormalRV.Descent.OracleFaithful
-- ★★★ THE CHOKE POINT, CLOSED.  The first audit of this effort found that NO theorem in the lower
-- stack could compose with ANY theorem in the upper stack, because `uc_eval` encodes basis states
-- MSB-first (`funbool_to_nat`) while `applyMat` indexes LSB-first (`Nat.testBit`) -- and that
-- `uc_eval (Gate.toUCom n g) = applyMat n g` is FALSE.  `uc_eval_toUCom_eq_revPerm_conj` supplies
-- the true equation: conjugation by bit reversal.  Every ingredient existed and had never been put
-- together (`uc_eval_toUCom_acts_on_basis`, `BitReverseVal`, `revPerm_mul_basis`).
import FormalRV.Descent.GateDictionary
-- ...and the capstone carried ACROSS that boundary: conjugating the rotation-IR closed form by
-- bit reversal turns the ORACLE factor into a genuine `uc_eval`, the semantics the
-- success-probability chain is stated over.  The H-layer and banded-IQFT factors survive as
-- `revPerm`-conjugates; their dictionary entries are the named remaining work.
import FormalRV.Descent.HLayerDict
import FormalRV.Descent.CapstoneMSB
-- The bit-reversal factor of `iqftMat`, as a `uc_eval`: `bitRevMat` is built entirely from
-- `applyMat n (.CX ..)`, so it is `applyMat` of ONE composite `Gate` and the dictionary applies
-- once.  Two of `iqftMat`'s three factors are now discharged; `ladderMat` is the last.
import FormalRV.Descent.BitRevDict
-- ...and the LAST dictionary entry: the banded CS-dagger ladder.  With it, EVERY matrix factor in
-- the capstone's closed form (oracle, H-layer, ladderMat, hadSum, bitRevMat) has a `uc_eval` entry.
import FormalRV.Descent.LadderDict
-- ★★★ THE ARC CLOSES AT THE ORACLE.  The Born layer was never the obstacle: it EXISTS
-- (`prob_partial_meas`, `probability_of_success`) and `prob_of_success_congr_via_uc_eval` is the
-- seam.  What was needed was an ORACLE-LEVEL identity, and it is `rfl`: the gadget-library
-- expansion the Descent compiler consumes IS `Equiv.cModMulMCP`, hence `modmult_MCP_gate`, hence
-- `astModMulFamily`.  So `probability_of_success` at the COMPILER's family is bounded below by
-- κ/(log₂N)⁴.  ⚠ under `astShorProgram_correct`'s hypotheses, which are the DEGENERATE pair --
-- see the module's §4 scope note.
import FormalRV.Descent.SuccessBound

-- ── Whole-program QFT-in-PPM arc (2026-07-29) ───────────────────────────────────
-- `SuccessBound` closed the ORACLE. These close the QFT stage: `AngleDepth` makes the
-- rotation ANGLE a parameter (`RAngleN`, angle π/2^e) instead of the fixed 4-element
-- `RAngle`; `RotN` gives it the EXISTING PPM semantics (`rotOf`/`axisMat`, reused
-- verbatim, so this is a conservative extension); `ExactQFTInPPM` denotes the exact —
-- unbanded — inverse QFT as a rotation list; `WholeProgramExact` runs that through the
-- success chain with NO error term.
-- `ExactSynthesisImpossible` proves the price is real: for m ≥ 4 no exactly-Clifford+T
-- circuit implements `QFTinv m`. `DepthPrice`/`SynthesisObligation` name that price.
-- `StateTransfer`/`OpNormBridge`/`BandVacuity`/`WholeProgram` are the ε > 0 route.
import FormalRV.Descent.StateTransfer
import FormalRV.Descent.OpNormBridge
import FormalRV.Descent.AngleDepth
import FormalRV.Descent.RotN
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Descent.DepthPrice
import FormalRV.Descent.WholeProgramExact
import FormalRV.Descent.SynthesisObligation
import FormalRV.Descent.ExactSynthesisImpossible
import FormalRV.Descent.BandVacuity
import FormalRV.Descent.WholeProgram

-- The exact inverse QFT as a genuine `PPMProg`: `lowerRotN` extends the four-arm `lowerRot` to
-- every angle depth by an adaptive teleport CASCADE (exact, terminating at the Clifford level),
-- and `exactShorPPM` is the parametric Shor PPM program built on it — wf + exact per-branch
-- denotation, no band, no epsilon. See ExactShorPPM's §9 honest scope: the success bound is
-- CONJOINED, not derived from the program's branch operators.
import FormalRV.Descent.LowerRotN
import FormalRV.Descent.ExactShorPPM

-- The BORN layer over PPM branches: `sumSlots` is the branch index set matching `progDenote`'s
-- own slot recursion, and `progDenote_born_complete` proves that EVERY `PPMProg`'s branch
-- operators form a POVM (no hypotheses). Specialising to `exactShorPPM` derives
-- `sum_branchScalarN_normSq` (the cascade's scalars sum to 1 — derived, not tabulated) and
-- `exactShorPPM_phase_marginal` (the phase-register marginal of the compiled program IS the
-- ideal operator's). See PPMBorn's honest scope: it does NOT reach `probSuccessOfState` —
-- the `kronSq`/`revPerm` width transport and the LSB/MSB endianness bridge are still open.
import FormalRV.Descent.PPMBorn

-- ── Born layer over PPM branches + the real oracle (2026-07-29) ─────────────────
-- `OracleSideConditions`: `opsOK`/`width` for the REAL modmul gate at every (bits,N,a,ainv), by
-- projecting `modmult_MCP_gate_wellTyped` — no `decide`. `CtrlAncSideConditions`: the same for
-- `ctrlAnc` (ancilla-mediated control, needed because `Gate.ctrlBy .CCX = none`), plus
-- `applyMat_ctrlAnc` — control IS the controlled matrix on the clean-ancilla subspace.
-- `PPMBorn`: `progDenote_born_complete`, hypothesis-free POVM completeness for EVERY PPMProg.
-- `PPMSuccess`: the success bound DERIVED from the program's own branch operators — but see its
-- §0 honest scope: its `PhaseMarginalBridge` hypothesis is FALSE at the natural input, because
-- `exactQpeRotsN` applies the oracle ONCE, UNCONTROLLED. Closing that is what the `ctrlAnc`
-- side conditions above are for.
import FormalRV.Descent.OracleSideConditions
import FormalRV.Descent.CtrlAncSideConditions
import FormalRV.Descent.WidthTransport
import FormalRV.Descent.RealOracleInstance
import FormalRV.Descent.PPMSuccess

-- Controlled powers IN the compiled program: `ctrlFold` + `ctrlAnc` give the k+1 controlled
-- oracle members, and `uc_eval_famOracleGate_eq_controlled_powers` relates them to SQIR`s
-- `controlled_powers` on the clean-ancilla sector. See its ss7: `FamPhaseMarginalBridge` is still
-- a HYPOTHESIS (b1b width/frame, b2 H-layer normalisation, b3 input, b4 bitRevResidual remain).
import FormalRV.Descent.PPMSuccessFam

-- Residual (b2) of `PPMSuccessFam` ss7 CLOSED: `hLayerU` IS `npar_H` (same recursion), so the
-- existing `HLayerDict.hLayerMat_dictionary` already accounts for the H-layer discrepancy exactly
-- as `(sqrt 2/2)^k` plus the bit-reversal frame. (b1b) width/frame and (b3) input remain open.
import FormalRV.Descent.PPMBridgeResiduals

-- (b1b)/(b3) of the PPMSuccessFam bridge. NOTE both carry structural caveats found by audit:
-- FamWidthTransport states everything at `realWidth + famAnc`, which is NOT definitionally the
-- bridge`s `famWidth`, so it cannot yet be applied to a bridge-typed psi; and FamInputState`s
-- state is the frame-wrong representative (the composable input is its narrow bit-reversal).
-- See each file`s honest-scope block.
import FormalRV.Descent.FamWidthTransport
import FormalRV.Descent.FamInputState

-- (b3) FRAME REPAIR: `famInitState` is the frame-WRONG representative (support at a multiplier
-- ancilla wire once revPerm-transported); `famInitStateRev` is the composable one. Both input
-- hypotheses re-proved for it; reversal is free because `revFin` is an involution.
import FormalRV.Descent.FamInputStateRev

-- (b1b) WIDTH STEP CLOSED: `generalize ... at psi` retypes the vector, so FamWidthTransport`s
-- results DO apply to a bridge-typed psi. Refutes the audit`s "cannot be applied". Open after this:
-- the bridge`s RHS identification (bitRevResidual survives per-outcome; washes out at the sum).
import FormalRV.Descent.FamWidthBridge

-- (b4) per-outcome: the bitRevResidual is a phase-index RELABELLING
-- (`bitRevResidual_mulVec`), and it CANCELS against the `bitReverseVal (k+1) x` already on the
-- bridge`s RHS by involutivity. Previously accounted only at the acceptance SUM.
import FormalRV.Descent.BitRevCancel

-- (b4) last hop: `splitEquiv` is a genuine Equiv (not a cast), giving `sum_fiber_high` and
-- `highMarg_eq_fiber` — `highMarg` in the exact shape `prob_partial_meas_basis_eq` produces.
-- What remains between them is index SPELLING only (jointIdx vs kron_vec_combine).
import FormalRV.Descent.HighMargFiber

-- (b4) CLOSED at the Born level: `prob_partial_meas_bitRevResidual` — measuring outcome w after
-- the residual = measuring revFin m w of the original. Cancels against the bridge`s own
-- `bitReverseVal (k+1) x`. All five residuals (b1a,b1b,b2,b3,b4) are now separate theorems;
-- what remains is their ASSEMBLY into FamPhaseMarginalBridge.
import FormalRV.Descent.BornBitRevCancel

-- ONE OBJECT: `exactShorPPMFam` has BOTH controlled powers and a proved exact per-branch
-- denotation. It is definitionally `exactShorPPM` at the family oracle gate, so the exact
-- denotation theorem applies verbatim once the two Gate-IR side conditions are supplied.
import FormalRV.Descent.FamRealizes

-- THE CONVENTION RECONCILIATION: phaseMarg (LOW bits, bridge LHS) <-> highMarg (HIGH bits, b4)
-- <-> prob_partial_meas (HIGH bits, bridge RHS). `phaseMarg_revPerm` is the non-obvious step: the
-- LOW block of a revPerm-reversed index is the BIT-REVERSAL of the HIGH block.
import FormalRV.Descent.PhaseMargExchange

-- kronSq re-bracketing (`kronSq_assoc` via the ENTRY-WISE route; the generalize/subst idiom
-- provably does NOT apply to kronSq — see `naive_rw_route_fails`), and the bridge assembly.
-- ⚠ FamBridgeProof LOCALISES A PROGRAM DEFECT: `bridge_iff_residual` proves the bridge is
-- EQUIVALENT to `SwapCascadeResidual`, whose shape is REFUTED for every real scalar
-- (`no_scalar_repairs_the_insertion`). The compiled IQFT stage is swap-FREE while the oracle uses
-- full-QFT ordering. The fix is in the PROGRAM, not the proof.
import FormalRV.Descent.KronRebracket
import FormalRV.Descent.FamBridgeProof

-- THE FIX. ExactQFTFull: the swap-inclusive IQFT, denotation = scalar • uc_eval (QFTinv m), no
-- revPerm. FixedBridgeProof: THE END-TO-END THEOREM — `frame_phase_marginal_bridge` is a THEOREM
-- and `frameSuccessProb_ge_kappa` is UNCONDITIONAL (no bridge hypothesis), witnessed at odd N=15.
-- ⚠ ExactShorPPMFixed uses the APPEND order and is STILL DEFECTIVE (see its header); it is kept
-- only for its `shorPPMOver` generalisation. The correct order is PREPEND — FixedBridgeProof.
import FormalRV.Descent.ExactQFTFull
import FormalRV.Descent.ExactShorPPMFixed
import FormalRV.Descent.FixedBridgeProof

-- MILESTONE (owner 2026-07-29): PPM design consolidation.
-- PPMProgN: `useMagic (neg) (α) (q)` + `useZero`, and `ancAmpsOfProg : PPMProgN → List ℂ` — the
-- ancilla amplitudes DERIVED FROM THE PROGRAM. Crux: `ancAmpsOfProg (lowerFlatNM a c rs) =
-- ancAmpsN rs`, unconditional. `countMagicN ⟨3⟩ = Resource.countMagicT` along the embedding, so the
-- shared API is RECOVERED not replaced. ⚠ `progDenoteN_marker_blind` is `rfl` — the coupling runs
-- through the INPUT STATE, not the matrix; and no Shor program is migrated to this IR yet.
-- StageParametric: all FOUR stages parameters; `k` disappears from the generic layer.
-- FrameDiscipline + FRAMES.md: the canonical index-frame inventory + per-stage regression guards.
import FormalRV.Descent.PPMProgN
import FormalRV.Descent.StageParametric
import FormalRV.Descent.FrameDiscipline

-- RESOURCE LAYER. CtrlAncReuse: `ctrlAnc1` shares ONE ancilla wire (`ancCount1` is a MAX over
-- `.seq` where `toffCount` is a SUM) — `ancilla_improvement_factor` proves old = toffCount x new,
-- and `tcount_ctrlAnc1_eq_ctrlAnc` proves the saving is FREE. RossSelinger: `RSInstance` (a
-- structure, never an axiom) with the RS ceiling `tOf rots <= rsK + 3*rsFloor eps`; the composition
-- gives error <= SUM of per-rotation eps. Key: `rsRots_deepMagicCount_zero` — on the SYNTHESIZED
-- program magicDepth <= 3, so `countMagicT` is the COMPLETE bill; the undercount is a property of
-- the UNsynthesized program only.
import FormalRV.Descent.CtrlAncReuse
import FormalRV.Descent.RossSelinger
import FormalRV.Descent.ResourceCapstone

-- MILESTONE ACCEPTANCE. FrameProgN: `exactShorPPMFrameN` — the SAME object carries the proved
-- success bound AND the magic ledger (`exactShorPPMFrameN_succeeds_and_prices`, hypothesis-free at
-- odd N=15 via `frameSuccessProbN_and_ledger_at_15`). The `countMagicT` undercount is QUANTIFIED:
-- `magicMarkCount = countMagicT + deepMagicCount + countP (exp = 2)` — it misses the depth-2 |Y>
-- column too, not only the deep one. VariantDemo: the BANDED variant as an instantiation, 5 new
-- lemmas, NO generic lemma generalised.
import FormalRV.Descent.FrameProgN
import FormalRV.Descent.VariantDemo

-- WELD. FrameViaStages: the certified program IS a StageSpec; FINDING — `StageSpec.prog` is
-- hardwired to `lowerFlatN`, so `stagesProgN` supplies the annotated analogue
-- (`stagesProgN_ne_map_prog` proves they are different objects, not a renaming).
-- BandedC: a depth-c banded IQFT over RAngleN — 1 new lemma, ZERO generic lemmas changed;
-- `bandedC_tradeoff_strict` is the resource/accuracy tradeoff as a theorem.
-- ⚠ `toy_scale_only_exact_certifies`: at N=15 EVERY certifying band IS the exact ladder — the
-- variant is distinct only at RSA scale (`bandedC_certified_at_RSA2048`).
-- MagicLedger: the angle-blind ledger API, hoisted out of the Shor-specific module.
import FormalRV.Descent.MagicLedger
import FormalRV.Descent.FrameViaStages
import FormalRV.Descent.BandedC

-- BandedFrame: bands the FIXED (framed) program. `bandedFrame_born_ratio_ge_kappa` — the
-- program`s OWN PPM Born ratio >= kappa/(log2 N)^4 with NO ideal-side hypothesis.
-- ⚠ TWO capstones and they do not overlap: A is discharged but its own conjuncts prove the object
-- IS `frameStages` (not banded); B is a genuine band but carries `IdealFramedRotationAchieves`,
-- which the audit showed is `BandedC`s hypothesis RENAMED. Variant-AND-certified is NOT achieved.
-- The residual is now 3 NAMED mismatches (readout HIGH vs LOW bits, ratio vs sum, bit-reversed score).
import FormalRV.Descent.BandedFrame

-- FrameIdealDischarge: the ideal side of the banded variant is now a THEOREM, not a hypothesis.
-- The whole obstruction was the readout FRAME: `phaseMarg` reads the LOW m bits, `prob_partial_meas`
-- the HIGH bits, and they differ by `revPerm` — a PERMUTATION, so it preserves l2norm/l2dist ON THE
-- NOSE and every `state_transfer_compose` side condition survives it.
-- `bandedFrame_success_ge_discharged_at_15` : hypothesis-free, odd N=15, at EVERY band c.
-- ⚠ does NOT discharge BandedFrame`s literal predicate (which omits the reversal) — see §6.
import FormalRV.Descent.FrameIdealDischarge

-- BandedFrameRSA: the RSA-scale certificate — band 63 at m=4096 is POSITIVE, PROPER, and
-- non-coincident, with NO ideal-side hypothesis. `ProperCertifying` is discharged at two concrete
-- points and proved UNINHABITED at the toy register (so it is not a vacuous side condition).
import FormalRV.Descent.BandedFrameRSA

-- StageParametricN: the annotated program as a function of the StageSpec.
-- Audit: Lean is clean; 2 of 3 conjuncts of its capstone duplicate `BandedFrame` lemmas.
import FormalRV.Descent.StageParametricN

-- Stage3FrameGuard: (stage-3 list, oracle gate) pair-level frame guard, 54 attributable controls.
-- ⚠ §D1 proves a REAL FALSE PASS: the detector reads only the rightmost factor, so an oracle
-- repaired TWICE is certified `.ok` when it is genuinely `uncompensated`. Sound only on the
-- `trailingCascades <= 1` sector (`detector_eq_parity_of_le_one`). Named open item: a ctrlFold
-- tail lemma giving `trailingCascades (famOracleGate ...) = 0`.
import FormalRV.Descent.Stage3FrameGuard

-- FactoringBridge: links Descent to the Shor factoring theorems.
-- ★ THE REAL RESULT is §F `frameFactorProb_eq_frameSuccessProb`: under a good base the compiled
-- program`s FACTOR-yielding Born ratio IS its ORDER-FINDING ratio — the SAME number. `factorWitnessed`
-- carries its own minimality clause, so it pins o = r. Hence the repo`s pre-existing
-- `frameSuccessProb_ge_kappa` ALREADY WAS a factoring theorem.
-- ⚠ `exactShorPPMFrame_factors_N` therefore has ZERO net new program-dependent content:
-- (0),(1) pre-existing, (2)=(1), (3) program-free decoration. Docstring corrected in-file.
-- Genuinely new: §A `verifiedOp_eq_uc_eval_QPE` / `finalStateOfOp_verifiedOp` (the Descent->Shor
-- link that did not exist) and §A.1 the ModMulImpl / well-typedness discharges.
import FormalRV.Descent.FactoringBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ValueRail
-- 2026-08-03: the Gidney-2025 SPEC layer (arithmetic instance) and the two CFS lemmas it needs.
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircRunAtDenote
import FormalRV.Shor.CFS.EHFactorRecovery
import FormalRV.Shor.CFS.ResidueArithTwoBase
import FormalRV.Shor.CFS.DlogResidueBridge
import FormalRV.Shor.CFS.ModularAccumulation
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.InstanceSpec
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop4.Modulus
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.WindowDecomposition
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DlogTable
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop1.Value
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop3.Value
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Value
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.Inverse
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ApproxModexpValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DlogSumReindex
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.CircuitLiftBoundary
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.HoareDensity
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ReleaseTriple
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PerPrimeTriple
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.GadgetTriples
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ShippedGadgetSuperposition
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.SuperpositionLift
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.FrozenGadgetAnchors
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.EndToEnd
import FormalRV.Audit.Gidney2025.MainTheorem
-- ★★★★★★ THE END-TO-END VALUE COLUMN, COMPOSED: `gApproxModexp`'s prime loop computes
-- `pyApproxModexp`'s fold at every width, from ONE named per-prime arrow (§3), with the
-- per-prime residue's side conditions discharged from the spec record (§4).
import FormalRV.Audit.Gidney2025.EndToEndSemantics
-- ★★★★★★ M4 STEP 1 — the FIRST theorems relating `dSem` and `Circ.denote`: they AGREE on the
-- measure-and-reset cell and DIVERGE at a genuine feed-forward `cif` (witness exhibited).
import FormalRV.Audit.Gidney2025.TwoSemanticsBridge
-- ★★★★★★ PHASE A OF THE REFACTOR — the Clean end-to-end chain's oracle coupling, REMOVED where it
-- is removable: of the 6 hypotheses mentioning `RealModexp`, `hQpsi` and `hExpAgree` touch it only
-- through a lambda that `hpsiOut` identifies with `psiOut`, so ONE `funext` decouples both.
-- ⚠ §3 names the irreducible remainder (`hbwt`/`hbe`/`hbs`/`hpsiOut`) and why `Gate` cannot reach
-- the frozen program: `gApproxModexp_not_in_fragment`.
import FormalRV.Audit.Gidney2025.CleanPsiGeneric
-- ⚠★★★★★★ THE DEFECT THAT BLOCKS `hQpsi` AT THE FROZEN PROGRAM, MACHINE-CHECKED: `ourReadout`
-- sums a summand that ignores its binder, so it collapses to `(P * c) % trunc` (§1, a theorem for
-- ALL `Tf`) — while the frozen `lookup4Val` is genuinely per-prime, and the shipped six primes
-- give six DISTINCT contributions (§2, `#guard`). ⇒ `ourBAct` is not what the frozen program
-- computes; the repair is to the SPEC. §3 exhibits the `Pcount := 0` degeneracy that would
-- "discharge" `hQpsi` without content.
import FormalRV.Audit.Gidney2025.ReadoutPrimeBlindness
-- ★★★★★ THE MISSING LOADER — the frozen program MANUFACTURES its seed (the H scatter band) rather
-- than receiving one, so nothing frozen had the `Nat → Nat → Nat → (Nat → Bool)` shape the Clean
-- interface's `psiOut` binder needs. `seedLoad` supplies it, and `seedLoad_injective` ties a band
-- branch to a seed VALUE — the fact the ∃-bound superposition family never gave.
-- ⚠ §1 also machine-checks that the frozen seed band is STRIDE-3, not the contiguous band the
-- Clean obligations are phrased over.
import FormalRV.Audit.Gidney2025.FrozenSeedLoader
-- ⚠★★★★★★ THE PREREQUISITE SPEC REPAIR — a spec the PROGRAM CAN FALSIFY. `G25Instance` has 39
-- fields and NOT ONE mentions a circuit, so no edit to the frozen program can violate it. ⚠ The
-- obvious fix (`body : Circ` + `hFrozen : body = gApproxModexp`) DOES NOT WORK: the witness closes
-- it by `rfl` and both sides move together under an edit. So `G25ProgramSpec` pins STRUCTURAL
-- invariants (head/tail factorisation, fragment boundary), each with a FAILING witness (§3).
import FormalRV.Audit.Gidney2025.ProgramCarryingSpec
-- ⚠★★★★★★ THE §5.2 COMPRESSION LIMB, RE-GRADED — both backbone ledger cells were wrong, in
-- OPPOSITE directions. §1: arrow (1) is not "undischargeable at the shipped configuration", it is
-- VACUOUS there — `hm0 : (var "modulus").eval env = mm` with `hmm : 0 < mm` is contradictory at
-- `smallD` and `rsaD`, neither of which binds "modulus" (an unbound `.var` evaluates to 0). The
-- defect was INTRODUCED by StepAtBinder §7's repair (2), and nothing recorded it. §3: arrow (2) is
-- not ⬜ — it is closable with no circuit plumbing, and is closed here on the program's own model
-- function at its own modulus `pAt i - 1`, with every number-theoretic hypothesis discharged.
import FormalRV.Audit.Gidney2025.CompressionShippedGap
import FormalRV.Audit.Gidney2025.CostArgumentAudit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LoopLiftKit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.CircuitBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.StepAtBinder
import FormalRV.Shor.ProgramAdapters.Semantics.Core.DenoteCongruence
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.BodyCongruence
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.ShippedCallSite
-- ⚠ the §5.2 arrow whose hypothesis set is SATISFIABLE at a shipped configuration: the
-- `var "modulus"` waypoint of `Loop2/ShippedCallSite.lean` is unbound in every shipped `VarEnv`
-- (`Audit/Gidney2025/CompressionShippedGap.lean`), and `GExpr.lit` is the `ArrEnv`-free
-- alternative that needs no binding.  Ends in an UNCONDITIONAL theorem at `smallD`.
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.LitCallSite
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.ShippedCallSite
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.StepShape
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.CircuitBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.CapstoneWitness
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DenoteErasureAudit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PowModBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Capstone
import FormalRV.Descent.MeasuredPPMGap
import FormalRV.Audit.Gidney2025.L3_PPM
import FormalRV.Descent.PPMNonVacuous
import FormalRV.Descent.ParametricDenote
import FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery
import FormalRV.Audit.GidneyEkera2021.FullSyscallListing
-- ⚠★★★★★★ GAP M10 — THE CANONICAL CIRCUIT-LANGUAGE SUITE WAS OUTSIDE THE BUILD CLOSURE.
-- `FormalRV/QParam/` (the elaborator, the unitary extractor, 16 worked exercises, 915
-- `#verify_clean` gates) was imported by NOTHING outside its own directory, so `lake build`
-- never compiled it and CI never ran a single one of its gates. Certified-but-unbuildable
-- licenses nothing — break the canonical path and no build goes red. Same defect as the
-- `ControlledModAdd` block above; same fix.
import FormalRV.QParam
-- ⚠ SAME DEFECT, ONE DIRECTORY OVER. `Shor/Program/Elaborate.lean` had ZERO importers repo-wide,
-- so its 12 `#guard`s — including the POSITIVE and NEGATIVE controls for `Circ.cifSlotSafe`, the
-- guard that no `cif` re-cohères its own condition slot — had never been run by any build. It is
-- also the file the `Circ.elab` rail was deleted from (2026-08-13), and an edit to a module no
-- target builds is an edit CI cannot check.
import FormalRV.Shor.Program.Elaborate

-- ⚠★★★★★★ 2026-08-21 — THE EXERCISE SUITE MOVED IN.  `Exercise.lean` became `FormalRV/QParamSpec.lean`
-- and its 67 modules are now `FormalRV.QParamSpec.*`.  Imported here because the `Exercise` lean_lib was
-- retired, so this root is the only thing that keeps them in a build target — and an unbuilt suite
-- protects nothing (the M10 lesson the retired stanza recorded).
import FormalRV.QParamSpec

-- ⚠⚠★★★ 2026-08-24 — **THE PPM SPEC LAYER WAS OUTSIDE EVERY BUILD TARGET.**  Nothing in the tree
-- imported `FormalRV.QParamSpecPPM.*` or `FormalRV.QParamPPM.*`, so `lake build` never touched
-- them and CI could not have caught a break in any of it.  That is the same defect recorded three
-- stanzas up for `Shor/Program/Elaborate.lean`, and it matters more here: `QParamSpecPPM.Targets`
-- carries the `.qppm` proof obligations themselves, plus the `rfl`/`decide` pins that hold each
-- parsed block to what its artifact actually says and the `_is_satisfiable` witnesses that keep
-- those obligations from being claims about the empty set.  An unrun pin protects nothing.
--
-- ★ `Targets` transitively pulls in `SpecParse` (the parse + the scope check), `Obligation`
-- (`ppmSpecSat` over `toCircFresh ; Circ.toBaseCom`), `QParamPPM.File`/`ToCirc` and
-- `QParamSpec.QParamMeaning`, so this one import is the whole rail.
import FormalRV.QParamSpecPPM.Targets
-- ⚠ `PauliAlgebra` HAS NO CONSUMER YET (the frame-merge pass is the one being built), so it is
-- imported HERE BY NAME.  Without this line the lakefile's lack of a glob would leave it
-- unreachable: it would compile when named explicitly and never again — the exact defect the
-- stanza above records for the whole PPM spec layer.
import FormalRV.QParamPPM.PauliAlgebra
import FormalRV.QParamPPM.RotMerge
-- ★★ THE COMPILER-CORRECTNESS LAYER.  The PPM spec obligation is not a from-scratch proof: the
-- `.prog` triple is ASSUMED and what remains is (1) local compilation correctness per source gate
-- and (2) error control.  `CompilerCorrect` states that decomposition and proves its compositional
-- half; `QuarterRotGeneralAxis` proves the axis-independent core of (1).
-- ★★ THE STRUCTURAL ARMS OF `hLower`, AT `ε = 0` — the unit, `useq`, and the LOOP.
-- ⚠ `CompilerCorrect` §6 records that `eq_seq` covers `useq` ONLY and that "`forRange` and `cond`
--   are not corollaries of it"; `ExactLowering.foldl_useq_CEq` is that missing loop induction,
--   performed over `toBaseCom`'s actual `List.foldl` rather than assumed.
-- ★★★★★★ 2026-08-25 — **THE LEAF THAT BLOCKED EVERY REMAINING `PPM/Examples` ROW.**  Three notes in
--   this tree record the same gap in three wordings (`QuarterRotLift` §4 "the vector→channel half
--   does not exist"; `CheckQppmObligations` §2 "(b2) is open at the MULTI-FACTOR axis";
--   `Obligation` §3's table "the MULTI-FACTOR axis … is numeric-only").  All three are about the
--   JOINT Pauli measurement every `quarterRot` opens with — and `measP2_channel` discharges it at
--   ARBITRARY `dim` and arbitrary distinct wires: the compiled CX-ladder gadget IS the projective
--   measurement of the axis the source names, with the outcome on the `m` wire.
--   ⚠ It is a LEAF identity.  The four-branch assembly, the chain and the loop are still owed, so
--   no `.qppm` row closes because of it — but no row could have closed without it.
-- ★★★★★★ AND WHAT THE GADGET *COMPUTES*, on all four outcome branches, at general wires:
--   `quarterRot_branch_op` — `corr(b₀,b₁)·Π^{X_A}_{b₁}·Π^{Z_Q Z_A}_{b₀}·Π^{Y_A}₊ = c(b₀,b₁)•(S_Q·…)`.
--   The `when m[k]: frame Z q` corrections are exactly what makes the four branches agree.
--   ⚠ The two ancilla outcomes carry DIFFERENT scalars (`∓i`); `branchScalar_differs` keeps that
--   visible, because a proof of one branch asserted for all would be sound on half the outcomes and
--   the two halves have EQUAL Born weight.
import FormalRV.PPM.Proofs.PPMSyntaxPins
-- ⚠⚠⚠ AND THE DRIVER GAP THAT MADE EVERY MEASURING ROW UNPROVABLE REGARDLESS OF THE MATHEMATICS.
--   All three `TransportDriver` pipelines demand EXACT channel equality at the assumes state — false
--   for every compiled gadget, which leaves outcomes on the `m` wires and a half-mixed ancilla.
--   The ket arm is `satisfiesKetStab`, which FORGETS the wires the `ensures` does not name, so the
--   right hypothesis is agreement AFTER FORGETTING.  `ppmSpecSat_of_progSpec_ketArm` is that driver.
-- ★★★★ AND THE ACCOUNTING FOR THE TWO EXERCISE FILES: which of the 21 rows are closed, and — the
--   part a prose status cannot do — WHICH TWO ARE FALSE.  `rzLadder`/`rungCell` carry a `ppmrot`,
--   `ppmSpecSat` demands the lowering succeed, and their preconditions are satisfiable, so the
--   obligations are REFUTED rather than open.  ⚠ That is correct semantics, not a gap: a
--   symbolic-depth rotation has no exact Clifford+T form, so a lowering for one would be fabricated.
-- ★★★★ THE FIRST UNIT WHOSE `hLower` IS DISCHARGED rather than assumed: the compiled `qclaNotB`
--   and the source `qclaNotB` are proved to have the SAME CHANNEL, both sides being parses of
--   files on disk.  ⚠ It is a PURE-FRAME unit (`J = id`); a unit that MEASURES still needs the
--   quarter-rotation channel identity at arbitrary wires, which does not exist yet.
-- ★★★★ THE SMALLEST COMPLETE TEST OF THE PROOF PATH, **WITH ITS NEGATIVE CONTROLS.**  `90_Pauli`
--   is one `X` on one wire: small enough that the EXACT theory carries it end to end, which no
--   `PPM/Examples` unit is (they all compile to measurement gadgets).  ⚠ It ships with TWO
--   deliberately WRONG artifacts — wrong Pauli, wrong wire — that parse and carry the same spec,
--   and `decide` refutes both.  A gate that cannot fail is not a gate.
-- ★★★★★ AND THE `.prog` SIDE OF THE SMALL LADDER, **PROVED** — `pauli_correct`.  The meta theorem
--   is entitled to ASSUME the source triple; for a one-`X` program it need not, so `90_Pauli`'s
--   chain rests on nothing assumed.  ⚠ The proof is `Corpus/Primer/Proof.lean`'s `probe_correct`
--   arm for arm — a second idiom for the same obligation would be duplication.
-- ⚠ RENAMED 2026-08-26 (`FormalRV/PPM/Proofs/SmallProgSpecs.lean` ->
--   `FormalRV/QParamSpec/Corpus/Small/Proof.lean`); this import was left pointing at the old
--   path and `lake build` failed with `no such file or directory` rather than a Lean error.
import FormalRV.QParamSpec.Corpus.Small.Proof

-- ★ 2026-08-24 — **THE TWO PAPER ARTIFACTS, BOUND.**  `Targets` covers the SIMPLE exercises;
-- `60_GE2021.qppm` (1764 lines, 35 gadgets) and `70_Gidney2025.qppm` (2351 lines, 50 gadgets)
-- appeared in no Lean source at all until now — three scripts read them as TEXT at runtime, so
-- nothing about them was ever kernel-checked.  These two modules bind each artifact whole and
-- carry its measured census, and they pull in `QParamSpecPPM.Census`, the one home for the five
-- AST walks `DJTransport` had grown locally.
--
-- ⚠ Listed here rather than left to `Targets` because neither is a target: they are what makes a
-- target about the PAPER rather than about DJ, and an unbuilt census protects nothing.

-- ★★★★★★ 2026-08-24 — **THE THIRD PAPER'S PROGRAM, BOUND, AND IT LIVES BESIDE ITS AUDIT.**
-- On the owner's instruction the paper artifacts moved out of `QParamSpec/Corpus/` and into
-- `FormalRV/Audit/<Paper>/`, so `80_CainXu2026.prog` and the module that binds it are now one
-- folder: `FormalRV/Audit/CainXu2026/{80_CainXu2026.prog, ProgramProof.lean}`.
-- 61 gadgets, 32 spec blocks, through `prog_def` (hence through `parseChecked`) — the first of the
-- three papers to reach the rail.
-- ⚠ Without this import the module is GREEN AND DEAD: nothing else references it.
import FormalRV.Audit.CainXu2026.ProgramProof
-- ★ …and its PPM half, beside it.  CainXu is the one paper whose BOTH layers are bound today.
-- ★ …and its RESOURCE column, gadget by gadget: `specCostOK` against the artifact's own parsed
--   `resource` lines, through `QParamCompose`'s calculus.  ⚠ Five of nine keys are constrained;
--   `depth`/`width`/`ops`/`qubits` read as `True` and are NOT proved — the file says so in §5.
import FormalRV.Audit.CainXu2026.ResourceProof

-- ★★★★★★ 2026-08-25 — **THE `.sysprog` RAIL JOINS THE PACKAGE.**  `lake build` follows
-- `defaultTargets = ["FormalRV"]`, i.e. THIS FILE's import closure, and neither `QParamSys` nor
-- `QParamSpecSys` was in it: the parser, the round-trip, the resource/spec/machine obligation and
-- every `#sys_resource` refusal built ONLY when someone named the module by hand.  An obligation
-- on an unbuilt rail is an obligation nobody is running.
-- ⚠ `Pins` pulls in `Check` (the `#sys_resource` command) and `ExampleCorpus` (the `#sys_roundtrip`
--   fidelity check and the nine `sys_def` bindings), so these two imports carry the whole rail.
-- ⚠⚠ AND `lake build` STILL CANNOT SEE A `.sysprog` EDIT — Lake's module trace is the source hash
--   plus the imports', and a listing is neither, so an edited artifact REPLAYS a stale green.  CI
--   re-elaborates both files directly for exactly that reason; see `lean_action_ci.yml`.
import FormalRV.QParamSys.ExampleCorpus
import FormalRV.QParamSpecSys.Pins
-- ⚠⚠ `Laws` IS THE ONLY PLACE `tightAt` IS EVER EVALUATED and it was OUTSIDE the build graph
--   AND outside CI — while its own header claimed "both spellings are in CI for exactly this
--   reason".  That claim was false when written.
import FormalRV.QParamSpecSys.Laws
-- ★ The BOUNDS rail: the lower bound and the meta-theorems that make it one.  ⚠ Left out of the
--   closure while `Bounds.lean` was untracked; it is committed now, so the obligation builds.
import FormalRV.QParamSpecSys.BoundsProofs

-- ★★★★★★★ 2026-08-29 — **THE FACTORING SUCCESS PROBABILITY, AND THE `.prog` ROUTE TO IT.**
-- ⚠ `GoldenCriterion` and `SemanticEnforcement` were written earlier today and NEVER REGISTERED:
--   `lake build FormalRV` did not compile either of them, so the repo's headline factoring theorem
--   was outside the default target's closure.  Fixed here.
-- `QParamSpecFactoring` is the one that answers "combine QParamSpec with the extra math": its
-- oracle is `50_Shor.prog`'s own `modMulMCP` gadget (via `modMulMCP_toGate`), not a Lean-side
-- circuit, and the number theory is the only non-circuit input.
import FormalRV.Audit.Gidney2025.GoldenCriterion
import FormalRV.Audit.SemanticEnforcement
import FormalRV.Audit.QParamSpecFactoring
-- ★★★★★ `ControlledOracleChannel` gives `Corpus/Shor/ControlMatrixLift`'s control-compiler
-- ADEQUACY its FIRST CONSUMER.  That adequacy is proved and was cited by nothing outside its own
-- file; two in-tree comments (`Core/ControlCompile.lean`, `QParamSpec/ShorSlots.lean:94`) still
-- said it was open.  All three papers run their oracle under `ctrl j`.
import FormalRV.Audit.ControlledOracleChannel
-- ★★★★★ THE OFF-DIAGONAL WORD UNCOMPUTE — the rung `MeasuredANDNUncompute`'s header names as a
-- blocker with a consequence, supplied for the WORD clear.  Every measured physical skeleton is
-- phrased on `|f₁⟩⟨f₂|`; `measWordUncompute_perfect` was only about `ψψᴴ`.
import FormalRV.Shor.MeasuredWordUncomputeOuter
-- ★★★★★ The OFF-DIAGONAL + FAMILY-RESTRICTED one-bit atom — the shape the LAST residual of the
-- measured Gidney modular adder (its final flag `mz`) needs, and the only shape that can consume
-- a COMPARATOR phase oracle (diagonal only where its scratch is clean).
import FormalRV.Shor.MeasuredFlagClearOuter
-- ★★★★★★★ Gidney 2025's FULL SEMANTIC CORRECTNESS, with the `.prog` obligation as one conjunct:
-- the artifact's own top-level `outcomes` line IS the Ekera-Hastad good-pair claim, and what
-- remains is number theory (PROVED: a recovered short dlog determines a nontrivial factor).
-- ★★★★★★ THE CONVENTION: a parsed `outcomes` row IS a Born bound on the LOWERED program.
-- Every paper's final semantic theorem must CONSUME its row through this lemma; reading the
-- parsed spec and merely restating it is vacuous (see `conjunct2_needs_no_prog_control`).
import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.Audit.Gidney2025.FullSemanticCorrectness
-- ★★★★★★ ALL FOUR VERSIONS OF SHOR ON ONE ROUTE: each paper's parsed top-level row is turned
-- into a BORN BOUND on its own lowered program by the SAME lemma.  The `parse_shape` probes are
-- `rfl` off the artifacts, so a drifting `.prog` breaks a line here rather than weakening a capstone.
-- ★★★★★★ THE n-FOLD MIXTURE LEDGER — the loop rule every MEASURING `for` loop needs.
-- `MxLC_seq'` composes TWO adjacent ledgers; this composes `n`.  Its `Com` shape is
-- definitionally `Elab.unrollAsc`'s, so an elaborated `.prog` loop lands on it directly.
import FormalRV.QParamSpec.Corpus.MxLCFold
-- ⚠⚠ `gLoop2`/`gUnloop2`'s `requires` were FALSE SPECS (no record/data separation) -- repaired
-- 2026-08-29 and PINNED here, so the defect cannot silently return.
import FormalRV.Audit.Gidney2025.Semantic.Loop2Row
import FormalRV.Audit.AllShorVersionsBornBound
