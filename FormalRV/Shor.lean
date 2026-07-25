import FormalRV.QFT.AQFTCompile
import FormalRV.QFT.AQFTCompileSemantics
import FormalRV.Shor.Approx
import FormalRV.Shor.ApproxTransfer
import FormalRV.Shor.CosetBornWeight
import FormalRV.Shor.Resource.CliffordTControlledModExp
import FormalRV.Shor.Resource.ShorTCountHeadline
import FormalRV.QPE.ControlledGates
import FormalRV.Shor.Resource.ControlledModExpCount
import FormalRV.Shor.OrderFinding.Eigenstate
import FormalRV.Shor.OrderFinding.EncodingAgnostic
import FormalRV.Shor.Main
import FormalRV.Shor.MeasUncompute
import FormalRV.Shor.MeasuredWindowedModN
import FormalRV.Shor.MeasuredWindowedShorCapstone
import FormalRV.Shor.MeasuredWindowedModExpResource
-- Babbush-measured in-place windowed multiplier: the unary-iteration QROM (arXiv:1805.03662
-- §III.A/§III.C, `2^w − 1` Toffolis) + Gidney's 4-T temporary AND (`4L − 4` T) + measurement
-- uncompute + the in-place mod-N structure — value AND count on one syntactic object.
import FormalRV.Shor.GidneyTCount
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Shor.MeasuredBabbushWindowedModN
import FormalRV.Shor.MeasuredBabbushHonestTCount
-- Route (2): the ALL-temporary-AND windowed lookup-add step at the Gidney 3-per-bit layout
-- (Babbush merged-AND load + measured Gidney adder + mz-clear) — value `acc+T[v] mod 2^bits`,
-- count `4·((2^w−1)+bits)`, with the uniform 4-T model GADGET-BY-GADGET HONEST (every gadget a
-- genuine temporary AND), closing the route-(1) adder-accounting residue.
import FormalRV.Shor.GidneyMeasuredLookupAdd
-- The lookup-add step FOLDED into a whole windowed mod-N multiplier via the single-wide-runway
-- coset bridge: accumulator = Σⱼ tableValueⱼ (no per-step reduce), residue mod N = (a·y) mod N
-- (`gidneyRunwayMul_residue`), all-temporary-AND, gidneyTCount = numWin·4·((2^w−1)+bits) honest.
import FormalRV.Shor.GidneyRunwayMul
-- The IN-PLACE form y ↦ (a·y) mod N: two-pass (multiply-add a · swap · multiply-add N−a⁻¹) at the
-- Gidney layout. y-register residue = (a·y) mod N, accumulator residue = 0 (coset level), the swap
-- T-free; gidneyTCount = 2·numWin·4·((2^w−1)+bits) gadget-by-gadget honest.
import FormalRV.Shor.GidneyRunwayMulInPlace
-- The CHEAP value-composed windowed mod-N multiplier `y ↦ (a·y) mod N` EXACTLY (per-step reduced,
-- accumulator stays `< N`, NO coset readout), at the all-temporary-AND Gidney 3-per-bit layout,
-- built on the register-register MEASURED modular adder keystone `gidneyModAddRegMeasured`.
-- VALUE (`gcMul_value_init`) AND COUNT (`toffoli_gcMul = numWin·((2^w−1)+3·(bits+1))`) on the SAME
-- `EGate` (`gcMul_value_and_count`); cheapest honest per-step-reduced cost, gadget-by-gadget honest.
import FormalRV.Shor.GidneyCheapModMul
-- The IN-PLACE form `x ↦ (a·x) mod N` (Bennett `mul(a) ; swap ; mul(N−ainv)`, subtract = add of the
-- negated inverse mod N — both passes reuse `gcMul`, no second keystone) wrapped into the canonical
-- `encodeDataZeroAnc` Shor layout, WIRED to the full Shor success bound: `gcMul_shor_resource_capstone`
-- gives `probability_of_success ≥ κ/(log₂N)⁴` (the MEASURED `gcMulEncodeGate` certified to compute
-- `(a^(2^i)·x) mod N` on every encoded basis state) ∧ the cheap measured Toffoli count — Shor success
-- and count on ONE composed syntactic circuit, axiom-clean.
import FormalRV.Shor.GidneyCheapModMulInPlace
import FormalRV.Shor.GidneyCheapModMulShor
import FormalRV.Shor.MeasuredBabbushWindowedShorCapstone
import FormalRV.Shor.MeasuredBabbushWindowedModExpResource
-- Reusable measured→reversible Shor transport layers (shared by the CainXu2026 capstones).
import FormalRV.Shor.MeasuredEqRevShorFactoring
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.MeasuredQPECircuit
-- Reduce the named measured-QPE OUTPUT equality (h_output) to a controlled-power LADDER obligation:
-- if the measured ladder agrees with the reversible ladder after the initial Hadamards, the whole
-- measured-QPE density output equals the reversible QPE output (npar_H prefix + QFTinv suffix peeled).
import FormalRV.Shor.MeasuredQPEOutputDecomp
-- Decompose the monolithic ladder equality into PER-STAGE, PREFIX-STATE obligations: if each measured
-- stage agrees with the reversible stage on the reversible prefix density, the whole measured ladder
-- equals the reversible ladder (localizes the coherence obligation stage-by-stage).
import FormalRV.Shor.MeasuredQPELadderDecomp
-- OFF-DIAGONAL coherence: a measured EGate preserves the outer product |f₁⟩⟨f₂| (f₁≠f₂, the coherence
-- QPE creates) exactly when every measured wire agrees on both branches (MeasCompatible) — the
-- measReset off-diagonal slice + the whole-EGate lift + the CNOT-in/out routing shell.
import FormalRV.Shor.MeasuredStageCoherence
-- The Babbush / unary-iteration QROM read (`unaryQROMPos`) is MeasCompatible across a single-bit
-- (local-control) branch difference: its measured AND-ancillas depend on the root control + address,
-- NOT the local control, so it preserves off-diagonal coherence (the lookup avoids the branch bit).
import FormalRV.Shor.MeasuredBabbushCoherence
-- The PHYSICAL (phase-perfect) Babbush lookup `unaryQROMPosPhys` — a density `BaseCom` mirroring
-- `unaryQROMPos` but with Gidney's X-basis-measure + CZ-fixup (`measANDUncompute`) in place of each
-- decohering `EGate.mz`.  `unaryQROMPosPhys_outer_on_clean`: on clean AND-ancilla inputs it preserves
-- off-diagonal outer products |f₁⟩⟨f₂| ↦ |applyNat(unaryQROMPos)·⟩⟨·| with NO address-agreement
-- hypothesis — the coherence the `EGate.toCom`/`measReset` model cannot supply for the data-dependent
-- (`ctrl ∧ address`) AND-ancilla.  Does NOT redefine `EGate.toCom`; a Gidney-based semantic fill-in.
import FormalRV.Shor.MeasuredBabbushPhys
-- The NEGATED-input measured-AND uncompute `measANDNUncompute r t c = H c ; meas c (X t; CZ r t; X t;
-- X c) cskip` — the perfect phase fixup for an ancilla holding `r ∧ ¬t`, with the OFF-DIAGONAL density
-- theorem `measANDNUncompute_outer` (no branch agreement on the measured wire).  Needed because the
-- measured Gidney adder's reverse-sweep carries fire with `read ∧ ¬target` AFTER the final-CX cascade
-- (target = a⊕b there), so the plain measANDUncompute wire model does NOT apply.
import FormalRV.Shor.MeasuredANDNUncompute
-- The PHASE-PERFECT physical version of ONE measured reverse step of the Gidney adder: the carry
-- `EGate.mz (carry_idx i)` replaced by `measANDNUncompute (read_idx i)(target_idx i)(carry_idx i)`
-- (the carry fires with `read ∧ ¬target` — the earlier read∧target wire model was REFUTABLE on real
-- adder states, see the file's wire-choice correction), keeping the CX gates.  Preserves off-diagonal
-- coherence even when the carry DIFFERS across branches.  Plus the 4-class measurement-site
-- classification for `gidneyModAddRegMeasured` (carry ANDNs vs read-word mzList vs flag).
import FormalRV.Shor.MeasuredAdderCarryPhys
-- STRUCTURAL well-typedness (wire-bounds) of the physical measured Gidney adder core
-- `gidneyAdderMeasuredPhys` — `baseComWellTyped_gidneyAdderMeasuredPhys` discharges the Cain/Xu
-- ledger's last hypothesis `hcore`.  NOT a semantic/coherence claim.
import FormalRV.Shor.MeasuredAdderCoreWT
-- Cascade of PLAIN measured-AND uncomputes clearing a word whose bits are `ctrl ∧ bIdx i`
-- (`measANDWordClearPhys` + off-diagonal `measANDWordClearPhys_outer`, matching `mzList`'s Boolean
-- post-state; per-branch AND preconditions only — no cross-branch word agreement).  Closes the
-- CONTROLLED modular adder's read-word site (restored mask = live AND), 100% reuse of measANDUncompute.
import FormalRV.Shor.MeasuredANDWordPhys
-- The GENERIC single-wire measurement-uncompute with an ARBITRARY unitary phase fixup
-- (`measPhaseFnUncompute dim U q = H q ; meas q (U ; X q) cskip`) + off-diagonal
-- `measPhaseFnUncompute_outer`: closes the measurement physics of ANY data-dependent single-bit mz
-- given a per-branch diagonal-phase fixup unitary (no cross-branch value agreement); subsumes the
-- plain measured-AND channel (`measPhaseFn_subsumes_AND`).  The modular adder's final comparison
-- flag reduces to exhibiting a concrete such U (a comparator-phase circuit — Toffoli cost ⇒ a count
-- bridge will be required when it is fixed).
import FormalRV.Shor.MeasuredPhaseFnUncompute
-- The CONCRETE flag comparator-phase fixup `flagComparePhaseU` (copy operands + Cuccaro add-const +
-- regCompareXor into clean scratch ; CZ(ctrl, cmp) ; uncompute) with its diagonal-phase theorem
-- `flagComparePhaseU_diagonal`: phase (−1)^{ctrl ∧ decide(A ≤ T + C)} — branch-independent, built
-- entirely from verified comparator/adder primitives.  NOTE: has genuine Toffoli content (see the
-- count-bridge TODO in GidneyModAddRegPhys §12).
import FormalRV.Shor.FlagComparePhase
-- The physical CONTROLLED measured modular adder: the residual-parametrized skeleton
-- `cGidneyModAddRegMeasuredPhysWithResiduals` (historical layering), the read-word closure, and the
-- FULLY CLOSED `cGcStepPhys_outer_closed` — the physical cGcStep with the CONCRETE `flagComparePhaseU`
-- flag fixup: both Babbush lookups, both carry sweeps, the read-word clear, and the flag clear all
-- discharged; NO residual channels, NO arbitrary U.  Count-bridge TODO in §12 (the physical circuit
-- includes the comparator-phase fixup; EGate.toffoli is not its count until bridged).
import FormalRV.Shor.GidneyModAddRegPhys
-- The RESIDUAL-FREE physical fold of the controlled windowed multiplier: `cGcMulNPhys`/`cGcMulPhys`
-- mirror the exact `cGcMulN`/`cGcMul` EGate folds window-for-window using the fully-closed physical
-- step (concrete flagComparePhaseU fixup), and `cGcMulNPhys_outer_closed`/`cGcMulPhys_outer_closed`
-- prove the off-diagonal density semantics = the exact syntactic Boolean post-state, from CGCInv +
-- in-spec (N ≤ 2^(n+1), acc < N) + one clean scratch band.  No residual channels, no arbitrary U.
-- Count note: the physical fold CONTAINS flagComparePhaseU per window — EGate.toffoli is NOT the
-- physical count pending the GidneyModAddRegPhys §12 count bridge.
import FormalRV.Shor.GidneyControlledMulPhys
-- The physical IN-PLACE controlled multiplier `cGcMulInPlacePhys` (physical mul-a ; embedU Fredkin
-- swap ; physical mul-(N−ainv)) + the physical ENCODED local multiplier and its encoded corollaries
-- (`…_outer_on_encoded_cval`/`_true_`/`_false_on_encoded`): off-diagonal density semantics = the exact
-- `cGcMulInPlace`/`cGcMulEncodeGateControlledLocal` EGate post-states, from encoded basis inputs
-- `cGcEncodedState x cval` — scratch cleanliness DERIVED from the encoding (no extra hypothesis).
-- The composition bridge toward the routed stage (NOT end-to-end).  Physical count caveat unchanged.
import FormalRV.Shor.GidneyControlledEncodePhys
-- THE WIRE-SHIFT SIMULATION THEOREM: `shiftCom m` re-indexes a physical BaseCom by +m, and
-- `c_eval_shiftCom_kron`/`c_eval_shiftCom_outer` prove the shifted channel = identity ⊗ the original
-- (kron transport; hypothesis-free — load-bearing `pad_u_shift` covers unitaries AND projectors since
-- proj IS pad_u).  Lets every base-0 physical circuit run at any offset with zero re-proving.
import FormalRV.Shor.ShiftBaseCom
-- The PHYSICAL routed QPE-controlled stage `routedStageAtPhys` at the physical width
-- m + ((n+1) + cGcPhysAnc w (n+1)) (= legacy width + comparator scratch — a Gidney physical fill-in
-- width, NOT QianXu paper-resource-faithful): embedU CX ; shiftCom m (physical encoded multiplier) ;
-- embedU CX.  `routedStageAtPhys_outer_on_encoded_work`: off-diagonal density semantics = the EXACT
-- syntactic `EGate.applyNat (routedStageAt …)` — cross-branch (F₁ j ≠ F₂ j) allowed, measured
-- semantics NEVER via EGate.toCom.  Count caveat (flagComparePhaseU Toffolis) stands.
import FormalRV.Shor.GidneyRoutedStagePhys
-- (bounded-slice variants `routedStageAtPhys_outer_on_encoded_work'` etc. + the physical-width encoded
-- bridge `encodeDataZeroAnc_physWidth_eq_cGcEncodedState` live in GidneyRoutedStagePhys.)
-- The reusable SUPEROPERATOR-LINEARITY LIFT `c_eval_eq_of_agree_on_support`: two BaseCom channels that
-- agree on every basis-pair outer product |F i⟩⟨F j| from a finite support agree on any pure density
-- |ψ⟩⟨ψ| with ψ = ∑ αᵢ|F i⟩ (via c_eval_finset_sum; no positivity).  The mechanism (helper C) for
-- lifting per-basis-pair stage equalities to the whole measured-QPE prefix density.
import FormalRV.Shor.CEvalSupportLift
-- The REVERSIBLE-STAGE basis action (helper A / G2 support): `uc_eval_reversibleStage_toUCom_on_basis`
-- + `c_eval_reversibleStage_toUCom_outer` — the off-diagonal density action of
-- `embedU (control j (map_qubits (·+m) (Gate.toUCom g)))` on basis pairs = `if Fₖ j then shifted-image
-- else Fₖ` (built directly from the control proj-decomposition + the map_qubits kron factorization;
-- no shiftGate-toUCom bridge needed).  Reusable for matching physical stages to reversibleStageAt.
import FormalRV.Shor.ReversibleStagePhys
-- The FAITHFUL literal-T count over the density-circuit IR `BaseCom`, in the SHARED resource layer.
-- `FormalRV.Resource.comTGateCount` (leaf = `Framework.tGateCount`, the literal U_T/U_TDAG node count)
-- charges every physical CCX at 7 T via the verified bridge `tGateCount (Gate.toUCom g) = Gate.tcount g`
-- — a NON-vacuous replacement for the deleted app3-structural `comToffoli` (which was identically 0
-- because `BaseUnitary` has no 3-qubit primitive).  The Shor layer reduces the count on the measured-QPE
-- circuit shape to `(∑_{j<m} comTGateCount (stage j)) + tGateCount (QFTinv m)` (npar_H prefix = 0 T; the
-- QFT rotation-T term is RETAINED, not dropped), proves `shiftCom` charge-0 (compile-time wire relabel,
-- not a physical SWAP), and supplies a real state-prep circuit `shorInitPrep` with proved 0-T cost +
-- semantics `uc_eval shorInitPrep |0…0⟩ = Shor_initial_state`.  Paper audit files only INSTANTIATE these
-- (resource-infrastructure rule).  PhysBaseComTCount transitively imports Resource.BaseComTCount.
import FormalRV.Shor.Resource.PhysBaseComTCount
import FormalRV.Shor.Resource.ShorInitPrepTCount
-- The CONSOLIDATED multi-metric resource VECTOR (t/h/x/cnot/oneQ/gates/meas/width, one `AddCommMonoid`
-- fold `FormalRV.Resource.comRVec` + worst-case `comRVecWorst` + `HasResourceCount` instance, reusing
-- the existing shared counters), and its Shor-layer reduction on the measured-QPE shape:
-- `comRVec (measuredQPE …) = uRVec (npar_H m) + (∑_{j<m} comRVec (stage j)) + uRVec (QFTinv m)` (QFT
-- one-qubit/CNOT closed via IQFTCount; prep vector = 1 X / 0 T / 0 CNOT).  Consolidates the standalone
-- comTGateCount as the vector's `.t` coordinate.  PhysBaseComResourceVector transitively imports the
-- shared `Resource.BaseComResourceVector` + `QFT.IQFTResourceVector`.
import FormalRV.Shor.Resource.PhysBaseComResourceVector
-- FIRST DOWN-PAYMENT on opening the symbolic per-stage `comRVec` summand (reviewer task 4): closed
-- `comRVec` for the smallest reusable Clifford leaves of the physical stage — `measANDUncompute`
-- (`.t = 0`), `measANDNUncompute` (`.t = 0`), and the reusable `embedU (CX)` = 1 CNOT / `embedU (CCX)`
-- = 7 T atoms.  The stage's Toffoli-bearing pieces (Babbush lookup, flagComparePhaseU comparator, the
-- measured adder `cGidneyModAddRegMeasured` lacking a BaseCom coherence channel) are the documented
-- ≈2–4 week bottleneck, explicitly NOT closed — no closed integer stage count is claimed.
import FormalRV.Shor.Resource.PhysLeafCounts
-- ALL-FIELD closed `comRVec` of the measured Gidney adder core `gidneyAdderMeasuredPhys` — every
-- `.F` field as a closed formula in `n` (headline at width `n+2`): t = 7(n+2), h = 5(n+2),
-- x = 3(n+2), idc = 1, cnot = 14n+22, oneQ = 15n+31, gates = 29n+53, meas = n+2.  Proved over the
-- shared `Resource.count*`/`uRVec_toUCom`/`comRVec` (NO EGate.tcount, NO private counters).
import FormalRV.Shor.Resource.PhysMeasuredAdderCount
-- Opening the base multiplier `cGcMulEncodeGateControlledLocalPhys` two structural layers (round 5):
-- WT reduction + resource-vector decomposition through the encode-wrapper and in-place pass/swap/pass,
-- bottoming out at the two `cGcMulNPhys` window-fold passes (the measured `cGcStepPhys` core = the
-- documented deep bottleneck).  All encode/swap gate well-typednesses DISCHARGED; no forced integers.
import FormalRV.Shor.Resource.PhysBaseMulDecomp
-- Opening the window-fold multiplier `cGcMulNPhys` (round 6): the LAST structural layer before the
-- measured-gadget core.  WT reduction (⇐ per-window well-typedness) + NATIVE `comRVec` fold
-- decomposition (= base identity + ∑ windows), reducing `cGcMulNPhys` to the PER-WINDOW measured core
-- `mulNWindow` (= `cGcStepPhysFlagOnly` + `flagComparePhaseU` comparator + `measPhaseFnUncompute` +
-- measured adder — the deepest remaining bottleneck, NOT opened).  Native `comRVec`, no `EGate.tcount`.
import FormalRV.Shor.Resource.PhysMulNDecomp
-- CLOSES the FIRST of the two deepest measured gadgets, the Babbush unary-QROM lookup `mulNLookup`
-- (= `cGcStepLookupPhys` = `unaryQROMPosPhys`): its native `comRVec` closed Clifford-ladder fields
-- (T = 7·(2^w−1), H = 5·(2^w−1), X = meas = 2^w−1, S = 0 — table-INDEPENDENT) + its `BaseComWellTyped`
-- (from the concrete step layout).  `.cnot`/`.gates` carry a table-dependent base-word-CNOT term (stated
-- honestly, not faked).  Native `comRVec`/`uRVec` only, no `EGate.tcount`.
import FormalRV.Shor.Resource.PhysLookupDecomp
-- OPENS the SECOND of the two deepest measured gadgets, the measured Gidney modular adder `mulNAdder`
-- (= `cGidneyModAddRegMeasuredPhysWithResiduals`): structural `comRVec` decomposition into its 8 pieces
-- with the read-word clear (Clifford) CLOSED (`comRVec_measANDWordClearPhys`) and the `flagComparePhaseU`
-- Cuccaro comparator CLOSED (`uRVec_flagComparePhaseU`, T = 14·countToffoli(marshal), NOT zeroed); the
-- two `gidneyAdderMeasuredPhys` measured-adder-core terms are LEFT SYMBOLIC (the measured-adder wall).
-- Native `comRVec`/`uRVec` only, no `EGate.tcount`.
import FormalRV.Shor.Resource.PhysAdderDecomp
-- FIRST DOWN-PAYMENT on the per-stage WELL-TYPEDNESS (reviewer task 4): closes the OUTER routing/shift
-- layer of `BaseComWellTyped (cainxuGidneyRoutedStageAtPhys …)`, reducing it to the SINGLE remaining
-- obligation `BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys …)` (the DEEP base multiplier — the
-- SAME ≈2–5 day bottleneck as the per-stage resource sum, explicitly NOT closed).  Reusable framework
-- lemmas `wellTyped_shiftUCom` / `baseComWellTyped_shiftCom` (the shiftCom well-typedness the framework
-- lacked).
import FormalRV.Shor.Resource.PhysStageWellTyped
-- Reusable controlled measured Gidney keystone (toward a controlled measured-QPE stage).
import FormalRV.Shor.GidneyCheapControlledModMul
-- The first real CONTROLLED windowed mod-N step `cGcStep` (lookup→source ; controlled keystone ;
-- Bennett second read) with true/false basis step laws + honest 2-lookup Toffoli count.
import FormalRV.Shor.GidneyControlledStep
-- The one-step coherence reduction for `cGcStep = lookup ; controlled-adder ; lookup`: its
-- PhasePerfectPreserving reduces to a PhasePerfectPreserving obligation for the controlled measured
-- Gidney ADDER ALONE, but ONLY UNDER lookup-wire branch-agreement hypotheses (h_ctrl/h_aIdx/h_cIdx on
-- gcCtrl/gcAIdxAt/gcCAnc).  Those hold for a local-control-only difference; they would FAIL for any pair
-- carrying different work/ADDRESS values (where the lookup is provably NOT MeasCompatible and needs the
-- phase-perfect route instead).  Whether the actual QPE prefix supplies such address-differing pairs is
-- an OPEN structural bridge (not yet formalized).  So this is a genuine LOCAL reduction, NOT a proof
-- that the lookup coherence is closed for full Shor.
import FormalRV.Shor.GidneyControlledStepCoherence
-- The PHYSICAL Babbush lookup instantiated at the concrete controlled-step layout: `cGcStepLookupPhys`
-- (= `unaryQROMPosPhys` at the cGcStep maps) + `cGcStepLookupPhys_outer_on_clean` (preserves off-diagonal
-- outer products on clean gcCAnc, NO gcAIdxAt/address agreement).  Plus `cGcStepPhysWithAdder` (lookupPhys
-- ; abstract adderPhys ; lookupPhys) whose coherence reduces to ONE hypothesis about the physical adder
-- channel on the post-first-lookup branches — both lookups discharged (no MeasCompatible, no EGate.toCom
-- of the adder assumed phase-perfect).
import FormalRV.Shor.GidneyControlledStepPhys
-- Reusable Fredkin (CSWAP) controlled-swap cascade (generic; supports the controlled in-place mul).
import FormalRV.Shor.ControlledSwap
-- Dependency-free leaf: the controlled ancilla-width constant `cGcAnc` (so lightweight consumers name
-- the width without the heavy controlled multiplier chain / its transitive Audit dep).
import FormalRV.Shor.GidneyControlledAncWidth
-- The controlled IN-PLACE multiplier `cGcMulInPlace` (cGcMul ; CONTROLLED Fredkin swap ; cGcMul) —
-- control-true x↦(a·x)%N, control-false invariant-preserved — the in-place analogue of gcMulInPlace.
import FormalRV.Shor.GidneyControlledInPlace
-- The reusable controlled ENCODED local multiplier `cGcMulEncodeGateControlledLocal`
-- (gcEncodeIn ; cGcMulInPlace ; gcEncodeOut): the encode-in→CGCInv bridge, a frame tower, and the
-- controlled encode ROUND-TRIP value (control-1 x↦(a·x)%N / control-0 EXACT encoded identity).
import FormalRV.Shor.GidneyControlledEncode
-- Reusable measured-EGate constant-offset relabel `shiftEGate` (transport / frame / wellTyped / count).
import FormalRV.Shor.EGateShift
-- The REAL routed QPE-controlled measured stage `routedStageAt` (a genuine EGate):
-- CNOT(j, m+cGcLocalCtrl) ; shift m (controlled encoded multiplier) ; CNOT(j, m+cGcLocalCtrl) —
-- routes an external QPE phase qubit j into the local control (basis laws j=1↦multiply / j=0↦identity,
-- QPE register preserved). Also the reusable measured-EGate shift `shiftEGate`.
import FormalRV.Shor.GidneyRoutedStage
-- The GENERIC padded reversible ModMul family (Audit-free): `windowedModNEncodeGate` verified at ANY
-- ancilla width `≥ 2w+2bits+3` — shared by the gcMul (`gcRevEncode`) and controlled (`cGcRevEncode`) paths.
import FormalRV.Shor.WindowedPaddedRevFamily
-- The verified reversible ModMul family at the CONTROLLED ancilla width `cGcAnc` (the generic padding
-- instantiated at cGcAnc) — supplies the arithmetic-derived ModMulImpl for a cGcAnc-width measured-QPE
-- transport (no free oracle).
import FormalRV.Shor.GidneyControlledRevFamily
-- The two ripple-adder-lineage modular multipliers as instances of the
-- canonical `EncodeRoundTripModMul` multiplier interface.
import FormalRV.Shor.MultiplierInstances
import FormalRV.Shor.Resource.ModExpToffoliCount
import FormalRV.Shor.PPM.PPMShorMaster
import FormalRV.Shor.PPM.ShorLPAllocation
import FormalRV.QPE.PhaseKickback
import FormalRV.Shor.PostQFT
import FormalRV.Shor.OrderFinding.ProbabilityTransfer
import FormalRV.QPE.QPE
import FormalRV.QPE.QPEAmplitude
import FormalRV.Shor.MainAlgorithm
import FormalRV.Shor.OrderFinding.SuccessSensitivity
import FormalRV.Shor.OrderFinding.TotientLowerBound
import FormalRV.Shor.VerifiedShor
-- Windowed arithmetic gadgets relocated to FormalRV.Arithmetic.Windowed (2026-06-09);
-- the Shor-specific windowed glue stays here.
import FormalRV.Shor.WindowedCapstone
import FormalRV.Shor.WindowedComposed
import FormalRV.Shor.WindowedComposedCost
import FormalRV.Shor.WindowedEndToEnd
import FormalRV.Shor.WindowedPPM
import FormalRV.Shor.WindowedShorConnection
import FormalRV.Shor.WindowedTimeCost
import FormalRV.Shor.PPM.ShorPPMEndToEnd
import FormalRV.Shor.PPM.ShorPPMUnitaryReduction
import FormalRV.Shor.PPM.ShorModMulPPMFactoryE2E
import FormalRV.Shor.WindowedShorPPMFactoryE2E
import FormalRV.Shor.PPM.TeleportCCXGrounded
import FormalRV.Shor.Resource.ShorCriticalPathFloor
import FormalRV.Shor.Resource.ShorFullMachineRequirement
-- THE WELD: the in-place QROM-lookup windowed mod-N multiplier as an
-- `EncodeRoundTripModMul` instance + its Shor success bound.
import FormalRV.Shor.WindowedModNShor

/-!
# FormalRV.Shor

The main result: Shor order-finding success probability (see `Shor/Main.lean`), QPE, phase kickback, inverse-QFT.

This umbrella imports every module under `Shor/`.
-/
