# Gidney2025Fixed · Semantic proofs

[Back to the study](../README.md)

Build them with `lake build FormalRV.Targets.Gidney2025Fixed`. The construction reuses
Gidney2025's proofs: the program text is Gidney2025's, so every theorem about the parsed artifact
holds for it. What is new is the event a run is judged by, the parameter point and its witness, and
the rates.

## Compilation

- [`ArtifactIsG25`](Compilation/ArtifactIsG25.lean): the parsed `Gidney2025Fixed.prog` and
  `Gidney2025Fixed.qppm` (gadgets, program, printed row and its definitions, noise block) are
  Gidney2025's, by `rfl` on the files; with it Gidney2025's `artifact_is_the_compilation`.
- [`StochasticSuccess`](Compilation/StochasticSuccess.lean): the rates (`rate_hot_law`,
  `rate_cold_law`, `rate_L_law`), the System row's locations, `gf_budget` (`Λ ≤ 0.129`),
  `gf_value`, and **`success_at_point`**: a run recovers with probability at least `0.7796`.

## Validation (the `s = 1` point)

- [`PointTables`](Validation/PointTables.lean): the instance's scalars and its tables, an instance of
  the construction every point shares ([`Gidney2025/Semantic/Validation/PointContext`](../../Gidney2025/Semantic/Validation/PointContext.lean),
  also the paper point's), built from the witness `FormalRV/Shor/Witness/RSA2048ResidueL16`
  (50,064 primes, a multiple of the lane program's `K = 16`, with Lucas certificates, the discrete
  logarithms of every window product, the window products' coprimality with the prime product,
  `∏ p ≥ N^506` and `2^35·|∏ p bmod N| < N`). The lane program runs at the same instance: past the
  last prime's block, `Tanf` holds the lanes' tables, which this program does not read.
  Its last section instantiates the table laws the `requires` states (loops 1, 3 and 4, the
  transposed bit tables), proved for any point in
  [`BlockTableLaws`](../../Gidney2025/Semantic/Validation/BlockTableLaws.lean).
- [`PointRequires`](Validation/PointRequires.lean): `point_satisfies_parsed_requires`, every
  conjunct of the parsed top `requires`, the CRT law among them (`point_crtUnits`).
- [`PointSuccess`](Validation/PointSuccess.lean): the top row's fuel (`topFuel_ge_of`) and the
  recoverable margin `b = 0.887` (`rec_margin_of`) at any program values that set the instance as
  the point does (`instNames`), the recoverable mass under Assumption 2 (`point_rec_mass`), and
  `point_success_fault`: every realisation of the artifact with faults of budget `Λ` recovers with
  probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`.

## Shared modules this study added to Gidney2025's proofs

Gidney2025's success chain was written for its useful-pair event. It is now generic in the event
(the useful-pair theorems are its instances, unchanged in statement):

- `Shor/EkeraHastad/Normalization`: the Ekerå–Håstad distribution sums to one, and the recoverable
  set has mass at least `1 − ehTail` (`recoverable_mass_ge`).
- `Gidney2025/Semantic/Composition/Success`: `TopWordMass` (`progMassOn`), `TopAssumption2`
  (`Assumption2On`, `ReadoutGapOn`, `sqrt_progMassOn_ge_of_assumption2On`), `TopReadoutGap`
  (`readoutGapOn_of_top`), `TopRecover` (`recEv`, `RecMargin`, `progMassOn_recEv_ge`),
  `TopRecoverRow` (the row whose outcome is the recoverable test).
- `Gidney2025/Semantic/Compilation`: `TopSemantic`, `ArtifactMeetsSpec(CT)` (forms taking the
  outcome clause as a hypothesis), `RecoverSuccess` (`rec_success_fault`).

## Lanes (the `K = 16` prime-lane program, in progress)

The lane program runs Gidney2025's prime loop as `Lp = P/K` trips of `K` primes: a trip is the
window-major first loop of primes `k*Lp + t` on lane `k`'s own registers, then each lane's five later
calls (`gRestL`); a tail clears every lane but the last. These modules prove its prime loop on the
lanes' master family from geometry, table and call-context hypotheses, `gPrimesL`'s parsed spec row
at that loop's command, the approximate modexp's row, the parsed calls' lowerings and the top: the
lane program meets Gidney2025's top row, with the recoverable outcome column. Each lane's five later
calls are a gadget of their own (`gRestLane`), so each lane's records sit at its own record base.

- [`Lanes/LaneLabels`](Lanes/LaneLabels.lean): the lanes' window labels and master label `mlab`;
  `mlab_view`, `mlab_move`.
- [`Lanes/LaneCores`](Lanes/LaneCores.lean): one window's lane cores (`lane_step`, `lane_cores`).
- [`Lanes/LaneWindow`](Lanes/LaneWindow.lean): one window with its buffer copy and fan-out
  (`lane_window`), and a trip's first loop (`lane_trip`).
- [`Lanes/LaneRestLab`](Lanes/LaneRestLab.lean): the lane rest valuation `vr k t`, the spectator
  word `spE`, and the one-prime labels against the master label (`oneLab_mlab`, `rIn_mlab`,
  `rOut_mlab`).
- [`Lanes/LaneRest`](Lanes/LaneRest.lean): one lane's rest (`lane_rest`) and a trip's `K` rests
  (`lane_rests`), the call contexts built as Gidney2025's unit builds them (`restCtxOf`), records
  forgotten as each prime's band (`brInv_widen`).
- [`Lanes/LaneTrips`](Lanes/LaneTrips.lean): a trip's first loop as a stage (`trip_stage`) and the
  hand-over from one trip's lane system to the next (`mlab_next`).
- [`Lanes/LaneValues`](Lanes/LaneValues.lean): the dlog words the first loop leaves, from serial,
  first-trip and tail tables (`dl_serial`, `dl_first`, `dl_tail`).
- [`Lanes/LanePrimes`](Lanes/LanePrimes.lean): a trip (`trip_step`), the trips (`lane_trips_inv`)
  and the prime loop with its tail (`lane_primes`).
- [`Lanes/LaneLayout`](Lanes/LaneLayout.lean), [`Lanes/LaneConcrete`](Lanes/LaneConcrete.lean): the
  lane program's layout at a valuation meeting the lane facts (`LaneFacts`): every lane's one-prime
  facts (`vr_num`), every trip's and the tail's geometry (`trip_geo`, `tail_geo`, `trip_buf`,
  `tail_buf`, `trip_rest`), and **`prime_loop`**, the prime loop from the tables and the rests'
  contexts.
- [`Lanes/LaneRow`](Lanes/LaneRow.lean), [`Lanes/LaneRowLab`](Lanes/LaneRowLab.lean),
  [`Lanes/LaneRowBasis`](Lanes/LaneRowBasis.lean): `gPrimesL`'s writers (`pInL`, `pOutL`), the row
  label `labL` against the first trip's and the tail's master labels (`labL_in`, `labL_out`), and the
  writers at a member (`in_basisL`, `out_basisL`).
- [`Lanes/LaneSums`](Lanes/LaneSums.lean): after the trips the accumulator holds Gidney2025's
  residue prefix over all `P` primes (`eIn_pre`), the last lane holds `dlogAfter(P, y)`
  (`x0Out_last`), so the tail's master label is the `ensures` label (`out_lab`).
- [`Lanes/LaneReq`](Lanes/LaneReq.lean), [`Lanes/LaneReq2`](Lanes/LaneReq2.lean),
  [`Lanes/LaneTabs`](Lanes/LaneTabs.lean): `gPrimesL`'s parsed row `prowL`; its `requires` gives the
  lane facts (`lane_facts`), each lane's one-prime requirement at its rest valuation (`lane_req`), and
  the lanes' extra loop-1 tables (`tab_first`, `tab_tail`, `tab_zero`).
- [`Lanes/LaneRowBlock`](Lanes/LaneRowBlock.lean): **`p_rowL`**, the parsed `gPrimesL` row at the
  lane prime loop's command (the rests' contexts `laneCs`, the forgotten records `B_restL`).
- [`Lanes/LaneEnv`](Lanes/LaneEnv.lean): the lane program's gadget table `lGadgets`; the 49
  Gidney2025 gadgets it uses are Gidney2025's, recursively (`lane_g25_environment`), so their
  lowerings carry over (`lane_g25_elab`).
- [`Lanes/LaneL1Lower`](Lanes/LaneL1Lower.lean), [`Lanes/LaneWinLower`](Lanes/LaneWinLower.lean),
  [`Lanes/LaneRestLower`](Lanes/LaneRestLower.lean), [`Lanes/LanePrimesLower`](Lanes/LanePrimesLower.lean):
  the parsed calls `gL1Core(...)` (`l1_call_lower`, Gidney2025's window core), `gWin(...)`
  (`win_call_lower`, the lanes' trip command), `gRestL(t, cb)` (`rest_call_lower`, `gRestLane` on
  every lane: its five later calls) and `gPrimesL(cb)` (`primes_call_lower`) lowered; the lowering
  evaluates as the lane prime loop (`primesCmdR_eval`).
- [`Lanes/LanePrimesRow`](Lanes/LanePrimesRow.lean): **`primes_call_rowL`**, the parsed call
  `gPrimesL(cb)` lowers to a command at which its parsed row holds (Gidney2025's
  `primes_call_row` for the lanes).
- [`Lanes/LaneApproxReq`](Lanes/LaneApproxReq.lean), [`Lanes/LaneApproxReq2`](Lanes/LaneApproxReq2.lean):
  `gApproxModexpL`'s parsed row `arowL` (Gidney2025's `gApproxModexp` row with the lanes' registers
  clean); its `requires` gives `gPrimesL`'s (`a_prowL`), the tail's (`a_trowL`) and the layout
  (`a_factsL`).
- [`Lanes/LaneApproxLab`](Lanes/LaneApproxLab.lean), [`Lanes/LaneApproxBasis`](Lanes/LaneApproxBasis.lean),
  [`Lanes/LaneApproxScatter`](Lanes/LaneApproxScatter.lean), [`Lanes/LaneApproxBridge`](Lanes/LaneApproxBridge.lean):
  the row's labels with the lanes' registers clean (`labAL_eq`), its writers at a member, the mask
  (`scatter_stepL`), and the bridge from the row's label to the lanes' (`labA_labL`).
- [`Lanes/LaneApproxRun`](Lanes/LaneApproxRun.lean), [`Lanes/LaneApproxRow`](Lanes/LaneApproxRow.lean),
  [`Lanes/LaneApproxLower`](Lanes/LaneApproxLower.lean): the mask, the lane prime loop and the tail
  composed (`approx_runL`), the row at that command (`a_rowL`), and the parsed call
  `gApproxModexpL(cb)` lowered to it (**`approx_call_rowL`**).
- [`Lanes/LaneTopStart`](Lanes/LaneTopStart.lean): after the Hadamards and `gApproxModexpL`, the state
  is Gidney2025's start invariant (`start_invL`).
- [`Lanes/LaneTopReq`](Lanes/LaneTopReq.lean), [`Lanes/LaneTop`](Lanes/LaneTop.lean): the lane top row
  `trowL` (binders, `assumes`, `ensures`, `outcomes` Gidney2025's); its `requires` gives Gidney2025's top
  `requires` (`top_req_ofL`) and `gApproxModexpL`'s at its call (`top_req_approxL`). The parsed lane
  program is Gidney2025's top program with `gApproxModexpL` (`lProgC_eq`), lowers to Gidney2025's top
  command around the lane approximate modexp (`top_lowerL`), and meets Gidney2025's top row with any
  `outcomes` column (**`top_semanticL`**), the recoverable column as the bound on the record
  distribution (**`rec_top_outcomes_iffL`**).

### The lane artifact and the lane point

- [`Compilation/LaneArtifact`](Compilation/LaneArtifact.lean): `Gidney2025FixedLanes.qppm`
  (`prepare_mapped_qppm --accx-open`) is the pass chain's compilation of `Gidney2025FixedLanes.prog`,
  with its library well formed and shift-free (`lane_pins`, kernel-checked), and its instantiation has
  `gradBits` synthesis requests (`lane_requests`).
- [`Compilation/LaneSuccess`](Compilation/LaneSuccess.lean): **`lane_rec_success_fault`**, Gidney2025's
  success chain at the lane artifact under the lane program's parsed `requires`: every realisation with
  stochastic faults of budget `Λ` recovers with probability at least `exp(−Λ)·(b − 2·10⁻⁹·gradBits)`,
  under Assumption 2 for the recoverable event and the margin of `b`.
- [`Validation/LanePointTables`](Validation/LanePointTables.lean): the lane point, Gidney2025Fixed's
  instance (`PointTables`, `P = 50064 = 16·3129`) with the lanes' layout (`top = 8164`): its
  context `pctxL` agrees with the `s = 1` point's off the layout's names (`ag_pctxL`, from
  `PointContext.ag_pointCtx`), and the lanes' table laws hold there (`cLF_holds`, `cLT_holds`,
  `cLZ_holds`: the first-trip tables, the tail tables and the last lane's zero table).
- [`Validation/LanePointRequires`](Validation/LanePointRequires.lean): every one of the 78 conjuncts
  of the lane program's parsed `requires` (`lane_point_satisfies_requires`): the conjuncts it takes
  from Gidney2025's top `requires` that read no layout name (the tables, the residue system, the
  Ekerå–Håstad instance) carry over from `point_satisfies_parsed_requires` (`serial_at`), the layout
  conjuncts are the lane point's arithmetic, and the lanes' record top and tables are proved here.
- [`Validation/LanePointSuccess`](Validation/LanePointSuccess.lean): the lane point sets the instance
  as the `s = 1` point does (`uL_inst`), so the top row's fuel and the margin `b = 0.887` are
  `PointSuccess`'s; the recoverable mass (`lane_rec_mass`) and **`lane_point_success_fault`**.

Gidney2025's modules gained: `Loops/Loop1/Coherent/HoareLoop1CohCore` (`window_core`, the window
step with its frame bound and forgotten records general), `Primes/Coherent/Body/OnePrimeRestChain`
(`rest_chain`) and `Primes/Coherent/Body/OnePrimeRestPair` (`rest_pair`, `rest_stage`, `restRecs_oR`). The top chain reads the approximate modexp only through its start invariant
(`TopChain3.StartInv`), so its theorems are stated at any approximate modexp with it
(`chain_inv_of`, `branch_trace_of`, `top_rails_of`, `rec_top_outcome_iff_of`, `top_state_of`,
`top_ensures_of`, `rec_top_outcomes_iff_of`, `top_semantic_of_outcomes_at`), the top lowering at any
gadget table agreeing on the other statements (`TopLower2.top_lower_in`), and the artifact transport at
any artifact with its pins (`ArtifactMeansSource.ArtifactPins`, `source_semantic_in`,
`artifact_meets_row_in`, `artifact_meets_row_ct_in`, `rec_success_fault_in`,
`PrintedSpec.requests_of_countE`); Gidney2025's statements are their instances, unchanged.
