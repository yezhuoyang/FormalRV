/-
  FormalRV.Audit.CainXu2026.Resource.Status — §10: **WHAT REMAINS, AND WHY — THE COLUMN-BY-COLUMN
  LEDGER**, and the `#print axioms` block for the whole lane.

  ⚠ THE COUNTS IN A STATUS PARAGRAPH ROT FASTER THAN THE PROOFS THEY DESCRIBE.  This section is
  kept as written rather than silently refreshed; where a count has been superseded the newer one
  says so explicitly.  `scripts/` and `FormalRV/Audit/RESOURCE_LEDGER.md` are the measured
  ledgers — this is the narrative one.

  Split out of `CainXu2026/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.CainXu2026.Resource.Program

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- ⚠ `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `FormalRV.Examples.MeasAdder.Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §10 ⚠ WHAT REMAINS, AND WHY — THE COLUMN-BY-COLUMN LEDGER

**PROVED (33 of 33) — but the last one AT ONE POINT, see the ⚠ below.**

`qclaInitG`, `qclaInitP`, `hadamards` (§6); `qclaSumOut`, `qclaSumIn`,
`qclaNotB`, `qclaMask` (§7); `cuccaroMAJ`, `cuccaroUMA`, `qclaFanout` (§9); `cxExpMeasure` (§11);
`relocAdder` (§12); `cPrepConst`, `cPrepMasked` (§13); `qclaFanoutInv` (§14); `qclaCarry`,
`qclaCarryInv` (§15); `qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`
(§16); `qclaInPlace`, `qclaInPlaceStd`, `qclaPieceAdd`, `qclaPieceAddC`, `qclaCtrlInPlace`,
`qclaCtrlInPlaceStd` (§17); **`qclaRunwayAdd`, `qclaRunwayAddC` (§18); `mulInPlaceConst`,
`mulFromLowConst`, `cosetPrepFromZero` (§19)**.  Every one is WELDED: the
subject is `elabAt cxGadgets` of the gadget's own CALL at polymorphic fuel, and the obligation is the
artifact's own `resource` line read off disk by `qparmspec_def`.

**⚠⚠⚠ AND THIS PASS DID NOT ONLY ADD A COLUMN — IT RE-CLOSED §19 AND §21.**  `00143407` narrowed
`cosetPrepFromZero`'s first multiply-accumulate loop and `cc420f0f` (§21) was written on TOP of a
STALE `ProgramProof` olean, so seven `rfl` pins in this file were about a `.prog` that no longer
exists: `cosetPrepFromZero_defines`, `toffCosetPrep_lookup`, `cliffCosetPrep_lookup`,
`cosetPrepFromZero_resource_is_the_parse`, `cosetPrepFromZero_at_twenty_peels_reads_the_vector`,
`cainxu2026_program_prices_at_forty_peels` and `cainxu2026_resource_is_the_parse`.  The FILE WAS
RED, not green-and-hollow, and every one of the seven has been re-measured against the artifact on
disk.  ★ `a-prog-edit-does-not-invalidate-the-olean` is the memory hook, and this is its third
instance: **a `.prog` edit does not rebuild the module that parses it**, so §21's numbers replayed
for hours against a parse that had been superseded.  The numbers that moved:
`toffCosetPrep(b) = 4b² + 2b` → `toffCosetPrep(b, cmm) = 2b(cmm + b + 1)`;
`cosetPrepFromZero` at `(3,2)` `42 → 36` Toffoli and `115 → 101` Clifford; the whole program
`910/130/349` → `826/118/321`.

**`cainxu2026` (§21) — CLOSED AT ONE POINT.**  `cainxu2026_R_count_parsed_holds` is the weld:
`Circ.cost? cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC)` returns a vector and the
artifact's own five-key `resource` block reads to it.  ⚠⚠ THREE THINGS MUST BE READ WITH IT:

1. **It is NOT `∀`-quantified in the program's parameters.**  The other 31 are, in their gadget's
   own arguments.  This one is at `bits = 3, cm = 2, N = Ninv = 3, gSep = 4, pieceLen = 5,
   lgPiece = 2, wExp = wMul = W = numMults = numWinMul = 1, tSize = 2, nA = 1` only, because
   `Circ.cost?` is `none` until every `.call` is peeled and peeling them SYMBOLICALLY is exactly
   §20's fourteen missing pricing lemmas.  Those fourteen are still missing.
2. **The SPEC half IS general** — `cainxu2026_R_count_at` holds at any `Ctx` binding the fourteen
   names, at ARBITRARY lookup tables `T`/`Tbar`, under five side conditions all implied by the
   program's own `requires`.  §20's warning that the numbers were taken at a DEGENERATE `aenv = []`
   is therefore discharged on the spec side and only on the spec side;
   `cxTopCost_sees_the_table` shows the Clifford column really does move with the data (`321` at
   `T ≡ 0`, `329` at `T ≡ 1`).
3. **⚠⚠⚠ THE POINT IS NOT ADMISSIBLE — §21j SHOWED THE COLUMN WAS *REFUTED* WHERE IT IS, AND §21k
   RE-WELDS IT WHERE IT IS NOT.**
   `cainxu2026_point_violates_its_own_requires` proves three conjuncts FALSE there; §21j finds
   **two more** (`1 < ehFactorLow(ehD, N)`, which forces `N` to be an odd COMPOSITE, and
   `cxLayout`'s `addrZone + numWinMul·zoneStride ≤ accBase`, which reads `208 ≤ 100`).  At the
   first ADMISSIBLE point — `bits=4, N=Ninv=9, gSep=pieceLen=4, wExp=1, wMul=2, numMults=3,
   numWinMul=2, nA=3` — the whole program STILL PRICES by `rfl` (so the old "out of reach"
   verdict is retracted) and the line and the circuit **DISAGREED**, when §21j was written, on
   three of the five constrained keys: `t` `2302` vs `2300`, `clifford` `1365` vs `1389`, `rot`
   `9` vs `2`.  A one-parameter sweep separated that into TWO orthogonal defects — the readout
   ladder on the `nA` axis (zero at `nA = 1`, `+7` rot at `nA = 3`) and the lookup-addition chain
   on the `wMul` axis (zero at `wMul = 1`, `−8` clifford per window at `wMul = 2`).  §21h's
   agreement was therefore an ARTIFACT of a point where BOTH defects vanish.

   ✅ **BOTH DEFECTS WERE ON THE LINE, AND BOTH ARE NOW FIXED IN `80_CainXu2026.prog`.**  The
   readout half was a per-trip PRICE error (`3` where `crzCost` charges `2`, plus the `d = 1` site
   billed under `rot` as well as `t`); the chain half was **the CZ, for the third time in this
   campaign** — `crzCost 0 = { cliff := 3 }` charged as one in `cliffPPRelease` and in
   `cliffUnlookup`'s `czUnlookup` term.  ⚠ The second of those is LATENT at `Tbar ≡ 0` and had to be
   exercised on purpose (`cliffUnlookup_charges_three_per_CZ`).  The column now HOLDS on all five
   keys at the admissible point, and §21k ships
   `cainxu2026_column_is_satisfiable` — the anti-vacuity certificate this row never had, with every
   `requires` conjunct evaluated numerically and a NONZERO cost including `rot = 2`.
   ⇒ **the whole-program row is REACHED and CLOSED AT AN ADMISSIBLE POINT**; the residue is again
   exactly §20's fourteen symbolic pricing lemmas.
   ⚠⚠ §20's diagnosis that `ladderLen`'s `//`-valued trip count was the hazard is RETRACTED — see
   `ladderLen_was_never_the_hazard`.  The stale text below is kept only so the older retraction is
   legible:
   "Making the point admissible forces `wMul ≥ 5`, hence a `2^6`-address QROM, hence out of reach
   of `rfl`.  ⇒ **The honest verdict is that the whole-program row is REACHED, not FINISHED.**

★ THE THREE NEW SHAPES, so the next agent knows what is already walked:
* §11 `cxExpMeasure` — a MEASURING cell (`measure ⨾ cif (CX ⨾ X)`), and the first context bound to
  the gadget's own parameters (`numMults`, `wExp`) rather than to `n`.
* §12 `relocAdder` — the first `⨾` of two gadget CALLS (`Grover.cost_seq`), the first `ite` cell
  whose two arms are DIFFERENT circuits with the same cost (`Core.Ledger.elab_ite_any`), and the
  first obligation written in `define`s (`toffRelocAdder(n)`, through `QParamEval.evalF_app_any`).
* §13 `cPrepConst` / `cPrepMasked` — the first DATA-DEPENDENT columns: the cell's cost is a bit of
  a compile-time constant, so this is the file's first consumer of
  `Grover.cost_call_forRange_sum`, and the parsed line is `popCount(cst, n)` — two `define`s deep.

**BLOCKED — and the blockers are NAMED, none of them is effort:**

1. ✅ `qclaFanoutInv` — **CLOSED, §14.**  Both blockers this list named were real and both are
   discharged: the varying cell by `Grover.cost_call_forRange_sum`'s machinery, the descending
   unroller by `Grover.cost_unrollDown_sum` — BUILT for it, in `Grover.lean` §13.2a′ next to the
   ascending rule and NOT in this audit file.
2. ✅ `qclaCarry` / `qclaCarryInv` — **CLOSED, §15.**  Both blockers this list named were real and
   both are discharged.  The weight identity `Σ_{i≥1} ⌊n/2^i⌋ = n − w(n)` (`log-adder.tex:137-138`,
   eq. `wn-eqn`) was NOT in fact absent — `BasisRail` §8b′ already had it — but two things it needs
   to reach a `.prog` line WERE: the bridge from the corpus `popCount(n, n)` (the only popcount the
   grammar can express) to `binWeight`, and the three ROUND sums in the shapes the loops actually
   produce.  Both are now `BasisRail` §8b″, where they belong, and NOT in this audit file.
   ⚠ The `ilog2` half needed nothing new: `QParamEval.evalF_ilog2_any` plus the gadget's own
   `requires 2^lg ≤ n < 2·2^lg` pins `⌊log n⌋ = lg`.
   ★ THE SECOND BLOCKER — a three-deep nest with a trip count varying in the OUTER index — needed no
   new rule either: `Grover.cost_call_forRange_sum` applies at a cell that is itself a CALL whose
   loop rule is already discharged.  What it needed was to be WRITTEN, which §15c/§15d do.

2b. ✅ `qclaCompute` / `qclaComputeInv` / `qclaOutOfPlace` / `qclaOutOfPlaceStd` — **CLOSED, §16.**

2c. ✅ `qclaInPlace` / `qclaInPlaceStd` / `qclaPieceAdd` / `qclaPieceAddC` / `qclaCtrlInPlace` /
   `qclaCtrlInPlaceStd` — **CLOSED, §17**, including the `lgM1` side condition the earlier note in
   this list called "a real side condition with two cases".  It was, and both cases are discharged.

2d. ✅ `qclaRunwayAdd` / `qclaRunwayAddC` — **CLOSED, §18.**  The predicted work was right in shape
   and smaller than predicted in size: both are a `for` over `pieceCount(bits, gSep)` trips of a
   CONSTANT cell, so `Grover.cost_call_forRange_const` at a cell that is itself a CALL WITH A
   PROVED COST LEMMA does the whole circuit half.  The `define` chain (i) was
   `toffRunwayQ`/`cliffRunwayQ` only — `ipToff`/`ipCliffD` were already §17e's, needing only to be
   GENERALISED from `.var "n"` to an arbitrary argument (`ipToff_value_at`), because the runway line
   calls them at `plen`.
   ★ AND THE `costN?_env_congr` WARNING DID NOT BITE.  `CostCallLoop.lean` bills that lemma as "the
   hole under every loop whose cell is a call"; it is — for a `<g>_cost` lemma stated with ONE
   environment in both positions.  **Every `*_elab_cost` in THIS file takes `(eenv lenv : VarEnv)`
   separately**, so `hcell` instantiates verbatim.  ⚠ A consolidation that collapses `eenv`/`lenv`
   into one would BREAK §18; that asymmetry is load-bearing and must not be "simplified".

2f. ✅ `mulInPlaceConst` / `cosetPrepFromZero` — **CLOSED, §19**, and item 3's diagnosis below was
   right about the shape and wrong about the rule.  It said they were "blocked on `ResourceSumOver`
   at a per-trip context" and named `SpecCost.unrollAscSum` / `resourceSumOver_of_sum_line` as what
   to consume.  **NEITHER WAS NEEDED.**  `Grover.cost_call_forRange_sum` prices the loop and
   `QParamEval.evalF_sum_nat` evaluates the line's `Σ`; what was actually missing was that the two
   sums be shown to have the SAME SUMMAND, which is `evalF_mod_nat` applied pointwise at
   `(cst·2^i) mod 2^bits` (§19d).  ⚠ RETRACTED: the "blocked on a per-trip `ResourceSumOver`"
   reading in item 3.

2e. ⚠ ON THE COLUMNS A PREVIOUS LANE FLAGGED AS DIVERGENT (`qclaInPlace`'s Toffoli column,
   `qclaOutOfPlace`'s and `qclaInPlace`'s flat Clifford gaps): the `.prog` records that THE CIRCUIT
   MOVED and the lines did not — `qclaInPlace` is now `mod-2n-sec`'s own ten steps and
   `qclaOutOfPlace`'s two `qclaInitP` calls now run `1 ≤ i < n`.  Those gaps are recorded as CLOSED
   on the circuit rail at every `n = 3..64`; this file has not yet re-measured them symbolically.
   ★ `qclaCtrlInPlace` remains OURS WITH NO PAPER ANCHOR — `extensions-sec` builds no controlled
   adder — and its line is labelled as ours in the `.prog`.
3. `mulInPlaceConst`, `cosetPrepFromZero` and the PROGRAM column `cainxu2026` — composites over
   `Σ`-shaped lines (`cliffMulAccConst`, `cliffLaChain`, `czUnlookup`, …) whose SUMMAND is itself a
   `define` call over a constant that CHANGES with the index (`(cst*2^i)%2^b`).  ⚠ These are NOT
   blocked on the loop rule any more — §13 spends `Grover.cost_call_forRange_sum` and
   `QParamEval.evalF_sum_nat` on exactly that shape — they are blocked on `relocAdder` being
   reachable at a MOVING constant, i.e. on `ResourceSumOver` at a per-trip context.
   `SpecCost.unrollAscSum` (`QParamCompose.lean` §3) is the rule; `Corpus/Rail.lean`'s
   `resourceSumOver_of_sum_line` is the side condition.  Both exist; consuming them is a lane.
4. The nine carry-tree internals (`qclaPLevel`/`GLevel`/`CLevel` and the six round families) ship with
   **NO `spec` by design** (`ProgramProof.lean` header) — they have no column to prove and are OUT OF
   SCOPE rather than blocked.  Do not invent specs for them.

⚠ AND ACROSS ALL FIFTEEN PROVED COLUMNS, `depth` / `toffdepth` / `width` / `ops` / `qubits` REMAIN
UNPROVED: `specCostOK` reads them as `True`.  `depth` has a checker (`specLayeringOK`,
`FormalRV.Examples.MeasAdder.Parsed.ma_R_depth_parsed_holds` is the worked example); the other four have none today. -/

#print axioms qclaInitG_defines
#print axioms qclaInitP_defines
#print axioms hadamards_defines
#print axioms qclaInitG_elab_cost
#print axioms qclaInitP_elab_cost
#print axioms hadamards_elab_cost
#print axioms qclaInitG_R_count_parsed_holds
#print axioms qclaInitP_R_count_parsed_holds
#print axioms hadamards_R_count_parsed_holds
#print axioms qclaInitG_column_is_satisfiable
#print axioms qclaInitP_column_is_satisfiable
#print axioms hadamards_column_is_satisfiable
#print axioms qclaInitG_unelaborated_call_refuses_to_price
#print axioms qclaInitP_unelaborated_call_refuses_to_price
#print axioms hadamards_unelaborated_call_refuses_to_price
#print axioms qclaInitG_prices_at_two_peels_with_symbolic_wires
#print axioms qclaSumOut_R_count_parsed_holds
#print axioms qclaSumIn_R_count_parsed_holds
#print axioms qclaNotB_R_count_parsed_holds
#print axioms qclaMask_R_count_parsed_holds
#print axioms qclaSumOut_column_is_satisfiable
#print axioms qclaSumIn_column_is_satisfiable
#print axioms qclaNotB_column_is_satisfiable
#print axioms qclaMask_column_is_satisfiable
#print axioms cuccaroMAJ_defines
#print axioms cuccaroUMA_defines
#print axioms qclaFanout_defines
#print axioms cuccaroMAJ_R_count_parsed_holds
#print axioms cuccaroUMA_R_count_parsed_holds
#print axioms qclaFanout_R_count_parsed_holds
#print axioms cuccaroMAJ_column_is_satisfiable
#print axioms cuccaroUMA_column_is_satisfiable
#print axioms qclaFanout_column_is_satisfiable
#print axioms qclaFanout_at_zero_costs_one_not_zero
#print axioms qclaFanout_unelaborated_call_refuses_to_price
#print axioms cxExpMeasure_defines
#print axioms cxExpMeasure_elab_cost
#print axioms cxExpMeasure_R_count_parsed
#print axioms cxExpMeasure_R_count_parsed_holds
#print axioms cxExpMeasure_column_is_satisfiable
#print axioms cxExpMeasure_unelaborated_call_refuses_to_price
#print axioms relocAdder_defines
#print axioms toffRelocAdder_value
#print axioms cliffRelocAdder_value
#print axioms relocMajChain_elab_cost
#print axioms relocUmaChainRev_elab_cost
#print axioms relocAdder_elab_cost
#print axioms relocAdder_R_count_parsed
#print axioms relocAdder_R_count_parsed_holds
#print axioms relocAdder_column_is_satisfiable
#print axioms toffRelocAdder_at_empty_defenv_reads_zero
#print axioms popCount_app_value
#print axioms cPrepConst_defines
#print axioms cPrepMasked_defines
#print axioms cPrepConst_elab_cost
#print axioms cPrepMasked_elab_cost
#print axioms cPrepConst_R_count_parsed
#print axioms cPrepMasked_R_count_parsed
#print axioms cPrepConst_R_count_parsed_holds
#print axioms cPrepMasked_R_count_parsed_holds
#print axioms cPrepConst_column_is_satisfiable
#print axioms cPrepMasked_column_is_satisfiable
#print axioms cPrepConst_at_two_peels_reads_five_not_three
#print axioms cPrepConst_at_four_peels_reads_three
#print axioms qclaFanoutInv_defines
#print axioms qclaFanoutInv_elab_cost
#print axioms qclaFanoutInv_R_count_parsed
#print axioms qclaFanoutInv_R_count_parsed_holds
#print axioms qclaFanoutInv_column_is_satisfiable
#print axioms qclaFanoutInv_at_three_peels_reads_one_not_five
#print axioms qclaFanoutInv_at_five_peels_reads_five
#print axioms qclaPLevel_defines
#print axioms qclaGLevel_defines
#print axioms qclaCLevel_defines
#print axioms qclaCarry_defines
#print axioms qclaCarryInv_defines
#print axioms qclaPLevel_elab_cost
#print axioms qclaGLevel_elab_cost
#print axioms qclaCLevel_elab_cost
#print axioms qclaPRounds_elab_cost
#print axioms qclaPRoundsInv_elab_cost
#print axioms qclaGRounds_elab_cost
#print axioms qclaGRoundsInv_elab_cost
#print axioms qclaCRounds_elab_cost
#print axioms qclaCRoundsInv_elab_cost
#print axioms qclaCarry_elab_cost
#print axioms qclaCarryInv_elab_cost
#print axioms wgt_value
#print axioms pToff_value
#print axioms gToff_value
#print axioms cToff_value
#print axioms carryToff_value
#print axioms qclaCarry_R_count_parsed
#print axioms qclaCarryInv_R_count_parsed
#print axioms qclaCarry_R_count_parsed_holds
#print axioms qclaCarryInv_R_count_parsed_holds
#print axioms qclaCarry_column_is_satisfiable
#print axioms qclaCarryInv_column_is_satisfiable
#print axioms qclaCarry_at_seven_peels_refuses
#print axioms qclaCarry_at_ten_peels_reads_seven_toffolis
#print axioms qclaCompute_defines
#print axioms qclaComputeInv_defines
#print axioms qclaOutOfPlace_defines
#print axioms qclaOutOfPlaceStd_defines
#print axioms qclaCompute_elab_cost
#print axioms qclaComputeInv_elab_cost
#print axioms qclaOutOfPlace_elab_cost
#print axioms qclaOutOfPlaceStd_elab_cost
#print axioms oopToff_value
#print axioms oopCliffD_value
#print axioms qclaCompute_R_count_parsed
#print axioms qclaComputeInv_R_count_parsed
#print axioms qclaOutOfPlace_R_count_parsed
#print axioms qclaOutOfPlaceStd_R_count_parsed
#print axioms qclaCompute_R_count_parsed_holds
#print axioms qclaComputeInv_R_count_parsed_holds
#print axioms qclaOutOfPlace_R_count_parsed_holds
#print axioms qclaOutOfPlaceStd_R_count_parsed_holds
#print axioms qclaCompute_column_is_satisfiable
#print axioms qclaOutOfPlace_column_is_satisfiable
#print axioms qclaOutOfPlaceStd_column_is_satisfiable
#print axioms qclaOutOfPlaceStd_at_sixteen_peels_reads_the_vector
#print axioms lgM1_bounds
#print axioms qclaInPlace_defines
#print axioms qclaCtrlInPlace_defines
#print axioms qclaInPlace_elab_cost
#print axioms qclaInPlaceStd_elab_cost
#print axioms qclaPieceAdd_elab_cost
#print axioms qclaPieceAddC_elab_cost
#print axioms qclaCtrlInPlace_elab_cost
#print axioms qclaCtrlInPlaceStd_elab_cost
#print axioms ipToff_value
#print axioms ipCliffD_value
#print axioms ctrlToff_value
#print axioms ctrlCliffD_value
#print axioms qclaInPlace_R_count_parsed_holds
#print axioms qclaInPlaceStd_R_count_parsed_holds
#print axioms qclaPieceAdd_R_count_parsed_holds
#print axioms qclaPieceAddC_R_count_parsed_holds
#print axioms qclaCtrlInPlace_R_count_parsed_holds
#print axioms qclaCtrlInPlaceStd_R_count_parsed_holds
#print axioms qclaInPlaceStd_column_is_satisfiable
#print axioms qclaCtrlInPlaceStd_column_is_satisfiable
#print axioms qclaInPlaceStd_at_twentytwo_peels_reads_the_vector
-- §18 — the runway adders
#print axioms qclaRunwayAdd_defines
#print axioms qclaRunwayAddC_defines
#print axioms qclaRunwayAdd_elab_cost
#print axioms qclaRunwayAddC_elab_cost
#print axioms pieceCount_value_at
#print axioms toffRunwayQ_at_ctx
#print axioms cliffRunwayQ_at_ctx
#print axioms runway_spec_half
#print axioms qclaRunwayAdd_R_count_parsed_holds
#print axioms qclaRunwayAddC_R_count_parsed_holds
#print axioms qclaRunwayAdd_column_is_satisfiable
#print axioms qclaRunwayAddC_column_is_satisfiable
#print axioms qclaRunwayAdd_at_twenty_peels_refuses
#print axioms qclaRunwayAdd_at_twentyone_peels_reads_two_pieces
-- §19 — the multiplier and the coset preparation
#print axioms ctrlAddConst_defines
#print axioms mulAccConst_defines
#print axioms mulInPlaceConst_defines
#print axioms cosetPrepFromZero_defines
#print axioms ctrlAddConst_elab_cost
#print axioms addConstInto_elab_cost
#print axioms mulAccConst_elab_cost
#print axioms cxCascade_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms mulInPlaceConst_elab_cost
#print axioms cosetPrepFromZero_elab_cost
#print axioms toffMulInPlace_value_at
#print axioms toffCosetPrep_value_at
#print axioms cliffAddLike_value_at
#print axioms cliffMulAccConst_value_at
#print axioms cliffMulInPlace_value_at
#print axioms cliffCosetPrep_value_at
#print axioms mulInPlaceConst_R_count_parsed
#print axioms cosetPrepFromZero_R_count_parsed
#print axioms mulInPlaceConst_R_count_parsed_holds
#print axioms cosetPrepFromZero_R_count_parsed_holds
#print axioms mulInPlaceConst_column_is_satisfiable
#print axioms cosetPrepFromZero_column_is_satisfiable
#print axioms the_moving_constant_moves
#print axioms mulInPlaceConst_at_seventeen_peels_reads_the_vector
#print axioms cosetPrepFromZero_at_twenty_peels_reads_the_vector
-- §20 — the whole-program row's MEASURED blocker
#print axioms cainxu2026_is_not_a_gadget
#print axioms cainxu2026_program_prices_at_forty_peels
#print axioms cainxu2026_program_at_thirty_peels_refuses
-- §21 — the whole-program column
#print axioms cainxu2026_resource_is_the_parse
#print axioms halfLo_value_at
#print axioms halfHi_value_at
#print axioms toffPP_value_at
#print axioms cliffPP_value_at
#print axioms cliffPPRelease_value_at
#print axioms measPPRelease_value_at
#print axioms qromLike_value_at
#print axioms toffPhaseup_value_at
#print axioms toffRunwayQ_value_at
#print axioms cliffRunwayQ_value_at
#print axioms toffLookupAdd_value_at
#print axioms toffLaChain_value_at
#print axioms cliffQROM_value_at
#print axioms czMasked_value_at
#print axioms czUnlookup_value_at
#print axioms cliffUnlookup_value_at
#print axioms cliffLookupAdd_value_at
#print axioms cliffLaChain_value_at
#print axioms measUnlookup_value_at
#print axioms measLookupAdd_value_at
#print axioms measLaChain_value_at
#print axioms regWidth_value_at
#print axioms ladderLen_value_at
#print axioms tIdealRead_value_at
#print axioms rotIdealRead_value_at
#print axioms cliffIdealRead_value_at
#print axioms cxTopCost_at_the_point
#print axioms cainxu2026_R_count_at
#print axioms cainxu2026_R_count_parsed
#print axioms cainxu2026_R_count_parsed_holds
#print axioms cliffQROM_sees_the_table
#print axioms cxTopCost_sees_the_table
#print axioms cainxu2026_point_violates_its_own_requires
#print axioms cainxu2026_point_subcounts

-- §21j — the admissibility question, the two divergences it exposed, and their discharge
-- (measured 2026-08-25 · discharged 2026-08-25 by the `.prog` fix)
#print axioms evalF_max_sub_one
#print axioms cainxu2026_prices_at_the_admissible_point
#print axioms cxTopCost_at_the_admissible_point
#print axioms cainxu2026_line_and_circuit_agree_at_the_admissible_point
#print axioms cainxu2026_the_deltas_the_fix_closed
#print axioms cainxu2026_prices_at_nA_one
#print axioms cainxu2026_prices_at_nA_three
#print axioms cainxu2026_ladder_columns_agree_on_the_nA_axis
#print axioms ladderLen_was_never_the_hazard
#print axioms cainxu2026_prices_at_wMul_one
#print axioms cainxu2026_prices_at_wMul_two
#print axioms cainxu2026_chain_column_agrees_on_the_wMul_axis
#print axioms cliffPPRelease_costs_five_per_release_trip
#print axioms cliffUnlookup_charges_three_per_CZ
#print axioms cainxu2026_the_two_gaps_added
#print axioms three_has_no_nontrivial_factor_pair
#print axioms nine_has_a_nontrivial_factor_pair

-- §21k — the anti-vacuity certificate at the ADMISSIBLE point (2026-08-25)
#print axioms ehDiscriminant_at_the_admissible_point
#print axioms cainxu2026_admissible_point_satisfies_its_requires
#print axioms cainxu2026_admissible_point_subcounts
#print axioms cainxu2026_column_is_satisfiable
#print axioms cainxu2026_admissible_cost_is_nonzero

-- §19a′–§19g — the `low`-wide family, and the re-closed coset preparation (2026-08-25)
#print axioms mulAccConstLow_defines
#print axioms mulFromLowConst_defines
#print axioms mulAccConstLow_elab_cost
#print axioms mulFromLowConst_elab_cost
#print axioms toffMulAccConstLow_lookup
#print axioms toffMulFromLow_lookup
#print axioms cliffMulAccConstLow_lookup
#print axioms cliffMulFromLow_lookup
#print axioms toffMulAccConstLow_value_at
#print axioms toffMulFromLow_value_at
#print axioms cliffMulAccConstLow_value_at
#print axioms cliffMulFromLow_value_at
#print axioms mulFromLowConst_resource_is_the_parse
#print axioms mulFromLowConst_R_count_parsed
#print axioms mulFromLowConst_R_count_parsed_holds
#print axioms mulFromLowConst_column_is_satisfiable
#print axioms mulFromLowConst_requires_holds_at_the_witness
#print axioms mulFromLowConst_circuit_costs_thirty_toffoli
#print axioms mulFromLowConst_unelaborated_call_refuses_to_price
#print axioms mulFromLowConst_refutes_a_wrong_clifford
#print axioms mulFromLowConst_refutes_eightyfour
#print axioms mulFromLowConst_refutes_the_full_width_clifford
#print axioms mulFromLow_cliffords_at_three
#print axioms mulFromLow_at_full_width_is_mulInPlace
#print axioms cosetPrep_toff_at_two_widths

end FormalRV.Audit.CainXu2026.ResourceProof

-- reparse-2026-08-29
