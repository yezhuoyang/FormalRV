# Deliverable A — same-object coherent-`|e⟩` target (audit note)

> **STATUS UPDATE (2026-07-12) — see [`GIDNEY25_GAP_MAP.md`](GIDNEY25_GAP_MAP.md) for canonical status.**
> The claims below that "the Gidney-efficient coherent oracle … remains future work / is unbuilt"
> (§Honest resource characterization, §What this path does NOT close item 1) are **STALE for the
> semantic layer**: the polynomial coherent oracle is now **built and bridged** —
> `ehCoherentModexpOracle2_seed_bridge` (`CombineExpBridgeCapstone.lean:121`, axioms `[]`) proves the
> real `combineExp;gatherExp;coherentResidueVec;gatherExp;uncombineExp;loop4Routed` circuit equals the
> exponential EH SELECT on the seed, unconditionally. **Still honestly open:** a *proven polynomial
> resource count* on that object (its efficiency is by-construction, not yet a counted theorem — GAP 2),
> and masked-QPE success / Assumption 1. This doc describes an older fixed-`e` full-width path `C`; its
> exponential-in-`m` characterization of *that* `C` remains accurate.

Goal: move beyond the fixed-`e` synthesized gates (where `e` is a `Nat` baked into the step
constants) to ONE welded syntactic quantum circuit that appears in BOTH a semantic clause and a
resource clause, then count resource on that exact object.

## The three candidate paths and why we pick #3

**(1) exact-CFS → `ModMulImpl` → `Shor_correct_var` — STRUCTURALLY BLOCKED (would be dishonest).**
`Shor_correct_var` (`PostQFT/PostQFTCompletion.lean:224`) consumes `ModMulImpl a N n anc u`
(`…/ShorStatesAndHeadlineStatements.lean:35`), which unfolds to
`MultiplyCircuitProperty (a^(2^i)) N n anc (u i)` — the EXACT basis law
`u i · |x⟩|0⟩ = |(a^{2^i}·x mod N)⟩|0⟩` for ALL `x < N`.  The CFS oracle `residueOracleFamily`
(`QPEPeakLaw.lean:104`) is `Gate.toUCom` of an in-place mod-`p_j` chain multiplying by baked-in
constants `M_k^{e_k} mod p_j` for a FIXED `e`; it does NOT compute `× a^{2^i} mod N` on a free data
register.  No `ModMulImpl (residueOracleFamily …)` proof exists (only `…_wellTyped`), and
`residueShorFinalState_peak_law` CARRIES `h_mmi : ModMulImpl … residueOracleFamily` as a hypothesis.
Discharging it honestly is impossible; asserting it is exactly the abandoned M1 overclaim.

**(2) approximate coherent + masked period finding — NOT CLOSABLE NOW.**  `maskedIdeal`/`maskedApprox`
(`MaskedAmplitude.lean`) are abstract `Fin D → ℂ` vectors; the circuit that PREPARES them (T5) is
unbuilt; the residue→phase orbit eigendecomposition bridge is unproven; Assumption 1
(`Δ_N(∏P) < 2^{-f}`) is an unproven conjecture.  No honest same-object theorem is reachable yet.

**(3) coherent-select-family — CHOSEN (the only honest same-object step available now).**  Build ONE
coherent circuit `C` with an exponent register `|e⟩` that, controlled on `|e⟩ = e`, runs the
already-fully-welded fixed-`e` circuit `gidney25ApproxModexp` (whose value/unitary/T-count are proven
by `fixedExpFullWidthExact_correct`/`_weld`).  This is a genuine SINGLE coherent circuit (correct on
the whole `|e⟩` superposition by linearity of `uc_eval`), strictly more than the separate fixed-`e`
gates today — at the HONEST cost of being **exponential in `m`** (one branch per exponent value).

## The final theorem shape (one object `C` in both clauses)

```
theorem cfs_coherentSelect_modexp_weld (… hyps …) :
  let C := selectModexp P ainvss numP w bits numWin g N m accBits eBase   -- ONE syntactic Gate
  (∀ e, e < 2^m →                                                          -- SEMANTIC clause on C
     uc_eval (Gate.toUCom (selectDim …) C) * f_to_vec … (selectInput … eBase e 0)
       = f_to_vec … (Gate.applyNat C (selectInput … eBase e 0))
     ∧ gidney_target_val (accBits+1) (Gate.applyNat C (selectInput … eBase e 0)) % N = g^e % N)
  ∧ tcount C = ∑ e ∈ Finset.range (2^m), (…per-branch fixed-e cost…) + 2^m · (guard cost)  -- RESOURCE on the SAME C
```

Both clauses name the identical `C = selectModexp …`.

## Circuit design (reusing named decls, one genuinely-new combinator family)

The `Gate` IR (`Core/Gate.lean:28`) is `I | X | CX | CCX | seq` — no register-control.  We add DEFs
(not a new inductive constructor):
- `controlGate (flag anc) (g : Gate) : Gate` — control an arbitrary `Gate` by one flag qubit;
  `X→CX`, `CX→CCX`, `CCX→` C3X via one shared ancilla (`CCX flag c1 anc; CCX anc c2 t; CCX flag c1 anc`),
  `seq` structural.  Semantics/well-typedness/T-count by structural recursion over `Gate.applyNat`.
- `guardOn eBase width e (g : Gate)` — decode "`|e⟩`-register `= e`" into a flag (Toffoli ladder over
  the `width` bits, X-conjugating the 0-bits of `e`), `controlGate flag anc g`, uncompute the flag.
- `selectGate eBase width body := (List.range (2^width)).foldl (fun acc e => seq acc (guardOn eBase width e (body e))) I`.
- `C := selectModexp … := selectGate eBase m (fun e => gidney25ApproxModexp … e … crtSteps)`; body of
  branch `e` is EXACTLY the proven fixed-`e` circuit.

Reused: `gidney25ApproxModexp`/`gidney25Input`/`gidney_target_val`/`gidney25Dim`, `crtSteps`,
`fixedExpFullWidthExact_correct`, `shiftGate`/`applyNat_shiftGate`, `Gate.CCX/CX/X/seq`,
`uc_eval_toUCom_acts_on_basis`, `tcount`/`loop4Routed_tcount`.

## Honest resource characterization

`tcount C` is **EXPONENTIAL in `m`** (`~2^m · poly`), NOT Gidney-efficient.  `C` literally
enumerates one fixed-`e` welded branch per exponent value; each branch's own count is the
paper-faithful `gidney25ApproxModexp_tcount`, but the outer select multiplies by `2^m`.  This is a
brute-force coherent enumeration — the antithesis of Gidney's near-linear modexp — and MUST NOT be
presented as the efficient Gidney oracle.  The Gidney-efficient coherent oracle (per-`|e⟩`-bit
controlled arithmetic reconstructing the constants in-circuit, cost `O(m·poly)`) remains future work.

## What this path does NOT close (must not be claimed)

1. **Efficiency** — `C` is exponential in `m`; the efficient coherent modexp is unbuilt.
2. **QPE / masked period-finding success** — `C` is a coherent modexp VALUE-oracle, not a
   controlled-`U^{2^i}` multiplier; it does NOT satisfy `ModMulImpl`, cannot be fed to
   `Shor_correct_var`, and is not connected to the (abstract) masked-state lemmas.  Masked-state
   preparation (T5) and the orbit eigendecomposition remain unbuilt.
3. **Assumption 1** — this path uses the EXACT full-width `crtSteps` reconstruction (sidesteps
   truncation), so it neither uses nor discharges `Δ_N(∏P) < 2^{-f}`.
4. **Factoring success probability** — this is a modexp weld (per-basis-`e` value correctness), NOT a
   Shor capstone.

## Build order (helpers) and STATUS

1. **DONE (verified, axiom-clean — `CFS/CoherentControl.lean`)** `controlGate flag anc g` (the missing
   coherent-control IR capability) with:
   - `controlGate_applyNat` — `applyNat (controlGate flag anc g) f = if f flag then applyNat g f else f`
     (well-typed `g`, `flag`/`anc` disjoint via `Avoids`, `anc` clean).  Axioms `{propext, Quot.sound}`.
   - `controlGate_wellTyped` (same `dim`) and `controlGate_tcount` (`controlTcount`: `CX→7`, `CCX→21`).
   - `applyNat_avoids` (zero axioms) — a gate disjoint from `q` leaves `q` fixed.
1b. **DONE (verified, axiom-clean — `CFS/CoherentModexp.lean`)** ONE coherently-CONTROLLED branch on
   the ACTUAL Gidney modexp: `coherentCtrlModexp` = `controlGate` of the exact full-width
   `gidney25ApproxModexp` (control qubit `= gidney25Dim`, above the circuit).
   `coherentCtrlModexp_fires`: when the control is SET, the output register decodes mod `N` to
   `g^e mod N` (via `controlGate_applyNat` + `applyNat_congr_lt` frame + `fixedExpFullWidthExact_correct`
   + `gidney_target_val_congr`).  A genuine FLAG-controlled circuit on the real Shor modexp (`e` baked
   into the body, control = one external flag) — a FIXED-`e` branch, NO exponent register decoded yet;
   the equality-guard/`selectGate` that turns this into an `|e⟩`-multiplex is the next step.  Also
   lifted to `uc_eval` (`coherentCtrlModexp_uc_eval`) and counted (`coherentCtrlModexp_tcount`).  Axioms
   `{propext, Classical.choice, Quot.sound}`.
2. **DONE (verified, axiom-clean — `CFS/CoherentSelect.lean`)** the `|e⟩`-register equality guard.
   Per-bit `matchGuard qbit b anc body` (fires `body` iff qubit `qbit` holds bit `b`; 0-bits by
   X-conjugation) with `matchGuard_spec`; the multi-bit `guardOn eBase targetE scratch m body`
   (nests one `matchGuard` per exponent bit, each with its own scratch ancilla `scratch+k`) with the
   HEADLINE `guardOn_applyNat`: `applyNat (guardOn …) f = if decodeExp eBase m f = targetE % 2^m then
   applyNat body f else f`, plus `guardOn_wellTyped` and exact `guardOn_tcount` (= `guardTcount`, the
   honestly exponential-in-`m` nested-control count).  Decode bridge `matchesExpB_iff_decode` (binary
   uniqueness) is self-contained (`expBit`/`Nat.mod_mul`).
3. **DONE (verified, axiom-clean — `CFS/CoherentSelect.lean`)** the `selectGate` fold-collapse.
   `selectGate eBase scratch m body := foldl seq I` of `guardOn` over `List.range (2^m)`; the keystone
   `selectGate_applyNat_eq_branch`: on ANY basis input whose exponent register decodes to `e₀ < 2^m`,
   the ONE folded multiplexer acts exactly as `body e₀` (all other branches idle; `body` preserves the
   register value + scratch cleanliness, sustaining the invariant across the fold via
   `foldl_step_collapse`).  Plus `selectGate_wellTyped`, exact `selectGate_tcount` (Σ per-branch
   `guardTcount`).
4. **DONE (verified, axiom-clean — `CFS/CoherentSelectModexp.lean`)** the SAME-OBJECT weld on the REAL
   Gidney modexp.  `selectModexp P ainvss … m accBits := selectGate (gidney25Dim) (gidney25Dim+m) m
   (fun e => gidney25ApproxModexp … e … crtSteps)` — the exponent register sits above the Gidney
   circuit.  `selectModexp_value`: on an input whose exponent register decodes to `e₀ < 2^m` (Gidney
   register loaded, scratch clean), the output register decodes mod `N` to `g^{e₀} mod N` (collapse +
   `fixedExpFullWidthExact_correct`).  `selectModexp_wellTyped`, `selectModexp_uc_eval` (unitary lift
   on the identical `C`), `selectModexp_tcount` (exact exponential T-count on the identical `C`).
   The three clauses are PACKAGED into the single named same-object weld
   `cfs_coherentSelect_modexp_weld` (`selectModexp_value` ∧ `selectModexp_uc_eval` ∧
   `selectModexp_tcount`, all on the identical `C`; #verify_clean).
5. **DONE — COMBINATOR-ONLY third-party cross-check (`scripts/emitters/EmitCoherentSelectQASM.lean` and a
   Qiskit script, removed on 2026-10-11 with the QASM folder it read).**  QASM export of concrete `controlGate`/`guardOn`/
   `selectGate` DEMO instances (the identical combinators; `selectModexp` itself is noncomputable/
   exponential so cannot be `#eval`-emitted), with Qiskit 2.3.1 INDEPENDENTLY counting `ccx` and
   confirming `7 * #ccx == tcount` (`tcount_eq_seven_numCCX`) — all 4 circuits PASS, QASM only x/cx/ccx.
   **SCOPE:** this validates the emission/counting faithfulness of the combinators `selectModexp` is
   built from; it is a smoke test on demo circuits, NOT a resource cross-check of the actual
   `selectModexp` theorem object.

The reusable coherent-control PRIMITIVE (step 1) was the load-bearing new capability; steps 2–5 assemble
it into the full EXACT full-width EXPONENTIAL `|e⟩`-multiplexed oracle on the real Gidney modexp (per the
honesty section above).  The package weld `cfs_coherentSelect_modexp_weld` EXISTS (no longer a stub).

## TRUNCATED coherent SELECT + masked-state bridge — DONE (`CoherentTruncSelectModexp`, `CoherentMaskedSelect`)

`selectModexp` (above) is the EXACT, full-width, clean-seed SELECT.  The paper's `f`-bit TRUNCATED
coherent SELECT and its masked-state support are now BUILT:

- **`CoherentTruncSelectModexp.lean` — TRUNCATED coherent SELECT with the transported deviation.**
  `selectTruncModexp := selectGate (gidney25Dim) (gidney25Dim+m) m (fun e => gidney25ApproxModexp …
  (accBits=f) … (Q=N≫t) … (filtered truncSteps))` — one coherent `Gate`.  `selectTruncModexp_readout_seeded`
  (SEEDED branch read-out `maskedDotVal … acc0 truncSteps`), `selectTruncModexp_deviation`
  (`Δ_N(g^{e₀} mod N, output≪t) ≤ A·Δ_N(L) + A·2^t` ON THE COHERENT GATE, faithful eq:deviated-sum-2,
  `Δ_N(L)` explicit/carried), `_wellTyped`/`_uc_eval`/`_tcount`, packaged
  `cfs_coherentTruncSelect_modexp_weld` (unitary+deviation+resource on the identical `C`).
- **`CoherentMaskedSelect.lean` — the masked-state bridge (T5, fixed decoded `e₀`).**
  `maskedDotVal_seed_shift` (seeding by `acc0` shifts the read-out by `acc0` under no-wrap);
  `selectTruncModexp_seed_readout` (seed `s` ↦ output decoding to `s + f̃`, `f̃ = truncCleanReadout`);
  `selectTruncModexp_masked_support` (target-decoded output support over the seed window `[0,W)` =
  the contiguous window `[f̃, f̃+W)`); `selectTruncModexp_support_eq_maskedApprox` (that support IS the
  `Fin.val`-image of the support window `winFin` of `maskedApprox (2^(accBits+1)) 0 f̃ W`, under
  window-fit); `selectTruncModexp_masked_uc_eval` (`uc_eval (toUCom C)` maps the uniform seed-window
  input superposition to the superposition over the shifted output basis states — linearity of the ONE
  gate).  **OBSERVABLE state embedding** `selectTruncModexp_maskedApprox_state_embedding`: `uc_eval
  (toUCom C)` of the SAME `C = selectTruncModexp` (whose `tcount` is proved) sends the uniform `1/√W`
  seed superposition to `∑_v maskedApprox(v) • |out(v)⟩`, and `selectTruncModexp_maskedApprox_projection`
  proves each `out(v)`'s TARGET REGISTER decodes to exactly `v` — the amplitude on the target-value-`v`
  branch IS `maskedApprox(v)` (an "isometry embedding whose projection is `maskedApprox`").  HONEST:
  FIXED-`e₀` conditional; it fixes each target-value branch's amplitude, NOT a partial-trace
  reduced-density equality (the state carries residue/exponent ancilla content); no masked-QPE success.
- **Certified concrete QASM cross-check (`scripts/emitters/EmitCoherentTruncSelectQASM.lean` and a
  Qiskit script, removed on 2026-10-11 with the QASM folder it read).**  `selectTruncModexp` is NONCOMPUTABLE
  (symbolic CRT `truncSteps`), so a CERTIFIED CONCRETE instance is emitted — the real `selectGate` over
  the real `gidney25ApproxModexp` bodies (real `residueFold`+`loop4Routed`), with ONLY the CRT step list
  replaced by an explicit literal `[(0,0,1)]`.  Qiskit 2.3.1 INDEPENDENTLY counts `ccx` and confirms
  `7 * #ccx == tcount` on the actual circuit (body: 80 ccx / 560 T; the `m=1` select: 788 ccx / 5516 T).

## Target-register Born MARGINAL + ALL-`e` distribution — DONE (`CoherentMaskedMeasure`, `CoherentAllE`)

`CoherentMaskedMeasure` proves the FIXED-`e₀` target Born marginal
(`selectTruncModexp_maskedApprox_target_marginal` = `‖maskedApprox(v)‖²`).  `CoherentAllE` closes the
ALL-`e` superposed-output distribution on the PAPER-FAITHFUL branch-dependent gate
`selectTruncModexpOf P ainvssOf …` (branch `e` uses its OWN inverse table `ainvssOf e`, so the per-`e`
contract is satisfiable; one FIXED table is over-strong / not paper-faithful for intended NONDEGENERATE
Shor bases, since the residue inverse of `residueConst … e …` varies with `e`):
`selectTruncModexpOf_allE_masked_target_marginal` (mixture `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²`),
`_allE_uniform_…` (`1/√(2^m)` average), `_allE_target_marginal_total` (normalized PROBABILITY
distribution under `∑‖amp‖²=1`, `0<W`, AND the per-`e` window-fit `f̃(e)+W ≤ 2^(accBits+1)`).  All
ported: wellTyped/uc_eval/tcount/readout/deviation/seed→window/exp-preservation on `selectTruncModexpOf`.

## What remains OPEN (the deep quantum / efficiency gaps)

`selectTruncModexp[Of]` is still the `2^m`-branch brute-force SELECT (resource EXPONENTIAL in `m`, a
per-branch precomputed table not the paper's in-circuit reconstruction); the paper-efficient coherent
oracle (per-`|e⟩`-bit controlled arithmetic, `O(m·poly)`) is unbuilt.  Still open: (a) masked-QPE
SUCCESS (the target Born distribution is proven, but the inverse-QFT peak / measurement success / the
coherent masked PURE state on it is not); (b) a SMALL `Δ_N(L)` (Gidney's Assumption 1 — carried, never
asserted); (c) the paper's WINDOWED loop4 / dlog-optimized residue resource circuit.
