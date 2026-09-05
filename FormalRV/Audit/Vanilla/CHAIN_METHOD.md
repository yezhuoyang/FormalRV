# CHAIN_METHOD — the one canonical way to chain parsed gadget specs into a program's `outcomes`

This is the method that closed the vanilla lane (`50_Shor.prog`, eight links, 2026-08-31 → 09-03).
It is written so that a second agent can chain a paper lane (`80_CainXu2026.prog`,
`70_Gidney2025.prog`, `60_GE2021.prog`) **without inventing a new proof path**. Every rule named
here exists; every step has a worked instance in `Audit/Vanilla/Chain*.lean`.

**The criterion.** A lane is *chained* when the top theorem (the program's parsed `outcomes` row)
is proved from the parsed callee rows through composition rules, so that **editing any gadget's
`spec { … }` text changes a parsed block in the theorem's dependency closure** and the theorem
breaks. A lane where every row is proved *from its own circuit* (the "basis rail") is **not**
chained, even at 100 % rows proved: a wrong callee spec would not break the caller.

The vanilla lane is gated on exactly this property: [ChainGate.lean](ChainGate.lean).

---

## 0. Vocabulary

| term | meaning | where |
|---|---|---|
| **row** | `specTriple B de F c dim C` for a parsed block `B` and the circuit `C` the block's gadget lowers to | `QParamSpec/QParamSpec.lean` |
| **basis rail** | proving a row directly from the gadget's circuit (`gateCom`, `applyNat`) — a *leaf* proof | `Audit/Vanilla/Proof.lean` (`majChain_correct`, …) |
| **link** | proving a caller's row *from* its callees' rows by a composition rule | `Audit/Vanilla/Chain*.lean` |
| **`_from_chain`** | the linked row, stated on the *composed* circuit (`C₁ ⨾ C₂`, `loopCom cell`, …) | e.g. `condAdd_from_chain` |
| **`_correct_via_chain`** | the same statement as the legacy `*_correct` (on the gadget's *lowered* circuit), proved by `rw [<circuit_is_chain>]; exact <_from_chain>` | e.g. `adder_correct_via_chain` |
| **cell list** | `List (Nat × Bool)` — the parsed `assumes`/`ensures` basis writer, pointwise: wire `w` holds bit `b` | `SpecTripleCallFrame.lean:74 satCells` |
| **`CellStep dim C L M`** | `∀ ρ, satCells L ρ → satCells M (c_eval C ρ)` — one link at the cell level | `SpecTripleCallFrame.lean:85` |
| **gate** | `#verify_clean` (axioms) and `#chain_gate` (dependencies) | `Verifier/ProofGate.lean`, `Verifier/DepGate.lean` |

---

## 1. The rule table — use these and nothing else

| shape of the caller's body | rule | file:line | worked instance |
|---|---|---|---|
| `g₁ ⨾ g₂`, both leaf rows on the *same* frame, writer middle | `SpecTriple.seqBasisWriter` | `QParamSpec/SpecTripleSeqBasisWriter.lean:408` | link 1 `ChainAdder.lean` |
| caller's `ensures` is *weaker* than what the chain gives | `SpecTriple.weakenPost` (rule of consequence) | `QParamSpec/SpecTripleConseq.lean:128` | used inside links 2–6 |
| ONE call with binders/wires/instantiation (callee sees the caller's frame *shifted*) | `CellStep.ofCall` | `QParamSpec/SpecTripleCallFrame.lean:231` | link 2 `ChainCondAdd.lean` |
| a call whose callee sees a **window** (block + one wire) while other wires ride | `CellStep.ofCallCells` + `WindowLocal.applyNat` | `…CallFrame.lean:558`, `:536` | link 3 `ChainCAddModN.lean` (`step_caWin`, `step_cnWin`) |
| `for k < n: call …` | `CellStep.range` (cell list indexed by `k` + one arithmetic lemma per step) | `…CallFrame.lean:592` | link 4 `ChainModMulConst.lean` |
| `c₁ ⨾ c₂ ⨾ c₃` of full-window calls | `CellStep.seq` ×2 over `step_mmFull` | `…CallFrame.lean:89` | link 5 `ChainModMulInPlace.lean` |
| a call under `@ shift(b)` | `CellStep.ofCallCells` + `Gate.applyNat_shift_at_hi` — **no Com transport** | link 6 `ChainModMulMCP.lean` |
| a call whose window is exactly the wires its `assumes` names (the usual case) | `CellStep.ofRow` — `ofCallCells` with `W` fixed, so `hW` disappears | `QParamSpec/GateLocality.lean` §4 | CX-1 `CainXu2026/Semantic/ChainQcla.lean` |
| the locality obligation `hloc`, for **any** gate | `gIn P g` + `WindowLocal.ofGIn` (both halves at once), `gIn_mono`, `gIn_ascGate` / `gIn_downGate`, `gIn_ccxLevel` / `gIn_cxLevel` / `gIn_xLevel` | `QParamSpec/GateLocality.lean` §1–§2 | `ChainModMulMCP.lean`, `CainXu2026/Semantic/QclaLocality.lean` |
| a loop trip that must be the IDENTITY on the caller's cells (a loop over disjoint pieces, where the row names only one) | `CellStep.ofFrame` / `ofFrameGate` — the window is DISJOINT from the cells, which `ofCall` cannot express | `QParamSpec/GateLocality.lean` §5 | CX-4 `qclaRunwayAddC` |
| a leaf row states its circuit as a **`Com` fold**, the caller's is a **`Gate` tree** | `gateCom_ascGate_eq_foldl` (+ `_ccxLevel_` / `_cxLevel_` / `_xLevel_`) | `QParamSpec/GateLocality.lean` §3 | CX-1 (`qclaInitP_correct`/`qclaInitG_correct` vs `qclaComputeInv_lower`) |
| cell-level result → the row | `specTriple_of_cellStep` / `specTriple_meets` | `…CallFrame.lean:307`, `:283` | end of every link |
| the top-level induction (modexp loop) | the legacy induction with **one** `hstep` swapped for the chained bridge | — | link 7 `ChainShor.lean` (`mcpGateAction_from_chain`) |
| the `outcomes` column | `*_outcomes_row_of_bound` skeleton + `hterm` from the chained state | `Audit/Vanilla/RequiresDecode.lean`, `OutcomesOrbit.lean` | link 8 `ChainOutcomes.lean` |

Rules that **look** applicable and are not:

* `SpecTriple.seqBlind` (`QParamCompose.lean:933`) — needs the second command to be blind to the
  wires the middle forgets; a basis-writer middle forgets nothing. Fits **no** arithmetic pair.
* any "seq" rule above `adder` — every statement above the leaves is a *call* with its own binders,
  wires and instantiation. Use the cell-level call rules; the template lives inside `ofCall`.
* a hand-built `SpecBlock` — forbidden. Take the parsed one (`qparmspec_def`, `prog_def`).

---

## 2. The recipe for one link (caller `P`, callees `Q₁ … Qₖ`)

1. **Get the callees' rows.** Either leaf rows (basis rail, `Q_correct`) or previous links
   (`Q_from_chain`). Never a re-proof from `Q`'s circuit.
2. **Decode the parsed blocks to cells.** `P`'s `assumes` and `ensures` as cell lists
   (`p_assumes_cells`, `p_ensures_cells`: `Assertion.toVec … = satCells …` at the parsed
   fuel). Write `mem_*Cells`, `*Cells_dim`, `*Cells_consistent` for each list — they are the
   `hLdim`/`hMdim`/`Consistent` side conditions of the call rules.
3. **Pin the lowering shape.** One lemma `P_circuit_is_chain` / `*_lowers` saying the gadget's
   `elabAt … toBaseCom` **is** `C₁ ⨾ … ⨾ Cₖ` (or `loopCom cell n`), by `elab_call_idM`,
   `elab_seq`, `elab_forRange`, `toBaseCom_unrollAsc`, `lower_seq_inv`. Fuels match by defeq
   (`(F+21)+8 ≡ F+20+9`), not by rewriting.
4. **Apply the rule.** `CellStep.ofCall`/`ofCallCells`/`range`/`seq` with the callee rows as the
   `hpair` hypotheses, then `specTriple_of_cellStep`. Where the caller's `ensures` is weaker,
   `SpecTriple.weakenPost` first.
5. **State the twin.** `P_correct_via_chain` with the *identical* signature of the legacy
   `P_correct`, body `rw [P_circuit_is_chain]; exact P_from_chain …`. If an extra hypothesis was
   needed (vanilla: `hnp : ∀ j, N ≠ 2^j` from link 5) it is **added to the twin and carried up**,
   never discharged by restating the `requires`.
6. **Gate.** `#verify_clean` every theorem of the file. The dependency gate goes at the top of the
   lane, once (§5).

Signature discipline: twins are statement-identical to the legacy theorem so the top file can
switch by changing **one** `hstep` — which is also what makes the `#chain_gate` negative list
meaningful (the legacy theorem is still in scope and still not cited).

---

## 3. The top: state induction and the `outcomes` column (links 7 and 8)

Link 7 — `ChainShor.lean`. The legacy `Modexp.modexpLoop_mcpState` induction is copied verbatim
as `modexpLoop_mcpState_via_chain`; the ONE change is `hstep := mcpGateAction_from_chain`, a bridge
whose statement is identical to the arithmetic-layer `modmult_MCP_gate_apply_encode` but whose
proof reads the chained `modMulMCP` row. Everything above (`shorWorkClean_proved_via_chain`,
`shor_correct_via_chain`) is the legacy proof with the twin substituted.

Link 8 — `ChainOutcomes.lean`:

1. `shProgC_lowers_to_four` — the program's lowering IS `hBandCom ⨾ loopCom shCell ⨾ qftInvCom ⨾ recLoop`
   (`shProgC_elab_split` + `lower_seq_inv` ×3 + one `*_call_lowers` per call).
2. `_via_chain` twins of the state induction (`nparH_then_loop_via_chain`, …).
3. `shor_final_state_via_chain` — `c_eval C (initial) = c_eval (recLoop …) (S · Sᴴ)`.
4. `shor_hterm_via_chain` — per record value `v`, the `eventProb` summand equals
   `r_found · qpeAvg`, using the **parsed** `shPred`/`shBound` through their decoders
   (`shAnt_decode`, `rFound_is_r_found`, `shBound_re`, `shPred_width`).
5. `vanillaShor_outcomes_via_chain` = the `*_outcomes_row_of_bound` skeleton + `hterm` +
   `shor_bound_of_peak`; `_at_blockCtx` instantiates the context with `blockCtx`.

General fuel: spec side at `Fs` with `bits+2 ≤ Fs`, `2m+7 ≤ Fs`; fixed-fuel lemmas are fed as
`lemma (Fs - k) …` then `rw [show Fs - k + k = Fs by omega]`. `.var` reads are fuel- and
regs-blind (`evalF_var_fuel_blind`, `evalF_var_regs_blind`).

---

## 4. What "if a spec is wrong the chain breaks" means mechanically

The parsed block `shAdderReq` is a Lean constant produced from the `.prog` text. `adder_from_chain`
is typed against it; `condAdd_from_chain`'s `hpair` argument is `adder_correct_via_chain`; … ;
`vanillaShor_outcomes_via_chain_at_blockCtx`'s closure contains all of them. Edit the `adder`
`ensures` text → `shAdderReq` changes → `ad_ensures_cells` no longer type-checks → every file
above fails.

What it does **not** mean: a theorem can cite a row and use it in a dead branch. The gate is a
necessary condition; the twin discipline (§2 step 5) is what makes the citation load-bearing.

---

## 5. The gate — do this once per lane, at the top

```lean
import FormalRV.Verifier.DepGate

#chain_gate <top theorem>
  cites [<every parsed block>, <every _from_chain / _via_chain link>, <every leaf row>,
         <the decoders of the outcomes text>]
  avoids [<every legacy theorem that proved the same statement without the rows>, sorryAx]
```

Find the lists with `#deps_of <top> on [...]`, then pin them. Every name must resolve — the
negatives stay in scope so a rename cannot make them vacuous. `#chain_gate_rejects` is the
self-test twin. Worked instance: [ChainGate.lean](ChainGate.lean).

---

## 6. Traps that cost time in this lane (all verified)

| trap | fix |
|---|---|
| a failed `rfl` between two blocks' `ensures`/`assumes` | they still compose — use `weakenPost`; equality was never required |
| `useq` vs a named `π` mis-unifies in `ofCallCells` | `have h := …; exact h` |
| `exact WindowLocal.comp h₁ h₂` mis-unifies (`π₁ := id`) | same fix — `have hc := …; exact hc` |
| `Gate.applyNat` is an unknown constant | `open FormalRV.BQAlgo` — `open FormalRV.Framework` alone is not enough |
| `rw` cannot see through `underBinders de f [] c k` | it is `k c` only after the empty-list arm reduces; `have h : <the reduced statement> := hm` (defeq), then rewrite `h` |
| a callee's `assumes` is a fold, the caller's circuit a `Gate` tree | `gateCom_ascGate_eq_foldl` (§1); if the two index maps differ (`(qz+1)+1*k` vs `qz+k+1`) finish with `simp only [show ∀ k, … from fun k => by omega]` |
| `omega` fails on `qa + st*i = qa + st + st*(i-1)` | it is a product of two variables — use `shift_index_up` / `shift_index_down` (`ChainQcla.lean` §6b), which are `ring` |
| a paper gate has no `gIn` lemma | write it by copying its `_wellTyped` proof and replacing `< dim` with `P` — same index arithmetic, minus the distinctness bullets (`QclaLocality.lean`) |
| a shift embed | no Com transport — cells shift, `Gate.applyNat_shift_at_hi`; union windows need `gIn`, not `gWithin` |
| the callers' parsed `requires` do not entail a callee's `requires` (vanilla: `0 < (a·2^w) mod N`) | add the hypothesis to the twin and carry it to the top; do **not** restate the `requires` in ℕ |
| a loop lemma's index shape | copy the parse's index verbatim (`2 + (2*bits+1) + k`) |
| module docstring before `import` | "invalid 'import' command" — docstring after imports |
| `shPred_cBands` is not `rfl` | `simp [shPred, SProp'.cBands, SExpr.cBands]`; widths need `toN, toI` in the simp set |
| oleans vanish mid-`lake env lean` | another session is rebuilding Core — retry, do not debug |
| `tasklist \| grep` in the Bash tool | hangs — PowerShell `Get-CimInstance Win32_Process -Filter "Name='lake.exe'"` |

---

## 7. Applying it to a paper lane

⚠⚠ **THE FIRST QUESTION IS NOT A PROOF.**  A lane's top `outcomes` row is chainable only if every
gadget on the reachable call graph has a `spec` block — a gadget with no spec has no row, so its
callers can only be proved by unfolding it, which is exactly what the criterion forbids.  Vanilla
has 0 NOSPEC gadgets; CainXu has 29, Gidney2025 has 25, GE2021 has 17.  So the order is:

1. Run `PYTHONIOENCODING=utf-8 python scripts/survey_chain_graph.py` and read the NOSPEC list.
2. Fill the holes (six already have byte-identical spec text in a sibling paper) — **the owner's
   artifacts; ask first, and re-run the `.qppm`/`.qec` byte-identity checks in the same change.**
3. Chain BOTTOM-UP: the deepest gadget whose callees are all spec'd AND proved is the first link.
   Each link is §2's six steps; each cites the callee ROWS and nothing about their circuits.
4. Top: the state row (`_via_chain` twin of the lane's induction, ONE `hstep` swapped), then the
   `outcomes` row (`ChainOutcomes.lean`'s shape).
5. Gate — and also pin the DEFECT with
   `#chain_gate_rejects <legacy row> cites [<callee's parsed block>] avoids []`, which is a
   build-checked statement that the legacy proof does not rest on the callee's spec.

The full plan, per lane, with the hole lists and the order of work, is
[../HANDOFF_CHAIN_PAPER_LANES.md](../HANDOFF_CHAIN_PAPER_LANES.md).
Per-lane status: [../CHAIN_STATUS_PAPERS.md](../CHAIN_STATUS_PAPERS.md).

**Worked instances to copy, easiest first:**
`CainXu2026/Semantic/ChainPiece.lean` (ONE call — the minimal complete instance) →
`CainXu2026/Semantic/ChainQcla.lean` (three calls, a riding band) →
`Vanilla/ChainCAddModN.lean` (windows with a frame) →
`Vanilla/ChainModMulConst.lean` (the loop rule) →
`Vanilla/ChainOutcomes.lean` (the `outcomes` column).
