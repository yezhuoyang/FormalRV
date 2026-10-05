# Outstanding repairs

Companion to [PROGRAM_AUDIT.md](PROGRAM_AUDIT.md). Written after `AUDIT_RESPONSE.md`, so this covers only
what is **still outstanding**. Nothing here has been applied.

The note-level corrections originally drafted here have been made by the author: both notes carry
`⚠ WITHDRAWN` headers, the BNF terminals are fixed, the "two inductives" and "26 gadgets" miscounts are
corrected, the per-op cost table and the GE2021 comparison figures are disclosed, `THE_TWO_PROGRAMS.md`
is deleted, and `scripts/emitters/EmitGidneyPrograms.lean` regenerates both dumps byte-identically.

What follows is what a note cannot fix.

---

## Still missing from the notes (2 items)

**N1. Cite the repo's own gap map.** Neither note references
`FormalRV/Audit/Gidney2025/Semantic/Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md`, which already recorded the criterion this
work does not meet and tabulated the object it builds on as value-FALSE. Add to both headers:

> **Prior status:** `FormalRV/Audit/Gidney2025/Semantic/Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md` is the canonical honest
> status for the objects transcribed here. It classifies `gidney2025RealModexp` as **value-FALSE
> (self-declared)** and states the criterion this artifact does not meet: *"Splitting value onto object A
> and the paper-matching count onto object B is not faithful — the gap lives in the bridge."*

**N2. State the proof strength.** The three files declare **zero theorems** and zero `#print axioms`;
every weld is a `#guard` over `partial def flatC` (`GidneyWeld.lean:96`), which the kernel cannot unfold —
`#guard` evaluates via `unsafe evalExpr`. These are build-breaking regression tests, not kernel-verified
equalities. `Denote.lean:238` and `DenoteU.lean:310` describe `#guard` as kernel-checked and should be
corrected too (`SemiClassicalWeld.lean:68-71` gets it right).

---

## The decision that has to be made first

Three of the outstanding findings are not independent bugs — they are one structural choice:

- **C1** there is no composed object to weld to;
- **C2/C3** the bodies are not position-parametric, so nothing composes into a circuit;
- **H1/H2** the count is priced with repo gadget costs, not the papers'.

Rebuilding to fix any one of them without the others produces another artifact in the same class. The
question to settle before any further repair is **which of these three the artifact is for**:

| goal | what it requires | what it gives up |
|---|---|---|
| **(a) A cost ledger** — the papers' tallies, checked | Re-price with `lookupCostPaper`/`phaseupCostPaper` and `addCost r = r−1`; drop "program", "circuit", "welded" from the framing; keep the eight rows | Any claim about a circuit. The `Circ` syntax becomes decoration — a spreadsheet would do |
| **(b) A real circuit** | R1–R3 below; every gadget threads a base; a composed object exists; a footprint/disjointness predicate | The RSA-2048 count stops being computable by formula and must come from the object |
| **(c) Status quo, honestly labelled** | N1, N2, and the `⚠ WITHDRAWN` headers already present | Nothing further — but then the artifact answers none of the three questions it was built to answer |

(a) is cheap and defensible. (b) is the only one that makes "extracted the program" true. (c) is where the
tree is now. **Do not attempt (b) incrementally** — C2 shows why: a weld taken at `qadd = 0` is
indistinguishable from a correct one, so partial progress is unfalsifiable.

---

## Code repairs, if (b)

Ordered so that each is checkable before the next.

**R1. Make the adders position-parametric.** `gidneyAdderMeasured (n _q_start : Nat)`
(`MeasuredAdderDef.lean:368`) discards its base; `gidneyAddMeasured` (`GidneyPrograms.lean:129-132`) has
no base parameter at all and bottoms out at `CCX(0,1,2)`. Until both thread a base, no Gidney-2025 body
can be a connected circuit and every §2 weld can only be taken at the degenerate point.
*Check:* the ROW1 weld must pass at `qadd ≠ 0` with the QROM's `posBase` inside the adder's addend range.

**R2. Add a footprint and a disjointness predicate.** `LANGUAGE_FINDINGS.md:97` (D8) and
`LANGUAGE_RECONCILIATION.md:164` already record this as *"no well-typedness / disjointness / footprints …
**NOT addressed**"*. It is the enabling condition for C2–C5: six passing `#guard`s are presented as
structural certification of exactly the property they cannot see. A `Circ.footprint : Circ → List Nat`
plus disjointness guards on the three GE2021 stages and the Gidney-2025 wrapper registers would have
caught all of them.
*Check:* C3 must fail — `expBase = 4096` is loop1 window 16, and the current guards do not notice.

**R3. Build the composed object, then count it.** `RealModexpCircuit.lean` defines `rowLoop1 … rowUnloop2`
and proves a `tcount_row*` for each but never sequences them. Sequencing them plus one summation theorem
turns `736656750` from a hand-typed literal into a proven count. Then `#verify_clean` the eight rows —
none is currently axiom-checked.
*Check:* `theorem … : EGate.toffoli (…) = 736656750` exists and `#print axioms` is clean.

**R4. Pick a side on the loop3 address and say which.** The author's C1 is a fair sharpening of H6: the
paper's `tbl:subroutine-tallies` gives loop3-body address `w₃` while its shipped
`detailed_example_code.py:193` builds a merged `(Q_l1 << window3b) | Q_l0`. The program follows the table.
That is defensible; claiming it as a *correction* of the merged form was not. Record the contradiction and
the choice, and note that the merged form raises the total to ~906M — **which still passes
`withinFactor 2`**, so the guard does not discriminate here.

**R5. Fix the GE2021 factorization or stop attributing it per level.** `numWinOf n g_mul g_sep := n / 2`
(`WindowedComposedAt.lean:198`) discards both parameters, with `set_option linter.unusedVariables false`
suppressing the warning. `246 × 2 × 1024` and the paper's `614.4 × 2 × 410` agree only in the product,
via reciprocal 2.5× errors, and neither function takes `g_sep` — so the count is constant across the
paper's own `g_sep` sweep while the paper's varies.
*Check:* recompute at `g_sep = 512`; the paper gives 504,299.5, the repo still gives 503,808.

**R6. Load the address registers, or restate the scope.** No gadget in `ge2021FullShor` writes an address
register (`unaryQROM` uses `addrBase` only as a CCX control, `GidneyPrograms.lean:140-141`), so from
|0…0⟩ no word-CNOT fires. Sibling gadgets `ehWindowStepAdHoc` (`:239-242`) and `contigWindowAddStep`
(`:372-378`) already do this. Either add the load, or withdraw `GE2021Paper.lean:218` ("an explicit
circuit from |0…0⟩") and the §6 heading "THE ENTIRE ALGORITHM".

**R7. Tie `totalToffoli` to the program.** Its eight iteration multipliers are hand-transcribed duplicates
of the `forRange` bounds at `Gidney2025Paper.lean:270-307`; a transposition between a bound and its
multiplier passes every existing guard. Add one guard comparing `Circ.cost … .toff` of the instantiated
program to the formula at small `|P|`.

**R8. Pair every `Circ.cost` read with `#guard c.costDefined env aenv`,** as `GateLang.lean:943-944`
prescribes. Neither artifact does. No current guard is vacuous — each is anchored to a nonzero literal or
a strict inequality — but nothing pins that, and `Circ.cost` degrades an un-costable circuit to zero
rather than failing.

**R9. Withdraw the `modExpAt` value-correctness claim.** `ModExpAtEncodedMatchesResidue` is a
`Prop`-valued *structure* (`ShorComposedFinal.lean:262`, `:74-76` "no instance is declared"); no instance
is for the literal `modExpAt`; every candidate requires `numWin · w = bits`, which fails at the counted
parameters (10240 ≠ 2048, C6). Separately, `multiplyAddAt_value` — advertised in
`WindowedComposedAt.lean:31`, the header of the file being translated — does not exist. This matters
because it is the one place GE2021 is claimed strictly better than Gidney-2025.

**R10. Drop "value-correct" from the deleted program's description.** `ourModexpBranchEGate` is
`seqAll ((List.range P).map (fun _ => …))` over a *single* prime (`SelectEHModexp.lean:169-179`); its
value theorem computes `P × (one prime's contribution)`, not the RNS reconstruction. The gap map says the
label "was over-declared". As written, `NOTE_GIDNEY2025.md`'s known-bad history describes a trade that
did not occur.
