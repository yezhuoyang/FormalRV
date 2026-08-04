# HANDOFF — lessons the next session must not relearn

Companion to `PLAN_G25_CIRCUIT.md`. Everything here was paid for.

## A. The five failure modes that actually occurred (2026-08-02)

1. **Unsatisfiable hypothesis bundle.** `hdisj : forall S' j', posBase + posStride*j' != ppBase + S'`
   quantified `S'` over ALL naturals; with `0 < posStride` that is jointly UNSATISFIABLE (take
   `j' = ppBase`). Everything under it was VACUOUS and built green for three cycles.
   ⇒ **Bound every disjointness to the indices the circuit actually visits, and prove the bundle
   jointly satisfiable IN THE SAME INCREMENT.** Found by trying to USE the hypothesis, never by a build.

2. **Vacuous disjunction.** Wrote `... = ... \/ addrBase + 1*i = addrBase + i`, discharged by
   `right; omega`. Green, and says nothing.

3. **Quotability defect.** Reused `ppBody_frame_below`, which is ONE-SIDED (rests on `WritesAbove`,
   there is no `WritesBelow`). It silently forced the output band BELOW the pp band — a layout the
   frozen program need not respect. ⇒ **Before quoting a frame lemma, check which SIDE it bounds.**

4. **Prose two layers above the Lean.** Named a theorem `gLoop1_reads_lookup1_at_exponent_window`
   when it covered 2 of gLoop1's 5 factors — and the missing 3 hit the very wire claimed
   (factor 3 writes the dlog band; factor 4 `mxDescending` MEASURES AND CLEARS it).
   ⇒ **Before saying "gadget G does X", enumerate G's factors and check which touch the wire.**

5. **A guard that certifies nothing.** Asserted `classicalFree = false` for `gidneyAddNoCarry`;
   the kernel refused — it is `true`, because `classicalFree` is BLIND TO `call` and that body is
   a sequence of calls. ⇒ **Run cleanliness guards on the INSTANTIATED program or not at all.**

## B. Reuse catches (each nearly a duplicate)

* `Inline.cxCascadeBodyG` / `cxCascadeBodyG_applyNat` (`:2413`, `:2426`) — the cascade body was
  ALREADY generalised over its five `GExpr`s.
* `Descent.CallInv.GroundE` means "no free VARIABLES" and does NOT exclude table reads — not the
  same as literal-groundness. Two neighbouring vocabularies; neither subsumes the other.
* `ArrEnvIrrelevance` already removes the `aenv = []` restriction from `denote_eq_applyNat`.
* `GidneyRunwayMul.lean:217-225` already establishes the windowed address-decode idiom
  (`window_testBit` then `decodeReg_eq_mod_of_testBit` then `mod_eq_of_lt (window_lt ..)`).
* `Circ.noCall` already means "no `call` AND no `inv`" — exactly the right condition; no new
  predicate needed.

## C. Numerics that changed the plan (all cheap, all decisive)

* **`substE`/`instantiate` commutation is FALSE in general** — diverges on a callee with a free
  variable that the substitution also binds (`X 1` vs `X 17`), and additionally fails below fuel 6.
  The naive induction's BASE CASE is false. ⇒ parameterise gadget bodies by `GExpr` from the start.
* **Two hypotheses deleted by measurement**: the output/address-band disjointness is NOT needed
  (dlog ∩ address overlap is harmless), and NO upper bound on the exponent is needed (`window`
  already truncates). Both would have been added by reflex.
* `gLoop1`'s copy-lookup-uncopy sandwich reads `T[tOff + j*2^w1 + window(w1,e,j)]`, 300/300, and
  the leading `cxCascade` is load-bearing (36/60 trials differ without it).

## D. Rail facts (measured, do not re-derive)

* Only **14 of 41** reachable gadgets are `basisDefined` (`Inline.lean:892-905`). The other 27
  carry the paper's content. `applyNat` is blind to `H`/`measure`/`cif`/`inv`/`prim`/`call`.
* `Circ.denote` sees `measure`/`cif` but is **also blind to `H`** — it cannot express X-basis
  character or mask correctness. Only the density rail (`c_eval`) can.
* `Circ.toBaseCom` is FEED-FORWARD UNFAITHFUL (discards the classical slot). Use
  `CircBaseComFF.toBaseComFF`.
* `instantiate` rewrites every `GExpr` to a `.lit` at the REAL `aenv`; `applyNat` reads tables at
  the EMPTY one. That mismatch is an `applyNat` artifact — `denote`/`c_eval` take an `ArrEnv` and
  do NOT need the `arrSyms = []` side condition. Do not copy it across rails.

## E. Build discipline (hard)

* LSP for local edits; build only to cross a module boundary.
* **NEVER overlap two builds** — a concurrent build once leaked 44 GB and crashed this machine.
* `LEAN_NUM_THREADS=2`.
* Subagents are READ-ONLY and forbidden from building.
* Exit 127 / 143 with zero logged errors is a resource kill, not a compile failure.
* Never pipe `lake build` through `head`.
* Do not commit unless asked.

## F. Reporting

* Per-level status table every turn, with (theorems proved, distinct consumers).
* Only machine-checked facts. Never label a level closed on partial evidence.
* Metrics are `k/41 contracts`, `k/6 stages`, `obligations remaining`, `assumptions in capstone` —
  **not** `#verify_clean` counts.
* If a link needs mathematics not in this repo, say so plainly and prove the boundary instead.
* Audit your own headline adversarially BEFORE reporting it. On 2026-08-01 five headline claims
  were all refuted this way; on 2026-08-02 a sixth was.
