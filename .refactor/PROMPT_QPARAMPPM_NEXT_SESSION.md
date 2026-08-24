# NEXT SESSION — QParamPPM / QParamSpecPPM

## ✅ THE DENOTATION IS BUILT — and the previous handoff's ★★★ plan is UNBLOCKED

An earlier draft of this file said `qppmSpecHolds` could not be written because there is no
denotation for `PPMSymN`, and called it a missing object and a project. **That was wrong.**
`.qppm` is still at the LOGICAL level, so it wants the semantics `.prog` already has, and the two
rails are the same interpreter over different leaves. It is a structural induction.

**`FormalRV/QParamPPM/Denote.lean`** (`b51ba4b6`), axiom-clean:

```
PPMSymN.denote      -- the bit-value column, mirroring `Circ.denote` arm for arm
toPPMSymN_denote    -- toPPMSymN c = some p → p.denote s = s.ofCirc (c.denote (s.q, s.c))
```

No side condition and no error term. Four registers, every one forced by the syntax: `q` (program
qubits), `anc` (injection sites, which `@ shift` does NOT move), `c` (the source program's records
— **this IS `Circ.denote`'s classical register**) and `m` (PPM outcomes). The theorem says the
compiled program agrees on `q` and `c` and touches **neither `anc` nor `m`**.

★★ **THE FEED-FORWARD DIVERGENCE DOES NOT APPLY.** `TwoSemanticsBridge` proves `dSem`/`denote`
diverge at a genuine feed-forward `cif`, and the earlier draft quoted that as a blocker. It is
about `Circ.toBaseCom`, which DISCARDS the slot index and reads a data WIRE — that memory says so
itself. Give the rail a real classical register and the divergence is gone: `.measure → .meas` and
`.cif → .cond` go straight through.

Anti-vacuity, both directions: `toPPMSymN_denote_is_satisfiable` (a measure+cif circuit compiles,
the record is written, the feed-forward FIRES, `anc`/`m` stay clear); `demoNoRecord_does_not_fire`
(CONTROL — drop the `measure` and wire 1 is NOT flipped, so `cond` is load-bearing and `denote` is
not constant); `toPPMSymN_refuses_prim` / `_ctrl_nonRz`.

⚠⚠ **AGREEMENT IS NOT FAITHFULNESS.** The theorem is unconditional *because* both rails erase `H`,
`Rz` and `ctrl (Rz)` in the same places. `basisDefinedN` names the faithful fragment and REFUSES
every erased constructor — unlike `Circ.basisDefined`, which accepts `Rz`.

### ⚠⚠⚠ THE REAL LIMIT: `compileGates` ERASES THE VALUE COLUMN

Exhibited, not argued — `compileGates_erases_the_value_column`: a `CX` flips wire 1; its compiled
form does not. A CNOT really IS three `π/4` rotations (`cxRotsSym`, mirroring the verified
`GateDictionary`), but **no bit-value column can see an individual `π/4`** — the same reason
`denote` erases `H`. The composite is basis-preserving; the pieces are not.

⇒ the Bool-valued column reaches `toPPMSymN`'s output, **not the artifact on disk**, which is
written after `compileGates.synthesise.injectT`.

### ✅ …AND THE FIX IS NEITHER (a) NOR (b): THE SEMANTICS ALREADY EXISTS AT GROUND LEVEL

`PauliRotation/Correctness/Assembly.lean:179` proves

```
gateRots_denote_applyNat : seqDenote n (gateRots g) = gphase g • applyMat n g
```

— the compiled rotation sequence DOES denote the gate's Boolean semantics, up to a global phase.
So `compileGates` is correct by TRANSPORT, provided the symbolic dictionary instantiates to the
ground one. Nothing had asked that; `scripts/CheckGateDictionaryBridge.lean` now does, over 38
cases (I/X/CX/CCX, every ordering of three wires, two offsets):

```
EXACT     18
COMMUTING 20   multiset-equal, and every rotation that moved is all-Z
DIFFER     0
```

⚠ The COMMUTING class is real and was predicted: `gateRots (.CCX a b t)` SORTS its operands and
`cczRotsSym` cannot — `GExpr` indices are not comparable until an environment exists.
`CoherentPPM.lean` claimed *"the sort only picks a canonical printing order"*; that is now MEASURED
rather than asserted, and it is a claim about MULTISETS — the lists genuinely differ in ORDER
whenever the operands are unsorted. The reorder is harmless because every rotation that moves has
an all-`Z` axis and all-`Z` Pauli rotations commute pairwise. **That condition is checked, not
trusted** — a swap of two X-type rotations reads DIFFER, and the self-test pins it.

⇒ **Two columns, each carrying the pass it can:** the Bool column carries `toPPMSymN` (§4 above,
proved); the matrix column `applyMat` carries `compileGates` (proved at ground level, bridged by
the check above). No second semantics is needed.

### ✅ AND THREE OF THE FOUR CASES ARE NOW **PROVED** — `FormalRV/QParamPPM/DictBridge.lean`

| theorem | scope |
|---|---|
| `bridge_I` | `rfl` |
| `bridge_X` | unconditional — a singleton axis has nothing to sort |
| `bridge_CX` | unconditional **given `c ≠ t`** |

⚠⚠ **THE `c ≠ t` IS `opsOK`, AND IT IS EXHIBITED DOING WORK.** On a self-loop `CX q q` the two
dictionaries genuinely differ — and in the KINDS, not the indices: `mk2`'s `<` test fails and swaps
to `[⟨q,X⟩, ⟨q,Z⟩]` while `mergeSort` is stable and keeps `[⟨q,Z⟩, ⟨q,X⟩]`.
`bridge_CX_needs_distinct` exhibits it; `bridge_CX_is_satisfiable` shows the hypothesis is
satisfiable. That precondition is exactly the one `gateRots_denote_applyNat` already carries, so
the bridge INHERITS it rather than inventing one — and the degenerate case is not hypothetical,
since `gidneyAddMeasured 1` is on record emitting `CX(2,2)`.

**What is left is `CCX` only.** The ground side sorts its OPERANDS with `sort3` and `cczRotsSym`
cannot, so list equality holds when the operands are already sorted and is otherwise a permutation
of all-`Z` (hence commuting) rotations. Two ways to finish it: prove the sorted case by the same
route as `bridge_CX`, then a `List.Perm` lemma for the rest; or prove the CCZ block's product is
permutation-invariant directly, which is the more reusable fact.

⚠ Tactic notes, both paid for: `decide` gets STUCK on the `Decidable` instance for `mergeSort`
under a `GExpr.eval` (and `native_decide` is not admitted here) — use `simp` with the unfoldings.
And the `mergeSort` pair lemmas must be SEPARATE lemmas: inlining them lets the surrounding `simp`
consume the ordering hypothesis before the comparison is reached, leaving `omega` blind.

⚠ **BUT IT IS NOT A ONE-LINER, AND HERE IS WHY** — worth knowing before starting. `RotSym.eval`
`mergeSort`s each axis by qubit index, and the ground `cnotGate`/`cczGate` build theirs in a fixed
operand order. So the two agree **only once the indices are concrete enough to compare**: at
symbolic `c`, `t` there is no fact of the matter about which way `mergeSort` puts `Z c , X t`.
That is exactly why this ships as a check over instantiations rather than an unconditional theorem
— the honest statement is per-environment, with a case split on the index order (or a hypothesis
like `c < t`). Do not expect `rfl` to close the `CX` case in general; it closes each *instance*.

---


## ★★★★ THE DIAGNOSIS IS COMPLETE — `injectT` IS A SECOND, LOSSY ROTATION-LOWERING RAIL

**Two passes lower a rotation. One is complete and validated; the other runs first and destroys
its input.**

| | `Descent/LowerRotN.lean` — `lowerRotN` (GROUND) | `Descent/CoherentPPM.lean` — `injectT` (PARAMETRIC) |
|---|---|---|
| π/2 | `[.frame axis]` — a Pauli frame | `.frameP axis` — **agrees** |
| π/4 | `measure (P⊗Z_a) ; measure X_a ; correct [c,c+1] P` — **✅ validated 32/32** | `.frameC r` — **⚠ DELETED by `events`/`eventsIn`, no comment, no counter** |
| π/8 | `.useT ; measure ; .measureSel [c] (c+1) Y_a X_a ; correct` | `prepMagic ; measP ; cond (frameC) ; measP ; cond (frameP)` — **⚠ the `frameC` S-correction DELETED** |
| ≥ π/16 | `headBlock ++ cascTail` | left as `.rot` / `ppmRot` |

★ `measureSel` exists in `PPMStmt` for exactly this: *"the π/8 teleport block's two branches need
corrections differing by a π/4 rotation, which no outcome-affine Pauli frame can express."*
`lowerRotN` uses it. `injectT` reaches for a `frameC` instead — and that is the constructor the
lowering drops.

⚠ NOTE THE CONTRAST: `prepMagic` is ALSO dropped by `events`, but that is **documented and
deliberate** (ground `PPMStmt` records CONSUMPTION via `useT`, not supply, and the comment says to
count draws from the parametric program). The `frameC` drop has no comment, no counter, and no
compensating path. That is the difference between a design decision and a defect.

⇒ **BY THIS REPO'S OWN RULES — one canonical path, delete the second rail by consumer count —
`injectT`'s π/4 and π/8 arms are the rail to remove.**

### THE REPLACEMENT ARM, VALIDATED AND READY (`validate_ppm_clifford_and_magic.py` §6, 32/32)

```
measP (r.axis ++ [anc .z]) -> m[0]
measP [anc .x]             -> m[1]
cond m[0] (frameP r.axis)
cond m[1] (frameP r.axis)
(if r.neg) frameP r.axis
```

★ `PPMSymN` has NO parity condition (`.cond` takes one site; nesting gives AND, not XOR) — but a
Pauli applied twice is the identity, so **two independent `cond`s ARE the XOR parity**. No new
constructor anywhere.

⚠ **ONE UNWRITTEN PRECONDITION**: the ancilla must be `|Y+⟩` — §5 pinned it (`|0⟩` 4/28, `|+⟩`
8/32, `|Y−⟩` 8/32, **`|Y+⟩` 32/32**). `MagicSpecies` has `tState`/`cczState` and **no `yState`**.
Append one AT THE END of the inductive (never mid-inductive), teach `MagicSpecies.pretty` and
`File.lean`'s `prepare` production, and — critically — **do NOT count it in `magicT`**: `|Y⟩` is a
stabiliser state, so `CoherentPPM.lean:610` and `:761` must discriminate on the species instead of
matching `.prepMagic _ _`.

### THEN, IN ORDER

1. Replace `injectT`'s π/4 arm; add the `|Y+⟩` species and its allocation.
2. Regenerate the corpus. **Every `resource` line moves** — a Clifford stops being free. That is
   the point; the current numbers price a program with its Cliffords deleted.
3. Re-run all four gates; `refusalsAt` should drop to 0 (see `frameRefusals`).
4. **Then** the DJ proof, in the CHANNEL column (§9) — not stabiliser, because of magic.

---

## ⚠⚠⚠ START HERE — DJ, AND THE DEFECT IT UNCOVERED

`FormalRV/QParamSpecPPM/DJTransport.lean`. Three of the four pieces of DJ's PPM correctness are
proved; the fourth is blocked on a **defect**, not on missing machinery.

### ✅ Proved

* **`dj_artifact_is_the_compilation`** — `10_DJ.qppm`'s program IS
  `(toPPMSymN djProgC).compileGates.synthesise.injectT`. **Nothing had connected the artifact to
  the circuit `djC_channel` is about**; a spec transported without this is about a look-alike.
* **DJ's error budget is ZERO** — syntactically (`approxSources`), with anti-vacuity
  (`dj_library_does_approximate`: `rzLadder` in the same file DOES approximate).
* **The unitary leg is already covered** — `hGate_denote` (H, explicit phase `−i`),
  `gateRots_denote_applyNat` (X/CX/CCX), `DictBridge` (symbolic → ground).

### ⚠⚠⚠ THE DEFECT: THE GROUND LOWERING DELETES EVERY CLIFFORD

`PPMSymN.events` and `eventsIn` both carry `| .frameC _ => []`, and `injectT` turns EVERY π/4
rotation into a `frameC`. A CNOT is three, an H is three more.

**MEASURED on DJ at `n = 3`: 12 Cliffords in, 0 out.** And the two shipped counters reported it
CLEAN — `refusals` takes a `List Event`, so a dropped `frameC` produces nothing to count, exactly
as a dropped call does. `QParamSpecPPM/Spec.lean` now ships **`frameRefusals`**, the third member
of the pair, so `specPPMCostOK` REFUSES instead of pricing the remains.

★ "A Clifford is free" means zero COST, not zero EFFECT. A frame that is dropped rather than
CARRIED is a frame that was never applied.

### ⚠⚠ AND THE OBVIOUS REPAIR IS IMPOSSIBLE — do not try it

`commutation_is_not_a_parametric_fact` exhibits it: conjugating `P` by the Clifford about `Q` is a
case split on whether they commute, which is an equality test on qubit INDICES — and one symbolic
pair gives OPPOSITE answers at `a = b` and `a ≠ b`. **No parametric `commuteFrames` pass exists.**
Same wall `cczRotsSym` hit; same shape as `Core/PlacementLimit.lean`'s refutation.

### ★★★★ AND THE REPAIR NEEDS **NO NEW IR** — this is the next session's job

Reading the four small `.qppm` files in `QParamSpecPPM/QParamPPM/` answers it. Every one lives in
the fragment the ground layer represents natively (joint Pauli measurements + Pauli corrections),
and `20_ZZmerge.qppm` is a lattice-surgery MERGE. ★ The small `10_DJ.qppm` is **DJ's read-off phase
only** — which is exactly what survives when the big compiled one is lowered. **The compiled
program degenerates into the hand-written one.**

⇒ **A Clifford in PPM is a MEASUREMENT, not a frame**, and both gates DJ needs are already built
and verified in `FormalRV/PPM/Rules/CliffordPPMRules.lean` — `hGadget` (2 measurements vs an `|H⟩`
pair, `hRule_truth_table` by `decide`) and `cnotGadget` (3 measurements, `cnotRule_00/01/10/11`).

**Compile a Clifford to its measurement gadget instead of to `frameC`.** Expressible in the
EXISTING grammar, so no new `PPMStmt`, no `Event` change, no edit to the shared lowering.

### ✅ CAVEAT 1 IS NOW CLOSED — `FormalRV/QParamSpecPPM/CliffordBranches.lean`

The H-teleport correction table is DERIVED (16 entries, all `[propext]`):

    outcome of X_d X_a = −1  ⇒  apply X on b
    outcome of Z_d Z_a = −1  ⇒  apply Z on b

**Both are PAULI corrections**, so both are `when m[k]: frame X q[b]` / `frame Z q[b]` — a
production `20_ZZmerge.qppm` already uses and which the ground layer CARRIES (`frameP` survives;
`frameC` does not). ⇒ **the H gadget is expressible on EVERY branch with no new constructor.**

⚠⚠ AND THAT WORK FOUND A TRAP: `CliffordPPMRules.outputB` reads a generator that still acts on `d`
and `a`, so it returns the **same value on all four branches** — right on one, wrong on three.
`hRule_truth_table` is fine (it is about the `+/+` branch), but anyone EXTENDING it — which a
Clifford compilation must — gets silently wrong answers. Use `effectiveB`, which searches the
generated GROUP for an element that is identity on `d`,`a`.

### ⚠⚠⚠ AND THE SEMANTICS MUST BE THE **CHANNEL** COLUMN, NOT STABILISER

`CliffordPPMRules`' gadgets are verified over `StabilizerState`. As a GENERAL target that is a dead
end: **a distilled `|T⟩` is not a stabiliser state**, so the moment `prepMagic` appears no list of
Pauli generators can represent the state. `injectT`'s own docstring says that is the point.

⇒ Build in the channel column (density matrices / Kraus). It is already substantially there:
`pauliProj_resolution` (measurement), `tChannel_eq_unitaryChannel` + `tBorn_normSq_sum`
(T-injection), `tGadget_outcome1_correction_bridge` (T's outcome correction — the MAGIC ANALOGUE of
the H table above), `injectCCZ`/`cczKraus000_eq_smul_U`, `hGate_denote` +
`gateRots_denote_applyNat` (Clifford leaves), `unitaryChannel_comp` (composition). Full inventory
in `DJTransport.lean` §9.

⚠ DJ is the magic-FREE special case (`dj_program_prepares_no_magic`) — the right first target and
not the last: the primer's `MAJ` in the SAME FILE prepares a `|T⟩`
(`dj_file_carries_magic_bearing_gadgets`).

### ✅ ALL THREE GADGETS ARE NOW VALIDATED IN QISKIT — `.recycle_design/validate_ppm_clifford_and_magic.py`

State vectors + exact projectors, sharing no code with the stabiliser machinery:

| § | result |
|---|---|
| H-teleport, 4 branches × 10 inputs | ✅ **confirms the Lean table** |
| CNOT, corrections **derived**, 8/8 | ✅ `X on t = (Z_cZ_a) ⊕ (Z_a)`, `Z on c = (X_aX_t)` — XOR-parities, i.e. exactly what `PPMStmt.correct` takes |
| **T-injection (MAGIC)**, all 4 branches | ✅ `Z_dZ_anc = −1 → S`, `X_anc = −1 → Z`; Born sums to **1.000000** |
| negative controls | ✅ 25/40 (H) and 24/40 (T) FAIL without corrections |

★★ **§3 CONFIRMS `injectTRot` ON THE NOSE** — `.cond m[0] (.frameC exp=2)` = S, `.cond m[1]
(.frameP r.axis)` = Z. **The emitter's T-injection is correct.**

⚠⚠ **WHICH MAKES THE CLIFFORD DROP WORSE THAN REPORTED:** that S correction is a `frameC`, so the
lowering deletes it on the `m[0] = 1` branch — **half of every T-injection**. The defect is not
confined to compiling H/CX; it breaks the MAGIC path, which is the layer's whole purpose.

⚠ TWO TRAPS PAID FOR: the first version of §3 fixed the ancilla readout to `+1`, testing HALF the
branches while printing a pass — caught only by its own `Born … (want 1)` line reading `0.5`.
**Print the normalisation and say what it should be.** And `python3 - <<'PY'` eats `
` (bit twice,
once truncating the file) — use Write/Edit for source, as this file already warns.

### ★★★ AND THE REPAIR IS ALREADY IN THE TREE — `Descent/LowerRotN.lean`

`lowerRotN` compiles EVERY rotation depth into ground PPM:

    exp = 1 (π/2) -> [.frame axis]                            a PAULI frame
    exp = 2 (π/4) -> measure (P⊗Z_a) ; measure X_a ; correct [c,c+1] P
    exp = 3 (π/8) -> .useT ; measure ; .measureSel [c] (c+1) Y_a X_a ; correct
    exp >= 4      -> headBlock ++ cascTail

⇒ the measurement-based Clifford form **does not need building**. And `measureSel` exists for
exactly the reason `PPMStmt`'s docstring gives — the π/8 block's branches differ by a π/4 rotation
that no Pauli frame can express.

**§5 of the validator confirms the `exp = 2` block: 32/32 branches equal `S|ψ⟩`.**

⚠⚠ AND IT PINS AN UNWRITTEN PRESUPPOSITION: the block consumes a **`|Y+⟩`** ancilla
(`|0⟩` 4/28, `|+⟩` 8/32, `|Y−⟩` 8/32, **`|Y+⟩` 32/32**). `PPMStmt` has `.useT`/`.useCCZ` and **no
`.useY`** — nothing prepares or prices it. Same class `prepMagic` prevents, for `|Y⟩`.

⇒ **THE FIX, precisely:** `injectT` maps π/4 to a single `frameC` that the lowering DELETES;
`lowerRotN` maps it to two measurements + a correction that SURVIVE. Make `injectT` emit what
`lowerRotN` already emits (expressible as `measP`/`cond`/`frameP`), and give `|Y+⟩` a spelling.

⚠ STILL OPEN: the `|H⟩` resource pair has no spelling (`prepMagic` names only `|T⟩`/`|CCZ⟩`) and
needs ancilla allocation; and **`cnotGadget`'s branches have NOT been tabulated the same way — do
that first**, the same way, before using it. Every `resource` line will move, which is the point.

### Two more findings from the same work

* ⚠ **`parse ∘ render` is NOT the identity on terms.** The round-trip gate checks
  `render (parse t) = t`; the other composition collapses `PPMSymN.meas` into `.measP` (both print
  the same line) and re-associates `.app` (rendering flattens it). **`PPMSymN.meas` is therefore
  unreachable on the `.qppm` rail** — two constructors for one concept.
* ⚠ `eventsIn`, `callRefusals`, `frameRefusals` are all `partial def` (the call arm recurses on a
  SUBSTITUTED body), hence **opaque to `rfl`/`decide`** — only `#guard`-style evaluation works. The
  lowering the spec layer actually calls cannot be reasoned about definitionally.

---

## ✅ WHAT THIS SESSION CLOSED (all three gates green, all with negative controls)

Run all three; each ships a self-test that is shown FIRING before any verdict is believed.

```
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmRoundTrip.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmSpecs.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmClauseTransfer.lean
```

### 1. The round-trip (old defect 2) — `a5026413`

`ALL 14 ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t`

It was worse than reported: **14 of 14 failed, not 4.** Three causes, all now fixed.

* ⚠⚠ **`parseCall` returned `[]` as its remaining lines**, so a gadget call TRUNCATED its own
  block — every statement after a call vanished from the parse. `70_Gidney2025` 1158 → 1000,
  `40_Lookup` 138 → 110. **The gadget count stayed exactly right throughout**, which is why the
  emitter's `back.gadgets.length != gs.length` tally never saw it.
  ★ The on-disk text was almost entirely FINE. The bug was in the READER — so every number the
  checker derived by re-parsing was computed on a truncated program.
* Spec bodies were stored from `layout`, which TRIMS, so every spec line came back with its
  indentation gone. Now stored as the RAW line. (Reconstructing from `indentOf` cannot work — that
  is `spaces / 2` and truncates.)
* The emitter copied ten `#` commentary lines out of `70_Gidney2025.prog`'s spec blocks into the
  artifact, where the reader strips them. `Render.lean`'s directive is that a `.qppm` has no
  comments.

**The gate is now the fixpoint `render (parse t) == t`**, which needs no second printer and no
notion of what a difference MEANS.

### 2. The spec checker (old defect 1) — `419a8e33`

`ALL SPECS AGREE WITH THEIR PROGRAMS — 217 units across 14 files` (was 223 problems)

* It tested the RETIRED rule `within == magicT·epsT`. Corrected to `synthEps`.
* ⚠⚠ **It looked for a spelling nothing emits** — `withinOf` split on unicode `within ‖·‖ ≤ `
  while the emitter writes ASCII `within ||.|| <= `, so it found NO bound anywhere in the corpus —
  **and its self-test passed, because the self-test used the unicode spelling too.** The mark is
  one shared constant now and the self-test asserts it against a line lifted from a real artifact.
* Comparison needed **AC normalisation**. `foldE` folds only literal-against-literal, so it cannot
  reassociate; the reader's `seqAll` is right-nested, so a body the emitter counted as `14` comes
  back from the parse as `1+(1+(1+…))`. Same number, different tree, 223 reported differences that
  were not differences. `normE` flattens `+`/`·`, folds literals, sorts, rebuilds. **`-` is MONUS
  and stays opaque** — reassociating it would let a genuinely different count through, and a
  self-test pins that.
* Also now checks the `synthEps` resource key itself; the bound was being compared against a key
  nobody checked.

✅ `within` appears on exactly the 4 `ppmrot`-bearing files and nowhere else — the rule the old
handoff asked for.

### 3. ★ NEW — the clause transfer is CHECKED (transport step 0) — `b7f9edbb`

`EVERY .qppm SPEC IS ITS .prog SPEC, VERBATIM — 217 units`

Every transport argument starts from "the emitter transfers `assumes`/`ensures` verbatim, and that
is correctness, not laziness". **Nothing had ever checked it**, and the transfer is a hand-rolled
line slicer with four skip rules. The checker inverts the emitter's edits and demands equality.
The premise HOLDS. `specBlocksOf`/`srcOf` now live in `FormalRV/QParamSpecPPM/SourceSpecs.lean` so
the emitter and checker cut the source the same way.

### ⚠⚠ AND THE TRANSPORT CEILING IS **128**, NOT 217

Only **128 of 217** units have BOTH an `assumes` and an `ensures`. `specTriple` reads a missing
`ensures` as **`False`**, not as satisfied — deliberately — so the other **89 have no triple to
transport at all**. `30_MeasAdder` (13 units), `40_Lookup` (3) and the entire `ex_` lineage (21)
state **zero** of each. A transport theorem could never discharge them; the `.prog` lane has to
state them first. Do not quote "217 units" as if it were the specified corpus.

### 4. The error budget denotes ZERO (old defect 3, sharper) — `5e25f1d2`

The artifacts write `within ||.|| <= (n·synthEps[j+1])`, a `GExpr`. **`GExpr` is ℕ-VALUED** and
`synthEps[·]` is an array parameter **nothing in the tree binds**.

⚠⚠ **An unbound array parameter evaluates to `0`.** So the clause currently reads `‖·‖ ≤ 0` —
not a missing claim but the claim of **EXACTNESS**, the strongest available, and exactly the one
the error model exists to deny. MEASURED: `n·synthEps[j+1]` at `n=5, j=3` with no arrays bound
evaluates to `0`, and so does `totallyMadeUp[j]` — **a real budget and a typo are
indistinguishable.**

★ And it is a LANGUAGE limit, not an oversight. `SynthError.lean` §3, three axiom-clean theorems:

| theorem | content |
|---|---|
| `synthEps_lt_one` | `π/2^k < 1` for every depth `k ≥ 2` the corpus uses |
| `nat_bound_unsound_or_trivial` | `synthEps k ≤ (m:ℝ) ↔ 1 ≤ m` |
| `zero_is_not_a_bound` | `0` does NOT bound the error, exhibited at `k = 2` |

A natural number is either **UNSOUND** (`0`) or **TRIVIAL** (`≥ 1`, above the operator-norm
diameter, since `‖U−V‖ ≤ 2`). Nothing lies between, because the true value is strictly inside
`(0,1)`. ⇒ **the `within` column cannot be closed inside `GExpr`.** It needs a real-valued clause
bound to §1 `synthEps` or §2 `synthEpsRS`. `CheckQppmSpecs` checks that figure for INTERNAL
CONSISTENCY with the `synthEps` resource key — which it has, and which is a different property
from soundness.

---

## ⚠ NEW FINDING — THE WHOLE PPM SPEC LAYER IS OUTSIDE THE BUILD GRAPH

`FormalRV.lean` imports **neither** `FormalRV.QParamPPM.*` **nor** `FormalRV.QParamSpecPPM.*`.
Nothing in the root graph does. So `QParamPPM/{Ast,Parser,File,Render}` and
`QParamSpecPPM/{Spec,FromQppm,Pins,SynthError,SourceSpecs}` — including `Pins.lean`'s 17 KB of
pins — are built **only when a script happens to ask for them**.

`FormalRV.lean`'s own docstrings state the rule twice: *"an edit to a module no target builds is an
edit CI cannot check"*, and *"an unbuilt suite protects nothing"*.

⚠ AND CI DOES NOT RUN `lake build` AT ALL — `.github/workflows/lean_action_ci.yml` runs six python
`check_*.py` scripts and two `lake env lean` files. Nothing type-checks this layer in CI.

**I did not make this edit**: `FormalRV.lean` had 49 lines of ANOTHER SESSION'S uncommitted work in
it at the time, and committing it would have meant committing their unverified changes. The fix is
two lines at the end of `FormalRV.lean`:

```lean
import FormalRV.QParamPPM.Render      -- pulls Ast/Parser/File
import FormalRV.QParamSpecPPM.Pins    -- pulls Spec/FromQppm; add SynthError + SourceSpecs too
```

⚠ `lake build FormalRV` currently FAILS for an unrelated, pre-existing reason:
`Shor/ProgramAdapters/Semantics/Core/CircGround.lean` is missing `ifLt` alternatives (a `GExpr`
constructor added without updating it) and has six `sorryAx` rejections. Last touched by
`10ae1b4b`, not by this lane. Fix that before wiring anything in, or the new imports will look
like the cause.

---

## Suggested order for the next session

1. **Wire the layer into `FormalRV.lean`** (above) once `CircGround.lean` is fixed, and get a
   `lake build` step into CI. Everything below is unprotected until then.
2. **Decide the `within` column's type.** It cannot stay a `GExpr`. Either it becomes a
   real-valued clause in the spec language, or the artifact stops claiming a bound it cannot
   express. This is a design call for the owner — `SynthError.lean` §3 states the constraint
   precisely and proves there is no third option.
3. **The 89 unspecified units.** They are a `.prog`-lane job, not a PPM one. `30_MeasAdder`,
   `40_Lookup` and all of `ex_` state no `assumes`/`ensures` at all.
4. **Finish the dictionary bridge — `CCX` is the only case left.** `I`/`X`/`CX` are proved in
   `FormalRV/QParamPPM/DictBridge.lean`; `scripts/CheckGateDictionaryBridge.lean` holds all four
   over 38 cases. Closing `CCX` completes `compileGates` against `gateRots_denote_applyNat` and
   with it the chain from `.prog` to the artifact.
5. Quantum control (old defect 5) still blocks `50_Shor` and `ex_Shor`, one site each,
   `ctrl a (embed off (call …))`. Unchanged.
6. `magicCount`'s `call` arm still returns 0 (old defect 6). `PPMCounts.countsWith` supersedes it.

---

## ⚠ Traps — the previous list still applies, plus these

* **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules FIRST.
* **`lake build … | tail` reports TAIL's exit code.** A FAILED build announces "exit 0".
* **A self-test can test a fiction.** `CheckQppmSpecs` asserted its bound reader against a unicode
  spelling nothing emits, so it passed while seeing no bound in the entire corpus. Lift self-test
  fixtures from REAL artifact lines.
* **A tally is not a text.** The emitter's gadget-count gate was blind to a reader that dropped
  every statement after a call. Compare the artifact, not a summary of it.
* **A 223 → 0 drop is the shape of a checker that stopped checking.** Every gate here was
  negative-controlled against the REAL corpus (perturb, run, restore, confirm byte-identical
  restore), not only against synthetic inputs.
* **OTHER SESSIONS ARE EDITING THIS TREE.** Three of my commits landed interleaved with another
  lane's, every corpus `.prog` changed under me mid-session, and `FormalRV.lean` had 49 lines of
  someone else's uncommitted work. `git log -3` before blaming your own change; commit to defend.
