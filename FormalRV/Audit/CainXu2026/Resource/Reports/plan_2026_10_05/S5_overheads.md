# S5 design: non-merge overheads on CainXu2026 (2026-10-05, read-only)

Inputs: the gap report (sections 1, 4, 5, 10) and `attribution_verify.md`; the installed
`CainXu2026.qec` and `.sysprog` stage folders; `compiler/lib/qppm_to_qec/{optional_passes,qec_lowering,rules1,spacelike_pass,spacelike_chain}.ml`;
`compiler/lib/qec_to_sys/{sysc,sysc_expand,sysc_listing}.ml`; `docs/design/QPPM_TO_QEC_PASSES.md` (sections 6 Migration, 8.5, 8.6) and
`QEC_TO_SYS_PASSES.md` (section 4.6a); the old fork's ledger `compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md`.
Model: `S5_overheads_model.py` / `.out` (this folder).

## 0. Facts that change the picture

1. **CainXu's `.qec` is lowered by R1, not by the verified chain.** The `--opt` list contains `reset-read`, which is
   R1-only (`qec_lowering.ml:14-16`, `r1_only`). `reset-read` is inert at k > 1: `rules1.ml:1847` requires
   `c.code.Code.k = 1`, and the installed `.qec` has 0 `prepare |0>`. `autoccz` is also inert at k > 1
   (`autoccz_supports`, `rules1.ml:1636-1641`).
2. **Nothing is read out transversally.** The installed `.qec` has 0 `MeasLogical`. `dead-port-read` is on, but at
   k = 1480 it fires only with `port-read-any-k` (`rules1.ml:735, 1259, 1355, 1478`). So every port readout is a
   24-round `merged1` merge: the fused CX/CZ patch Z readout costs 50.0 ms, and each CCZ-block X readout about 41 ms.
3. **The staged compiler refuses all three of the fork's mechanisms today:**
   - a destructive readout at k ≠ 1 (`sysc_expand.ml:1341-1342`);
   - a record-selected factor, `lsel`, which is what `ccz-twist` produces (`sysc_expand.ml:257-258`);
   - `mergebatch`, which is what `batch` produces (`sysc_expand.ml:1763`).

   These refusals are the guards: enabling any of the three R1 options now stops the staged compile. It does not
   produce a wrong listing.
4. **Toffoli (`qclaPLevel` trip, COMPILED) is 7,030.9 ms.** The CCZ core (3 merges plus 3 overlapped CCZ readouts)
   ends at 2,306.8 ms. Three reserved `when` fix-up arms (a `|+>` prep, 2 merges and a readout) take 4.72 s.
   That is 67 % of the Toffoli and 66 % of the adder.

## 1. Item by item

| Fork item | Canonical equivalent | Status for CainXu | What to do |
|---|---|---|---|
| transversal patch readout | R1+chain `dead-port-read` + `port-read-any-k` (VQEC; Lean `ReadoutPass.veval_readoutPass`, `ReadoutTemplate.readout_observes`) | not selected; the staged compiler refuses MeasLogical at k ≠ 1 | staged: allow a port (`is_port f`, logical 0, its own fresh block) at any k; add a C2 readout template |
| PLUS_FOLD_ROUNDS | none | the 24 reencode rounds after every `prepare \|+>` port are charged (22.8 ms) | new staged opt `fold-port-rounds` (P2) + C2 case + L2 demand rule |
| CCZ_TWIST | R1 `ccz-twist` (R1-only; 64-branch identity checked only by `_scratch/qopt/tests/{ccz,toffoli}_twist_identity.py`) | not selected; the staged compiler refuses `lsel` | staged: record-selected factors as guarded ladder segments + C2 per selector assignment; move the identity test into `compiler/test` |
| QEC_BATCH | R1 `batch` (R1-only) | not selected; the staged compiler refuses `mergebatch` | staged: `mergebatch` = one rounds loop, ladders chained, parents' rounds once; C2 batch template |
| RREF_ENCODER | staged `shallow-prep` (validated by `Css_prep.verify_y_plus` and L1) | not in GE_OPTS | enable it: depth 198,215 → 1,371, so the encoder goes 4.07 s → about 28 ms on the Full machine (MODEL: depth × 20 µs + routes) |
| PLUS_PREFETCH | P6 list scheduling within a segment | the fork measured 0 s on CainXu | do not port; fold removes the rounds it would hide |
| (H gates) | chain `fuse-h` (verified, split frames) | not selected; **R1's `lower_h` is wrong** (`rules1.ml:1544-1545`: two-selector CondFrame = conjunction) | fix R1's `lower_h` (split the frames), or get CainXu into the chain first; never enable it under R1 as is |
| pipeline-carry | R1/QEC `pipeline-carry` | aborts the compile | see section 3: fix the defect; the pass is not applicable at k > 1 |
| parallel-toffoli | R1-only scheduling hint | not selected | skip: forces R1, gains about 0 (operands share LP24 blocks, so the ladders serialise; `unroll-small` already flattens one-trip loops) |
| stream-z | QPPM, multi-code hot/cold | n/a | single code |

## 2. Design

### 2a. `port-read-any-k` through the staged compiler (formalrv-45; 1–1.5 d)
- `sysc_expand.ml` `expand_measure`: replace the `k <> 1` refusal with: k = 1, or (`is_port f`, `fold f.logical = Lit 0`,
  and the block is a fresh port of this scope (`port_of e`)). Keep the uniform-positive-row and band-width checks.
  Ports emit no reencode (`:1354`), so nothing else changes.
- **Soundness.** The block is a port. It holds only logical 0 live; its other k−1 logicals were set by a transversal
  `|+>` or the factory delivery and are never named, because R1 and the chain give each port its own fresh block.
  Measuring every qubit in the row's basis is a joint projective measurement of commuting operators: the
  stabilisers, the target logical, and logicals of dead slots. Marginalising over the dead slots leaves exactly the
  projective measurement of P̄₀ on the live state. The parity over the representative's support is its outcome
  (`ReadoutTemplate.readout_observes`, which is per representative).
- **Guard.** Add a C2 template case: a stabiliser simulation of the readout on a code-space block with logical 0 in
  each eigenstate. It is cheap, and it also closes today's gap at k = 1: C2 covers rounds, merges, families and
  representatives, not readouts. L2 already demands nothing for a port readout (`sysc_listing.ml:665`); L3 orders
  the decode.
- **Lean (formalrv-a4, later).** The pad model (`PadK`) pads unused slots with `|0>`. A port block's unused slots
  are `|+>`, so it needs a `|+>` padding or a trace-out lemma.

### 2b. `fold-port-rounds` (new staged opt, P2; formalrv-45; 2–3 d)
- **Rule.** For `prepare |+> -> P` (PFresh, transversal H), when the next statement that names block P is a merge
  whose extraction has P among its parents for at least `Code.rounds` rounds, emit only the transversal H and drop
  `reencode ~port:true`. Otherwise keep it. The rule is general (any code, any program) and decided syntactically.
- **Soundness (ideal semantics, the scope the compiler is verified in).**
  - `|+>^n` is a +1 eigenstate of every X check and every X̄ (positive X checks are already required at
    `:1484-1489`).
  - The reencode measures the X checks (deterministic) and the Z checks. Every operator the merge then measures
    (the product Z_c Z̄_rep or X̄ X_t, and the parents' checks) commutes with all of these. Commuting projective
    measurements give the same joint distribution and post-state in either order, and repeating one is
    idempotent.
  - After projecting onto Z-syndrome s, the state is P_s|+>^n = X_f|+_L> for every X_f with syndrome s: X_f and
    X_f·X̄ give the same state because X̄|+_L> = |+_L>. So whichever frame the merge's decoder picks from the first
    round is a valid frame, provided it is used for every later outcome on P, as today.
  - Fault distance under noise is outside the ideal scope. Report it; it is the standard surgery initialisation.
- **Guards.** L2 currently demands the reencode census for every PFresh (`sysc_listing.ml:663`). It will **refuse** a
  folded listing until L2 gets the same rule: zero rounds demanded when the next use is a covering merge. That is
  the checker that stops a wrong fold.
- **New C2 case.** Simulate the folded prep followed by the merge. Start the port in the `|+>^n` stabiliser state,
  check that the X checks are deterministic, check that the merge outcome XOR the frame parity from the first-round
  syndrome equals the logical product, and check that the block ends in the code space up to the recorded frame.
- **Mutant controls.** Fold a prep whose next use is not a merge: L2 must refuse. Fold a merge that lacks P as a
  parent: the C2 case must refuse.

### 2c. Twisted CCZ readouts and `mergebatch` in the staged compiler (formalrv-45; 3–4 d)
- **`lsel`.** A factor `Z[..]^c[b]` becomes its ladder segment under `Guard [b]`, inside every repetition of the
  product's ladder. The route stays unguarded (C4: route before every 2q gate), and the merge's rounds run
  unchanged.
  - C2 simulates the template at each selector assignment (at most 2 selectors per twisted product, so 4 cases).
  - L3 must prove that the selector band (ma/mb/mc, the outcomes of the three core merges) is decoded before the
    guarded ladder. This is the decode-after-write it already checks.
  - The L2 census counts the guarded ladder like a guarded merge.
- **`mergebatch`.** One loop of `Code.rounds` repetitions. Each repetition runs every product's ladder on its own
  helper, in program order, then the union of the parents' rounds once. The products commute pairwise (checked
  per selector assignment by C2), so the sequential ladders measure each product exactly.
  - C2 gets a batch template.
  - The "family merges assume distinct blocks" restriction does not arise: the three CCZ blocks are distinct, and
    no data block is touched.
- **The pass itself is R1's** (`rules1.ml:1560-1600`); only R1 implements it. CainXu is already lowered by R1, so
  nothing else in the lowering changes.
  - Move `ccz_twist_identity.py` and `toffoli_twist_identity.py` out of `_scratch` into a dune test
    (`compiler/test/fused_cx.ml` is not run by `dune test`, section 8.9). Nothing may stay hidden in scratch.
  - The chain port and the Lean proof are separate work for formalrv-a4 (4–6 d). `CczAlgebra.fixups_shift` is the
    base, and the twist is a shift of the readouts instead of the data.
- **Language.** The OCaml `.qec` syntax for both constructs exists. The owner approved it on 2026-09-27
  ("selected factors + mergebatch, all as passes, no service").
  - **Needs owner approval:** the additive Lean shared-syntax change (`QParamQEC.Syntax`): a selector on
    `LFactor`, and a semantics for `mergebatch` (section 8.6). No VM change is needed: the lowering uses existing
    sysprog guards, gates and measurements. Still to confirm on a small replay: the VM accepts guarded CZs inside
    a ladder.

### 2d. `shallow-prep` (no code; add it to CainXu's `opts` in `scripts/regenerate_paper_listings.py`)
It is validated per code (`verify_y_plus`) and by L1. Cost: P2 +320 s and a larger listing (`encodeYPlus` 31.5 MB →
about 78 MB, MODEL).

### 2e. `fuse-h`
- **Option A (0.5 d, formalrv-a4, owner OK needed, because `rules1.ml` is the shared production file).** Fix
  `lower_h`: replace `CondFrame([m1;m4],[xq]); CondFrame([m2;m3],[zq])` with four single-selector frames, the
  chain's form. The chain's version is the proved one (`LayoutSoundHadM`/`HadamardGadget`).
- **Option B.** Port twist and batch into the chain, then drop `reset-read` (inert) so that CainXu goes through the
  verified chain. The chain differs from R1 on `fuse-cx` + `fuse-cx-pair` + `fuse-toffoli`, and the chain's output
  has more merges (section 6, Migration), so measure the effect.

In both options, enable `fuse-h` only after the fix. The staged compiler accepts its output: a `|+>` block,
two-factor merges, a single-factor data merge (5 already in the `.qec`), and single-selector frames.

## 3. pipeline-carry
- **Defect.** `spacelike_pass.ml:284`: `apply` catches only its own `Unsupported`.
  `Spacelike_chain.Unsupported("the box has no logical read to clone")` and `Spacelike.Unsupported` escape and
  abort the compile, against the header's "a loop it refuses is left unchanged". `record_need` (`:183`) catches
  all three. The fix is one line: catch all three at `:284`.
- **Not applicable at k > 1.** The trip (`spacelike_chain.ml:227-235`) reads Z of logical 0 of the carried data
  block destructively and resets the whole block to `|+>`. At k = 1480 that destroys 1,479 other logicals.
  - The refusal "no logical read to clone" fires only because no transversal read exists. With `port-read-any-k`
    on, the pass would get past that refusal and emit an unsound trip in the `.qec`.
  - The staged compiler would still refuse it: PLogical prep and a data MeasLogical at k ≠ 1 are rejected at
    `sysc_expand.ml:1341, 1507`. But the `.qec` itself would be wrong.
  - Add an explicit side condition: code k = 1, or the carried block holds no other live logical. Refuse it with
    that message.
- **Effect on CainXu: 0.** Its only candidates are the Cuccaro chains in `cosetPrepFromZero`, which are 0.0036 %
  now. Owner: formalrv-a4. Effort: 0.5 d.

## 4. Effect (MODEL on COMPILED; `S5_overheads_model.out`)
- **Now (one recompile, S1–S4 not done):**
  - fold + transversal readout save 71.4 ms per fused CX/CZ (22.8 ms of prep + 50.0 → 1.4 ms of readout);
  - the twist with batch takes the Toffoli from 7,031 to about 2,400–2,500 ms (×2.8–2.9).
  - Together that is CZ −2.74 %, CX −1.37 %, adder −5.4 to −5.5 %, so ×1.105–1.106: 6.41e7 → about 5.80e7 d.
- **After S1–S4** (merge = 24 r, r = 1.0–1.5 ms; adder 80–85 % of that state):
  - a CX/CZ leg is ×1.69–1.77;
  - a Toffoli is ×3.55–3.77 with batch (×2.5 with the twist only);
  - S5 is about ×2.9–3.2 with batch and ×2.3–2.5 with the twist only.
  - The report's ×1.9 is at the low end. All of this is weak; the twisted batch's span is assumed to be 1.2
    merges.
- **What carries the gain.** About three quarters of S5 is the twist on the adder's Toffolis. Fold and the
  transversal readout make up most of the rest. `shallow-prep` and `fuse-h` act on the word-bit readout
  (0.14 % now, 7.5 % of the residual later).

## 5. Tests (smallest first)
1. **Twist identity as a dune test.** Port the two `_scratch` scripts into `compiler/test`, covering all 64
   branches. Add an R1 `.qec` round-trip of a fused Toffoli with twist and batch at k > 1.
2. **One gadget.**
   - Run `prepare_qec` on a corpus Toffoli program (e.g. the `ShorToffoli` / Cuccaro fixtures) with
     `--code BB18` (k > 1, `PaperInputs/components/CainXu2026Codes/BB18`) and
     `--opt fuse-toffoli,ccz-twist,batch,dead-port-read,port-read-any-k`.
   - Then run `qec_sys_staged --opt shallow-prep,fold-port-rounds` with C2/C4/C5/C6/L1–L3/K on, and a small OCaml
     VM replay.
   - Mutants: swap two selectors (C2 must refuse); fold a non-covered prep (L2 must refuse); drop a twisted
     product (L2 must refuse).
3. **CainXu slice.** Compile `qclaPLevel` and the lookup leaf from the full `.qec` dump. Expected: the Toffoli trip
   goes 7,030.9 → about 2,450 ms, and the lookup CX 1,576.4 → about 1,505 ms. This is the validation of the
   "now" model.
4. **Full recompile** of the whole program (about 3.5 h; one at a time). Nothing is pruned.
