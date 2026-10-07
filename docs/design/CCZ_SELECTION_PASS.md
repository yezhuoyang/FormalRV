# Toffoli through one `|CCZ>` state: the selection rule `S-CCZ`

Status (2026-10-02): plan. The owner chose this as the first general optimization pass of the
`.prog` → `.qppm` front end (`docs/design/PROG_TO_QPPM_PASSES.md`). The plan comes from a
read-only study of the tree; importer counts are from a scan of `import` lines, and no build was
run.

Status (2026-10-04):

- **Stage 1 (OCaml).** `progc --ccz` on a private copy of the compiler
  (`compiler/_scratch/ccz-ocaml-20261004`). Without the option all 22 artifacts are
  line-identical to the stored ones. With it all 22 compile. Per Toffoli, `N_T` goes from 7 to 1
  and `N_L` drops by 11. The changed count functions:
  - GE2021: `cuccaroMAJ`, `cuccaroUMA` (68 → 57 and 7 → 1), `unaryQROMSegCoh`, `powerProduct`;
  - CainXu2026: the same, plus the four `qcla*` levels;
  - Gidney2025: `gidneyFirst`, `gidneyInterior`, `gidneyLast`, `powerProduct`.
- **Stage 4 (the exact capsule): proved and installed (2026-10-04 evening, uncommitted)** in
  `FormalRV/QParamPPM/CczTeleport/`, 9 modules, no `sorry`; the targeted lake build is green.
  - `Prep`: the preparation `H, H, CCX, H` on clean sites is the `|CCZ⟩` insertion.
  - `Kraus`: one branch of the template is `CCZ` times the ancillas' readout states. This is
    `CczAlgebra.ccz_teleport` and `fixups_shift`, carried to padded gates by `WireBridge`
    (`rv_wireOp`: the bit reversal takes `wireOp` to `pad_u` for every `2 × 2` matrix).
  - `Block`: the three quarter gadgets of a fix-up multiply to `e^{iπ/4}·CZ`, so the block is `CZ`
    followed by their junk.
  - `BranchSteps`, `ControlSteps`: the measurement, frame, block and doubly controlled frame steps
    on branch sums.
  - `Capsule.ccz_channel`: on every input clean on the template's records, reset records and
    gadget resources, the template is `CCZ` on the data followed by `cczJunk`. `cczJunk` acts on
    the sites, the records and the gadget wires only.
  - `Invis.invis_cczJunk`: `cczJunk` is invisible to data observables on every input. Each branch
    has weight 1/512, its ancilla states have norm 8, and there are 64 branches. A record-clearing
    step before the reset makes this hold for all inputs; on the admitted inputs that step is the
    identity.
  - `Ideal.ccz_ideal`: the ideal semantics of P3's seven rotations (`cczRotsSym`) is conjugation by
    the same `CCZ`.
- **Next:** stages 2 and 3 (the `cczTel` template in P5 and P6; the ground meaning of
  `prepare |CCZ>` on three sites, with three resets, in `ToCirc` and `ScopedCalls`). Then the
  located-noise admission, which today refuses `|CCZ>` (`LocatedAdmit`, `LocatedIdeal`), and the
  leaf rule (stage 5): a `RotsSound` for a seven-rotation block, from `ccz_channel`,
  `invis_cczJunk` and `ccz_ideal` through `OCapsule.of_exact_unitary`.

Status (2026-10-06): stages 2–6 done for `S-CCZ`; a second window rule `S-CCX` installed; CainXu2026
switched to `S-CCX`.

- **`S-CCX`.** The window is the whole Toffoli `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` (four
  positive quarters, as P3 writes `H_t`). Its template `ccxTel` is the `|CCZ>` teleportation
  conjugated by `H` on the target. The target couples through `M(X_t Z_z)`, its frames are `X_t`,
  and the fix-ups `CZ(b,t)`, `CZ(a,t)` become `CNOT(b,t)`, `CNOT(a,t)`, written joint quarter first
  (the order R1's fused-CX pattern reads). It uses 12 sites and 24 records, like `cczTel`.
  - OCaml: `Pass_select.match_ccx`, `Ppmc.ccx_tel`, option `progc --ccx`; the unit table
    `Progc.uses_ccx` turns it on for CainXu2026 only.
  - Lean: `Rules.matchCcx`, `Tmpl.ccxTel`, `Allocation.ccxTelAt`; `selectRunF ccz ccx` tries `S-CCX`
    first.
- **Proofs.** All with standard axioms, no `sorry`.
  - `QParamPPM/CczTeleport`: `CcxCapsule.ccx_channel`, `CcxIdeal.ccx_ideal` (the six-step window
    is `CCX` up to phase, via `ToffoliAlgebra.quarter_ccz`), `HConj` (conjugation by `H` on one
    wire, closed under sequencing, measurement and fresh commands).
  - `Descent/Passes/CczLeaf`: the leaves `rotsSound_ccz`, `rotsSound_ccx`, and the pass chain with
    both options. `compileKW ccz ccx`, `compile_sound_at_with`, the located-noise data condition,
    `LibCompiledW`, the endpoints `ground_endpoint_synth_with`, `CliffordT.ground_endpoint_ct_with`
    and `groundOKB_of_admitted_with`, and no-reuse.
  - The gadget-row lane (`GadgetRow`, `GadgetRowGiven`, `LibRows`) takes the options. The old
    theorem names are the `false false` corollaries, so GE2021 and Gidney2025 are unchanged.
- **CainXu2026.** The artifact is `compileKW false true` of the source: the kernel pins in
  `ArtifactIsTheCompilation` cover every gadget body and the program body. `|T>` preparations go
  from 78 to 8 and `|CCZ>` from 1 to 11. Downstream, R1 already fused these Toffolis, so the `.qec`
  is unchanged in counts: 287 merges, 11 `|CCZ>`, 22 `|Y+>`.
- **Not switched.** Gidney2025 waits for its owner's final results. GE2021 needs the `|AutoCCZ>`
  form (`S-ACCX`), which is next.

## 1. What changes

Today `CCX(a,b,t)` is `H t · ccz(a,b,t) · H t`, and `ccz` is seven depth-3 rotations. P5 selects
each as an `Inject` template: one `|T>` state and two conditional `|Y+>` corrections. The audited
papers consume one `|CCZ>` state per Toffoli instead.

The pass is a P5 window rule, off by default. P3 and P4 are untouched. `d` is the run's
distinctness list, and `ccz(a,b,c)` is the seven-rotation table of `PROG_TO_QPPM_PASSES.md` §3.3.

```
────────────── [S-Nil]          r ⇒S t     d ⊢ rs ⇒S* ts
d ⊢ [] ⇒S* []                   ───────────────────────── [S-One]
                                d ⊢ r :: rs ⇒S* t :: ts

ccz ∈ opts     d ⊢ a≠b, a≠c, b≠c     d ⊢ rs ⇒S* ts
────────────────────────────────────────────────────── [S-CCZ]
d ⊢ ccz(a,b,c) ++ rs ⇒S* CczTel(a,b,c) :: ts
```

- The function `selectRun opts` is leftmost-greedy with `S-CCZ` first. Without the option it is
  `map select`.
- The relation is non-deterministic (`S-One` always applies), which suits translation validation.
- **Contract:** on fresh clean sites, `CczTel(a,b,c)` realises `Π ccz(a,b,c) = CCZ` exactly.
- The group is contiguous after P4: the merge only keeps a rotation, lowers it in place, or deletes
  it with its partner, and it never merges at depth 3 (`ppmc.ml`, `merge_rots_aux`). Lean confirms
  it for one Toffoli (`QParamSpecPPM/LocalGateMergeForms.lean:13-24`). Soundness does not depend on
  contiguity; only the firing rate does.

Why not a non-rotation leaf in RotIR: it breaks `Run.rots : List RotSym`, `dict_gate`,
`mergeRun_is_flush_merge` and the admission `check`/`merged` every endpoint uses.

## 2. The template

Data `a, b, c`; three fresh sites `s, s+1, s+2` hold `|CCZ>`.

```
prepare |CCZ> -> anc[s]
measure Z q[a] Z anc[s]   -> m[k]
measure Z q[b] Z anc[s+1] -> m[k+1]
measure Z q[c] Z anc[s+2] -> m[k+2]
measure X anc[s] -> m[k+3]   measure X anc[s+1] -> m[k+4]   measure X anc[s+2] -> m[k+5]
when m[k+3]: frame Z q[a]    when m[k+4]: frame Z q[b]    when m[k+5]: frame Z q[c]
when m[k]:   cz(b,c) at (s+3, k+6)
when m[k+1]: cz(a,c) at (s+6, k+12)
when m[k+2]: cz(a,b) at (s+9, k+18)
when m[k]:   when m[k+1]: frame Z q[c]
when m[k]:   when m[k+2]: frame Z q[b]
when m[k+1]: when m[k+2]: frame Z q[a]
```

`cz(u,v) at (s,k)` is three `Quarter` templates: `(−,Zu)` at `(s,k)`, `(−,Zv)` at `(s+1,k+2)`,
`(+,ZuZv)` at `(s+2,k+4)`.

The correction table: with outcomes `m_i` of `Z_qi Z_ai` and `x_i` of `X_ai`, the data receives

`CCZ · CZ(b,c)^m1 · CZ(a,c)^m2 · CZ(a,b)^m3 · Z_a^(x1 ⊕ m2·m3) · Z_b^(x2 ⊕ m1·m3) · Z_c^(x3 ⊕ m1·m2)`

up to a global sign. Every factor is diagonal and self-inverse, so the corrections are those
factors. The operator identities are already proved in Lean (`Compile/Passes/CczAlgebra.lean`:
`ccz_teleport`, `cz_diag3`, `fixups_shift`, `tRots_ccz`), and R1 records the same table as checked
on all 64 branches (`compiler/lib/rules1.ml:1371-1379`).

Demand of one Toffoli's CCZ part:

| | Seven `Inject` | `CczTel` |
|---|---|---|
| Ancilla sites | 21 | 12 |
| `m` records | 34 | 24 |
| Magic states | 7 `|T>` | 1 `|CCZ>` |
| `N_L` | 44 | 33 |
| `N_T` | 7 | 1 |

## 3. What exists, and the one expensive step

- **Exists at source level:** the species (`Qppm_ast`, `QParamPPM/Ast.lean`), parser, printer, the
  resource column (charged to `magic`), the noise class (`pT`), instantiation. The `.qec` lane
  already reads a source `prepare |CCZ> -> anc[s]` as three sites `s, s+1, s+2`.
- **Refused by the ground semantics:** the scoper (`QParamPPM/ScopedCalls.lean:76`) and
  `prepCirc`/`allocCircAt` (`QParamPPM/ToCirc.lean:253-259`) return `none` for `cczState`. P6's
  `claims` gives one site per preparation.
- **The expensive step** is giving `prepare |CCZ>` a ground meaning (three sites, three resets,
  `H³` then CCZ). `ToCirc` has 1,722 transitive importers, among them the three
  `CliffordTChecks` (about 25 minutes each). The edit must replace only the `none` arms, so every
  existing artifact keeps its meaning (none contains a `|CCZ>` today).

## 4. Stages

| # | Step | Size | Rebuild |
|---|---|---|---|
| 0 | Install `GroundMixed` (its `RotsSound` interface is what the leaf rule needs) | 474 lines, proved | leaf module |
| 1 | OCaml: window rule in `pass_select.ml`, template in `ppmc.ml`/`pass_alloc.ml`, three-site claims in `ppm_ssa.ml`/`qppm_scope.ml`, `progc --ccz`, tests | ~250 | none |
| 2 | Lean syntax: `Tmpl.cczTel`, `SelectRun`/`selectRun`/`selectRun_iff`, `cczAt`, `claims`, `inst_fits`, `compileWith*`; pin one small unit | ~450 | 85 modules |
| 3 | Core semantics: `inlineAt`, `prepCirc`, `allocCircAt`, `mWidth`, repairs | ~60 + 100–300 | 1,722 modules |
| 4 | Exact capsule: preparation, teleport, conditional CZ fix-ups, junk invisibility | 1,500–2,500 | new modules |
| 5 | Leaf rule: `scopeL_cczTel`, `rotsSound_ccz`, generalised accumulator, `_with` endpoints | ~900 | ~60 modules |
| 6 | Counts: `free_cczTel`, `inlineAt_count` repair | ~60 | small |
| 7 | Per paper: regenerate, restate the pin, switch endpoints, re-check the noise pins | ~100 each | per paper |

The pass stays optional throughout. `compile`, `compileK` and `compileGadgets` keep their text;
`compileWith {}` equals them, so `ArtifactIsTheCompilation` holds for a paper until its artifact is
regenerated with the option.

## 5. What moves in the paper artifacts

- **Bodies:** `cuccaroMAJ`, `cuccaroUMA`, `powerProduct`, `unaryQROMSegCoh` (GE2021 and CainXu2026);
  the four `qcla*` levels (CainXu2026); `gidneyFirst`, `gidneyInterior`, `gidneyLast`,
  `powerProduct` (Gidney2025).
- **Numbers:** the resource rows of those gadgets and their callers, the `NL_*`/`NT_*` functions,
  `N_L`, `N_T`, the loop pitches and footprints. `E`, `synthBits` and `tSynth` do not move.
- **Not affected:** `Audit/*/Resource/**` reads the `.prog` files.
- **Affected, older lane:** 55 modules of `Audit/CompilationApproximation_2026_09_05` read the paper
  `.qppm` files, and that lane's resource checker refuses CCZ bodies.
- **Downstream:** the `.qec` and `.sysprog` artifacts derive from the `.qppm`. With a source-level
  CCZ the `.qec` lane's own `fuse-ccz` matcher no longer fires; its behaviour on paper-sized
  artifacts is untested.

## 6. Open decisions

- **Resource column.** `magic` would count CCZ states beside T states. A separate column changes
  the row grammar. Default taken here: keep the four columns for the first switch and document the
  meaning.
- **Noise rate.** A CCZ state is charged `pT` today. A separate rate changes the noise header.
  Default: keep `pT`.
- **Older lane.** When a paper's canonical artifact switches, its
  `CompilationApproximation_2026_09_05` readers must point at a frozen copy or be retired.

## 7. Risks

- The wall-clock cost of rebuilding 1,722 modules is not measured.
- Stage 4 is the bulk of the proof work: the bridge from the allocator's measurement commands to
  the `CczAlgebra` operator forms is new.
- Scoper keys are syntactic: `a+1` must match after instantiation. This is fine at ground level and
  untested for the symbolic scoper.
