# Toffoli through one `|CCZ>` state: the selection rule `S-CCZ`

Status (2026-10-02): plan. The owner chose this as the first general optimization pass of the
`.prog` → `.qppm` front end (`docs/design/PROG_TO_QPPM_PASSES.md`). The plan comes from a
read-only study of the tree; importer counts are from a scan of `import` lines, and no build was
run.

Status (2026-10-04):

- **Stage 1 (OCaml).** `progc --ccz` on a private copy of the compiler (the option is now in
  `compiler/bin/main.ml`). Without the option all 22 artifacts are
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
  `invis_cczJunk` and `ccz_ideal` through `OCapsule.of_unitary`.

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
  `prepCirc`/`allocCircAt` (`FormalRV/QParamPPM/ToCirc.lean`) return `none` for `cczState`. P6's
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

## 8. `S-ACCX`: the Toffoli through one `|AutoCCZ>` state (design, 2026-10-07)

GE2021's adder uses the auto-corrected CCZ state of Gidney & Fowler 2019 (arXiv:1905.08916;
GE2021 main.tex 773–775). Today only the unverified `.qppm` → `.qec` rule R1 builds it
(`Rules1.lower_autoccz`), and GE2021's `.qppm` still spends seven `|T>` states per Toffoli. The
owner approved two language additions for it: `prepare |AutoCCZ> -> anc[s]` and the negated guard
`when !m[k]:`.

**Goal.** GE2021's Toffoli becomes one proved template at the `.qppm` layer. The downstream `.qec`
is unchanged in counts: a private OCaml measurement gave 115 merges, 8 `|AutoCCZ>`, 16 `|Y+>` and
183 readouts, the same as today.

### 8.1 The template

The window is the S-CCX window: `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)`, four positive
quarters. The template `accxTel(a, b, t)` uses 9 sites and 18 records. In time order:

1. `prepare |AutoCCZ> -> anc[s]`. Sites `s, s+1, s+2` are the CCZ state `x, y, z`. Each possible
   fix-up has a routing pair: `(s+3, s+4)` for `(b,t)`, `(s+5, s+6)` for `(a,t)`, `(s+7, s+8)` for
   `(a,b)`. Each pair is prepared as `CZ|++>`, then CNOT-linked from its two state qubits (state
   qubit = control).
2. The surgeries `M(Z_a Z_x) -> m0`, `M(Z_b Z_y) -> m1` and `M(X_t Z_z) -> m2`; then `x, y, z`
   are read in `X` (`m3 m4 m5`).
3. The frames `Z_a^m3`, `Z_b^m4`, `X_t^m5`.
4. For each pair `(u, v)` with choice record `c` (`m0` for `(b,t)`, `m1` for `(a,t)`, `m2` for
   `(a,b)`):
   - `when c:` read both sites in `Z` (`z1`, `z2`), with frames `u^(z2 + p_v)` and `v^(z1 + p_u)`;
   - `when !c:` read both sites in `X` (`x1`, `x2`), with frames `u^x1` and `v^x2`.

   Here `p_u` is `u`'s own surgery record.
5. The doubly guarded frames, as in `ccxTel`.

The fix-ups are measurement bases chosen after the decode; no Clifford touches the data. The OCaml
template was first written in a private copy of the compiler; it is now `Ppmc.auto_ccx`
(`compiler/lib/prog_to_qppm/ppmc.ml`).

### 8.2 Why it is `CCX`: the proof route

The template is the S-ACCZ template (target coupled through `Z_z`) conjugated by `H_t`, so the
target step reuses the S-CCX layer (`HConj`, `HRel`) unchanged. The ideal side is `ccx_ideal`
unchanged, because the window is the same. Only the channel of the template is new.

- **Pair lemma.** A linked pair on state qubits `(y, z)` is `Σ (-1)^((p⊕y)(q⊕z)) |p q>/2`.
  - Reading it in `Z` with outcomes `(z1, z2)` multiplies the state by the phase
    `(-1)^(yz) (-1)^(z1·z) (-1)^(y·z2)`: a `CZ(y, z)` plus two `Z` frames.
  - Reading it in `X` with outcomes `(x1, x2)` gives `(-1)^(y·x1) (-1)^(z·x2)`: frames only.

  One branch of the pair reading is therefore a diagonal phase on the CCZ state's qubits, times a
  junk state on the pair sites.
- **Commuting the readings.** The pair readings act on wires disjoint from the `X` readouts of
  `x, y, z`. Per outcome branch, all the steps are projectors on disjoint wires, so they commute.
  The proof moves the pair readings before the `X` readouts.
- **Phase-state teleport.** `CczAlgebra.ccz_teleport` is proved for `|CCZ>`; its proof only uses
  the diagonal phase `cczPhase`. Generalise it to any phase state `Σ φ(p,q,r) |pqr>/√8`: the
  surgeries and readouts send it to `diag3 (φ(p⊕m0, q⊕m1, r⊕m2))` on the data. The S-CCZ statement
  becomes the corollary at `φ = cczPhase`.
- **Auto shift.** The analogue of `fixups_shift`, a pure Boolean identity on `diag3`. The pairs'
  phases, shifted by the surgery records, together with the frames, give `CCZ` up to a global sign:
  `CZ(y⊕m1, z⊕m2) = CZ(b,t) Z_b^(m2) Z_t^(m1)`, which is where the `p_u`, `p_v` frames come from.
- **Capsule.** On clean sites and records, the template is `CCX` on the data, followed by a junk
  map on its sites and records. The junk is invisible to data observables (the
  `ccx_channel`/`invis_ccxJunk` pattern). The pair junk is a product of normalised single-qubit
  states, so the weight count matches the CCZ one.

New Lean modules, estimated 1,000–1,800 lines:

- in `QParamPPM/CczTeleport/`: `AutoPrep` (the 9-site preparation circuit is `|CCZ>` with linked
  pairs), `AutoPair`, `AutoTeleport` (phase-state teleport and auto shift), `AutoCapsule`
  (`accx_channel`), `AutoFacts`;
- in `Descent/Passes/CczLeaf/`: `AccxText`, `AccxAlloc`, `AccxChannel`, `AccxSound`
  (`rotsSound_accx`), plus a branch in `Mixed` and in `LocW`.

### 8.3 Language: two new `QParamPPMAST` constructors

- `prepAutoCcz (a : GExpr)`, printed `prepare |AutoCCZ> -> anc[a]`.
  - Ground meaning: the 9-site preparation circuit (three resets for the CCZ state as today, six for
    the pairs).
  - Claims 9 sites; the scoper binds `a … a+8`.
  - It is a constructor, not a new `MagicSpecies`. Several places test `sp = .cczState` to decide
    the site count, and a new species would silently fall through those tests with the wrong count.
    A constructor makes every match handle it.
- `condNot (c : CSite) (body)`, printed `when !c:`.
  - Ground meaning, with existing `Circ` steps only: `X w; cif w body; X w` on the record wire `w`.
  - Side condition: `body` neither writes nor reads `c`. The located admission checks it
    syntactically. `S-ACCX`'s branch bodies satisfy it.
  - The rejected alternative was positive guards plus an extra `X` readout, which reads a patch
    already destroyed downstream.
- **Cost.** About 91 files name `QParamPPMAST` constructors in their matches or inductions: 15 in
  `Descent/Passes`, about 40 in `Compile`, 1 in `Audit`. Each exhaustive match or listed induction
  gets two arms. The Lean surface parser (`FromQppm`) reads both forms. One full rebuild.

### 8.4 Pass option

`S-CCX` and `S-ACCX` match the same window and are alternatives. Replace the flag `ccx : Bool` by a
three-valued Toffoli form `tof : TofForm` (`off | plain | auto`), giving `selectRunF ccz tof`. The
CainXu pins become `compileKW false .plain`, a mechanical re-pin inside the same full rebuild. The
OCaml unit table: `uses_tof "CainXu2026" = Plain`, `uses_tof "GE2021" = Auto`.

### 8.5 Downstream

- **R1 (`.qppm` → `.qec`).** R1 needs three changes:
  - a `CondNot` guard arm (negate);
  - guard-aware destructive-read consumption: a port consumed under `when s` stays readable under
    `when !s`;
  - the `anc_lookup` disjointness fallback, which formalrv-54 carries on branch `r1-fan-blocks`.

  All three are private and measured. They belong to the R1 lane and are installed with its
  owner's agreement.
- **GE2021 `.qec` and `.sysprog`.** formalrv-92 regenerates them and runs the VM. Switch rule: the
  `.qec` counts must not exceed today's.
- **VM.** It already has the `|AutoCCZ>` factory service (`factory_autoccz`).

### 8.6 Stages

| # | Step | Size | Notes |
|---|---|---|---|
| 1 | Capsule (8.2), in scratch | 1,000–1,800 lines | independent of the AST; starts first |
| 2 | AST: `prepAutoCcz`, `condNot`; ground meaning, claims, scoper, printer and parser; all matches | ~91 files | one full rebuild |
| 3 | Leaf `rotsSound_accx`, `TofForm`, the `Mixed`/`LocW` branches, located admission, counts | ~600 lines | with stage 2's rebuild |
| 4 | OCaml: `AutoCczState`, `CondNot`, `Ppmc.auto_ccx`, unit table; `progc --check` | from the private copy | 21 units identical |
| 5 | GE2021: regenerate the `.qppm`, re-pin the GE2021 Compilation files (as for CainXu), targeted build; R1 and 92's `.qec`/VM | per paper | owners: R1 lane, 92 |

The estimate is 3–5 days. Stages 1 and 2 can run in parallel; stage 2's rebuild takes the shared
lake slot.

### 8.7 Risks

- The 91-file AST change is mechanical but needs a full rebuild, which takes hours.
- The commuting step (pair readings before the `X` readouts) needs a lemma about the branch-sum
  form, not the step-by-step form used in stage 4.
- `condNot`'s side condition must be checked by the located admission, or a body that reads its own
  guard would get the wrong meaning.
- R1 coordination: GE2021 cannot switch until R1 accepts `when !` and 92 regenerates the `.qec`.

### 8.8 Status (2026-10-08)

- Stage 1 (capsule) and stage 2 (AST) are installed. `QParamPPM/CczTeleport/Auto*` proves the template is `CCZ`
  then junk (`auto_channel`), `CCX` then junk through `X_t` (`auto_ccx_channel`), and that the junk is invisible
  and local (`invis_autoJunk`, `invis_autoJunkX`, `autoJunkX_supp`). Every branch of the 4096 weighs `1/4096`.
- Stage 2 is the constructor form of 8.3; the private OCaml copy uses a magic species with the same text.
  For now `condNot` is a leaf of `Instrument.evalBody`, the hygiene check refuses it, and the located
  admission, located noise and allocated normalization refuse both constructors. Stage 3 lifts these.
- Stage 3 also changes the scoper: a guard whose body prepares nothing keeps the bindings made before it.
  Today every guard drops them, and the S-ACCX text reads its pair sites after guards.

### 8.9 Status (2026-10-08, stage 3)

- The scoper keeps the bindings made before a guard when the guard's body prepares nothing and reads an
  ancilla (`ScopedCalls.readsAnc`). Every existing template keeps its stated output map.
- The readout frames of `m3 m4 m5` come last in the S-ACCX text, after the doubly guarded frames, so the
  pairs read their sites through the earlier guards. The capsule follows the same order
  (`AutoBody.autoKI_heads`); its statements are unchanged.
- `ccx : Bool` is replaced by `tof : TofForm` (`off | plain | auto`). `Tmpl.accxTel` uses 9 sites and 18
  records. The leaf rule `CczLeaf.AccxSound.rotsSound_accx` is proved.
- In this commit the pass-chain theorems still restrict `tof ≠ .auto`; stage 3b lifts the restriction
  (located admission and noise for `prepAutoCcz` and `condNot`).

### 8.10 Status (2026-10-08, stage 3b and OCaml)

- The located admission and located noise cover `prepAutoCcz` (9 sites; one magic location at rate `pT`,
  as for `|CCZ>`) and `condNot` (`X w; when w; X w`, the flips carry no location). `LocW.accx_DOK` gives
  the data condition of the S-ACCX text. The `tof ≠ .auto` restriction is gone; `Mixed` has an `.auto`
  branch through `rotsSound_accx`.
  The allocation facts of the negated guard are in `AllocatedNormalization` (`condNot`, `condNot_inv`).
- Still refused: `AllocatedNormalization.runFragment` and `LogicalNoise.NoisyAs`.
- OCaml: `progc --accx` selects S-ACCX (`Ppmc.auto_ccx`, readout frames last). The default is unchanged
  (`progc --check`: 22 line-identical).
- GE2021 is not switched yet. R1 (`.qppm` → `.qec`) has no `CondNot` case, and the switch rule needs
  formalrv-92's `.qec` merges to be at most today's.

### 8.11 Status (2026-10-08, GE2021 switched)

- GE2021 compiles with S-ACCX (`progc` unit table: `GE2021 = TofAuto`). Its `.qppm` holds 3 `|AutoCCZ>`
  windows (2000 lines, was 2204). The Lean pins (`ArtifactIsTheCompilation`, `PrintedSpec`, `EndToEnd`,
  `GadgetRows`) use `compileKW false .auto`, so the window is proved at the `.qppm` level with explicit E and L.
- R1 support for `when !` (caad2311) was reviewed adversarially by formalrv-92. R1 also emits each routing
  pair as per-readout complementary pairs (`split_qec_pairs`), the shape the staged `.sysprog` compiler
  takes. The resulting `.qec` has every instruction count of the previous one (merges 6/104/8, measure 183,
  prepare 176, magic unchanged). formalrv-92's staged compile on the title machine gives the same
  runtime (13.618 d) and qubits (15,657,397), with all 62 per-gadget contracts identical. The VM verdict
  waits on the VM fixes in progress.

### 8.12 Status (2026-10-08, Gidney2025 switched)

- Gidney2025 compiles with S-CCX (`progc` unit table: `Gidney2025 = TofPlain`). Only the bodies of
  `gidneyInterior`, `gidneyLast` and `powerProduct` change, each Toffoli now one plain `|CCZ>` window;
  the 53 gadget names are unchanged. Every `.spec.qppm` `resource` line shrinks (magicT 7 T to 1 CCZ per
  Toffoli). The stage is 3221 lines (was 3371).
- The Lean pins (`ArtifactIsTheCompilation`, `ArtifactMeansSource`, `ArtifactMeetsSpec`, `PrintedSpec`,
  `EndToEnd`, `GadgetRows`) use `compileKW false .plain`; the RSA-2048 paper-point theorems are rebuilt on it.
- The paper-root Gidney2025 `.qec` and `.sysprog` stages are stale against this `.qppm`; formalrv-70
  regenerates them (with the cold point) after the compiler speed-ups land.

### 8.13 Status (2026-10-08, the pass chain)

- The OCaml pass chain (`prepare_qec` without `--r1`/`--opt`) lowers `when !m` and `|AutoCCZ>`:
  L4 `CondNot` selects `WhenNot` (or `CondFrameNot` for a frame), S6 resolves the read as for `when`,
  S7 prints the guard on `Qec_ast.negate` of the selector. GE2021's `.qppm` lowers to a `.qec`
  byte-identical to R1's (no options), which the reader and the staged compiler's P1 admission accept.
  The corpus oracle (`--chain`) agrees with R1 on 48/77/32 programs.
- `prepare_qec` prints that such a program is not verified end to end
  (`Qec_lowering.s_accx_status`): in Lean, `Instrument.evalBody` runs `condNot` and `prepAutoCcz` as leaves
  and the canonical source algebra (`CanonicalPreparation.sourceLeaf`) refuses both, so L4 (`Selects`) has
  no rule for them. The `.qec` syntax has `MagicKind.autoCczState` (nine blocks, `request_magic` state 2);
  `CSel` has no negation yet.
- With `dead-port-read`, the chain refuses the S-ACCX routing pairs (a port read out in `when m` and again
  in `when !m`), where R1 reads out both arms.
- `PaperInputs/GE2021/program.qec` is the chain's output (byte-identical to R1 without options), and
  `scripts/check_paper_generation.py` passes on all three papers and the GE2021 `.qec`.

### 8.14 Status (2026-10-09, Gidney2025 switched to S-ACCX)

- Owner decision 2026-10-09 (formalrv-e1): `progc`'s table compiles Gidney2025 with `TofAuto`. The `.qppm` has
  the same 52 gadgets; the three windows (`gidneyInterior`, `gidneyLast`, `powerProduct`) consume `|AutoCCZ>`.
  `gidneyFirst`'s Toffoli is not matched (its depth-1 `Z_t` is merged away upstream) and stays seven `|T>`.
- The Lean pins use `compileKW false .auto`; `FormalRV.Targets.Gidney2025` and `SpecText` are green (5,400 jobs).
- The chain now reads both arms of a routing pair out under `dead-port-read` (`35e1e3df`, `Lower_resolve.arm`):
  the arms are exclusive, so a port consumed in one is live in the other, as R1 reads out both.
- Measured on the cold point: 28.42 d → 19.21 d with the transversal readouts and `peel-first`
  (`FormalRV/Audit/Gidney2025/Resource/Reports/GAP_ATTRIBUTION.md` §6).
- Correction to §8.13: Lean's `MagicKind` (`FormalRV/QParamQEC/Syntax.lean`) now has `autoCczState`; the patch
  that added it was applied, which was the first step of the proof below.

#### Open: the Lean L4/L5 proof for `when !` and `|AutoCCZ>` (estimated 7-10 days; owner decision 2026-10-08)

1. Source semantics: `condNot` structural in `Instrument.evalBody` (out of `IsLeaf`), and a nine-site canonical
   carrier for `|AutoCCZ>` (PreparationStates, Tensor, CanonicalDelivery).
2. L3/L4: the Desugar congruence; VQEC nodes `guardNot`, `condFrameNot` and the AutoCCZ preparation;
   `Selects`/`select`/`select_iff` and the SelectSound cases; congruence arms in the readout and fuse passes.
3. `CSel.not` in the `.qec` syntax (readers, printer, KernelEq) and the `QecSemantics.selector` arm
   `| .not c => (selector env s c).map (!·)` (formalrv-70's file).
4. L5: `Lays`, `Resolves` and `Allocates` rules, then Bridge, Split, Derive, Sound (as `simK_guard`, and
   `simK_prepare` over nine blocks), Main, AllocationSound, Conv, Validate and Certify, with the M twins.
5. Delivery: `EncodingInstance` for `|AutoCCZ>`, and in LayoutSim's `Encoding` a law `deliverAuto`: delivering
   `.magic .autoCczState` on blocks b..b+8 is additive and maps `encodeDensity V R` to the encoding of
   `prepW` of `autoKet` on the nine ancilla wires, where (sites x y z p1 q1 p2 q2 p3 q3, as
   `ToCirc.prepAutoCirc`)
   `autoKet v = (1/8)·(sqrt 8)⁻¹ · cczPhase (v 0) (v 1) (v 2) · pr (v 3) (v 4) (v 1) (v 2) · pr (v 5) (v 6) (v 0) (v 2) · pr (v 7) (v 8) (v 0) (v 1)`.

### 8.15 Status (2026-10-11): the Lean proof, the `.qec` syntax and the negated guard's source meaning

Of the five items above, item 3 and the first half of item 1 are installed.

- **The `.qec` syntax (item 3), `c580304d`.** `CSel.not` and `MagicKind.autoCczState` are in
  `FormalRV/QParamQEC/Syntax.lean`, with the readers, the printer, KernelEq and the `QecSemantics.selector` arm
  `| .not c => do let b ← selector env s c; pure (!b)`.
- **A negated guard is control flow (item 1, first half), `c60b56fb`.**
  - `Instrument.evalBody` runs the body of `condNot c b` when record `c` is false and is the identity step
    otherwise. `condNot` is no longer in `IsLeaf`.
  - The source execution stack has the matching action `SourceExecution.Action.guardNot` (`run`, `expandBody`,
    `run_guardNot_true`), with its cases in the fuel, call-budget, traversal, effect, counter-expansion and
    context-transport modules, in the encoding simulation, and in the recursion admission
    (`ReportedSourceConstruction.Admitted.guardNot`, `NativePlanRecursion.selfBody`).
  - `ClonePass.eraseCalls` renames the calls inside the body.
  - `StreamZ` reads `when !` as window structure, as it reads `when` (`kraus`, `AllAtoms`, `WinL`, `Rewrites`,
    `RewritesR`, `Obl`, `rewrite`, `LeafWin`); it was an opaque atom there.
  - `FormalRV.Targets.All` builds on it.
- **What still refuses `when !`.** `Desugar` keeps the guard whole (the congruence is provable now and is not
  yet a rule); `Hygiene.alphaB`; L4 `select` (no rule); `SourceDerivationProducer`; `ValidationTraversal`;
  `AllocatedNormalization.runFragment`. So a program that uses one is still not verified end to end, and
  `Qec_lowering.s_accx_status` still says so.
- **`|AutoCCZ>`.** Unchanged: an `Instrument` leaf that the canonical source algebra refuses (no nine-site
  carrier yet).

**Decision for items 2 and 4 (`when !` in L4 and L5).** VQEC does not get the nodes `guardNot` and
`condFrameNot`. `VProg.guard` and `VLeaf.condFrame` (`Compile/Passes/Select.lean`) take a polarity
`(neg : Bool)` instead:
- source meaning: the body runs when `records site != neg`;
- target: the selector is `.not sel` when `neg`, `sel` otherwise;
- so the four simulation lemmas (`simK_condFrame`, `simK_condFrameSrc`, `simK_guard`, `simK_guardSrc` in
  `LayoutSound`) and their M twins are stated once for both polarities, and an induction over `Lays` keeps its
  cases. Two new nodes would have doubled each of them.
- About 50 modules of `Compile/Passes` name the two constructors and take the extra argument.

**The preparation.** The L5 preparation path is written over `MagicSpecies` (`PreparationExecution.arity` and
`ket`, `deliveryOf`, `prepStmt`, the `Encoding.deliver` law). The source keeps its constructor `prepAutoCcz`
(8.3). How the nine-site state enters that path (a preparation kind of the pass layer that covers the three
species and `|AutoCCZ>`, or a leaf of its own) is decided when the polarity change is in.

**Order from here.** The polarity through L4 and L5 with the M twins; the Desugar congruence and the Hygiene
renaming law for `condNot`; then the nine-site carrier and the delivery law (item 5).


### 8.16 `S-ACCX-OPEN`: the window whose closing quarter P4 merged away (2026-10-20)

**What the success hierarchy found.** Gidney2025's `.qppm` kept 12.0 million of its 809 million Toffolis as
seven-`T` bodies: 84 million `|T>` states at the paper's `T` rate `10⁻⁷`, the largest term of its shot count
(the row "+ the `.qppm`'s logical measurements and states", ×4,471). The paper counts one CCZ-type state per
Toffoli. The bodies are the Toffolis of `gidneyFirst`, the first segment of every Gidney adder.

**Why `S-ACCX` missed them.** `gidneyFirst` is `CCX(a, b, t)` followed by `CX(t, u)`. P3 gives the window
`Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` and then the CX's `Q(Z_t X_u) Q(−Z_t) Q(−X_u)`. P4 moves the window's
closing `Q(Z_t)` across `Q(Z_t X_u)`, with which it commutes, and cancels it against `Q(−Z_t)`. The window
`S-ACCX` matches is gone, so the seven `π/8` rotations were selected one by one. The other three windows
(`gidneyInterior`, `gidneyLast`, `powerProduct`) are not followed by a CX on their target.

**The rule.**

     d |- a<>b, a<>t, b<>t     d |- Q(−Z_t) :: rs =>S* ts     rs does not start with Q(Z_t)
     ------------------------------------------------------------------------------------- [S-ACCX-OPEN]
     d |- Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) ++ rs =>S* AutoCcx(a,b,t) :: ts

The template realises the whole window; the rule gives `Q(−Z_t)` back to the run, and `Q(Z_t) Q(−Z_t)` is the
identity. In Lean: `matchCcx d opn` with `closeCcx` (`Rules.lean`); `matchCcx_spec` states that the whole
window followed by the rest given back has the product of the run's rotations
(`idealRotations_unQuarterZ`), and `mixed_acc_with` transports the template's claim along that equality
(`RotsSound.congr`). `W_selectRun` (`LocW.lean`) covers the located claim. In OCaml: `Pass_select.close_ccx`
and `match_ccx ~opn`; the test `compiler/test/pass_pipeline.ml` compiles `CCX(0,1,2); CX(2,3)` to seven `|T>`
under `TofAuto` and to one `|AutoCCZ>` under `TofAutoOpen`, both within the allocation contract.

**Option.** The Toffoli form gains two values: `autoOpen` (OCaml `TofAutoOpen`), `S-ACCX` and
`S-ACCX-OPEN`; and `plainOpen` (`TofPlainOpen`), `S-CCX` and `S-CCX-OPEN`, the same open window through
one plain `|CCZ>`. Gidney2025 uses `autoOpen` (owner decision 2026-10-20: "we do whatever we can to match
author's intention"). GE2021 (`autoOpen`) and CainXu2026 (`plainOpen`) followed the same day (owner
decision: "yes"): both contain the pattern in Cuccaro's `UMA` (`CCX` then `CX` on its target), whose
1.09·10⁹ (GE2021) and 8.87 million (CainXu2026, the coset preparations) Toffolis were seven-`T` bodies.
`cuccaroUMA` goes from `N_L` 68, `N_T` 7 to 36 and 1 (GE2021) and to 51 and 1 (CainXu2026). The pins are
`compileKW false .autoOpen` and `compileKW false .plainOpen`. The forms `auto` and `plain` remain for
`progc --accx` and `--ccx`; no unit of the table uses them.

**Effect at Gidney2025.** `gidneyFirst`: `N_L` 68 → 36, `N_T` 7 → 1 (one `|AutoCCZ>`, 9 sites, 18 records,
then the quarter `Q(−Z_t)`). The cold `.qec`, the strict System listing and the runtime rows were regenerated
from the new stage (`FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/README.md`).


### 8.17 `S-AND` and `S-AND-OPEN`: the Toffoli of a machine without mixed products

**What asks for it.** `S-CCX` and `S-ACCX` teleport the Toffoli's target through a product with an `X`
letter on the target and a `Z` letter on a leg of the magic state. A bias-preserving qubit (the cat qubits
of arXiv:2610.37839) measures products of `X` letters and products of `Z` letters through CNOT gates, and no
product that mixes the two on its data (`cat-gates`, `docs/design/QEC_TO_SYS_PASSES.md`). The paper's adder
cell (its Sec. `sssec:resource_states`) computes each AND into a qubit that is `|0>`: a Hadamard is applied
to one leg of the magic state, and that leg becomes the output.

**The rule.** The windows are those of `S-CCX` and `S-CCX-OPEN`; the template is `AndTel`.

     d |- a<>b, a<>t, b<>t     d |- rs =>S* ts     t is |0>
     ------------------------------------------------------------------------- [S-AND]
     d |- Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t) ++ rs =>S* AndTel(a,b,t) :: ts

and `S-AND-OPEN` as `S-ACCX-OPEN`, the quarter `Q(−Z_t)` given back to the run. The premise "t is `|0>`" is
NOT checked by the pass: the template reads `t` in `X` before it writes it, so on a target in another state
it is another channel. The form is for a source whose every Toffoli computes an AND into a clean qubit (and
uncomputes it by an `X` readout and a `CZ` under the record), and a state-vector run of the source is what
shows that (`compiler/test/and_form.ml` runs the measured adder in both forms).

**The template** (`Ppmc.and_tel`, 12 sites, 24 records). Sites `s..s+2` hold `|CCZ>` on `x y z`, `s+3..s+5`
hold `|Y+>`, and each of the two fix-ups has three.

| records | measurement | effect |
|---|---|---|
| 0, 1 | `Z(s+3) Z(s+4) Z(s+5)`, `X(s+5)` | the pair `(s+3, s+4)` becomes `CZ|++>` up to a `Z Z` frame |
| 2, 3, 4 | `Z(s+2) Z(s+3)`, `X(s+2)`, `X(s+3)` | the leg `z` moves to `s+4` through a Hadamard: `s+4` holds `x·y` |
| 5, 6, 7, 8 | `Z_a Z(s)`, `Z_b Z(s+1)`, `X(s)`, `X(s+1)` | `x = a + [5]`, `y = b + [6]` |
| 9 | `X_t` | `t` leaves `|0>` for `|+>` or `|->` |
| 10, 11 | `Z_t Z(s+4)`, `X(s+4)` | `t` takes the leg |
| 12..17, 18..23 | `CNOT(b, t)` under record 5, `CNOT(a, t)` under record 6 | the two Clifford corrections |

With `k = 1 + [0] + [1] + [2] + [9] + [11]` the frames after the fix-ups are
`X_t^(1 + [0] + [1] + [3] + [4] + [10] + [5][6])`, `Z_t^k`, `Z_a^([7] + [6]k)` and `Z_b^([8] + [5]k)`.
Every product has one letter type; the products 5, 6 and 10 share no qubit and read no record; no factor is
selected by a record.

**Option.** `Pass_select.TofAndOpen`; `prepare_mapped_qppm --and-open`. No unit of `progc`'s table uses it.
`FormalRV/Audit/AliceBob/AliceBob.qppm` is compiled with `--accx-open`; that audit's `.qec` reaches this form through
`prepare_qec --opt cat-cells`.

**Tests.** `compiler/test/and_form.ml`: on a clean target the template is `Ppmc.ccx_tel`'s channel on 48
state-vector runs and on another target it is not; the measured adder of `FormalRV/Examples/MeasAdder` on 2,
3 and 4 bits has the same reduced state in the AND form as through `|AutoCCZ>`. `compiler/test/cat_adder.ml`:
that adder on a repetition code with `Z` checks lowers to merges of one letter type and lists in a cat qubit's
operations; through `|AutoCCZ>` `cat-gates` refuses it.

**`S-HX`: the Hadamard that is not read out next.** A source Hadamard is three quarter rotations,
`Q(Z_t) Q(X_t) Q(Z_t)`, and the quarter gadget measures its axis beside a `Z` on the `|Y+>` ancilla: for the
middle one the product `X_t Z_anc`. Under `TofAndOpen` that quarter is `QuarterX` (`Ppmc.quarter_rot_x`): the
ancilla is coupled in `X` and read in `Z`. With the Hadamard on the ancilla, `H|Y+>` is `|Y->` up to a phase,
so these are the quarter gadget's measurements on `|Y->`: the opposite rotation, and one unconditional frame
restores the sign. The rule holds for every state of `t`.

     d |- rs =>S* ts     rs is not [Q(Z_t)] before a measurement of t
     ------------------------------------------------------------------- [S-HX]
     d |- Q(Z_t) Q(X_t) ++ rs =>S* Quarter(Z_t) :: QuarterX(X_t) :: ts

The window is the Hadamard's first two quarters, because P4 may have merged the third into a later rotation.
A whole Hadamard that ends its run right before the measurement of `t` keeps the ordinary text: the encoded
stage reads that pair as one `X` readout (`reset-read`). The preparation of `|+>` on a wire that is `|0>`
therefore costs three `|Y+>` states here, where a cat qubit prepares `|+>` directly; a rule for that needs
the premise that the wire is `|0>`, which this pass does not have. Tests: `compiler/test/and_form.ml` (the
`X`-coupled quarter is the quarter on 24 runs for both signs; a program with a Hadamard before a CNOT and one
before a readout leaves the same state with and without the form).

**`M-CxPCx` and `S-CXCX`: what P4 leaves of CNOTs.** Two more rules of the form keep a product of mixed
letters out of the text. Both are equalities of the rotation product.

- `M-CxPCx` (`Pass_merge.conjugate_cx`, before the merge): `CX(c,t) P CX(c,t)` for a Pauli `P` that is a
  `Z` or an `X` on `c` or on `t` is the Pauli `CX P CX`: `Z_t` becomes `Z_c Z_t`, `X_c` becomes `X_c X_t`,
  `Z_c` and `X_t` stay. P4's laws leave four quarter rotations there, two of them about `Z_c X_t`, since the
  two `Q(−Z_c)` merge into a frame and no CNOT is left whole. The comparison of `Gidney2025.prog`
  (`gidneyCompare`) writes its phase this way.
- `S-CXCX` (`Pass_select.match_cx_pair`): two CNOTs from one control, `CX(c,t) CX(c,u)`, reach P5 as
  `Q(Z_c X_t) Z_c Q(−X_t) Q(Z_c X_u) Q(−X_u)`, their two `Q(−Z_c)` merged into the Pauli `Z_c`. The rule
  selects the six quarters of the two CNOTs again, so that the encoded stage reads each CNOT by itself
  (`fuse-cx`). The encoded stage's own rule for the pair (`fuse-cx-pair`) tells its eight records apart by a
  provably positive difference (`Lower_fuse.separated_h`), which it does not find between `m[26k]` and
  `m[26k+1]`: a pair at the head of a loop body stayed four quarter rotations.

Tests: `compiler/test/and_form.ml` (a `Z` or an `X` between two equal CNOTs measures nothing with the form and
leaves the same state; a pair is six quarters with the form, four without, the same state).

**From a standard-form `.qppm`.** The form is also reached without the source: `prepare_qec --opt cat-cells`
(`Cat_cells`, [the lowering note](QPPM_TO_QEC_PASSES.md) §8.5) reads the templates of a `.qppm` compiled with
`--accx-open` or `--ccx-open` back to their rotations and selects them again with `TofAndOpen`, by
`Pass_select.run` and `Pass_alloc.run`. `M-CxPCx` runs before the merge, so the pass applies it to what the
merge leaves of `CX(c,t) P CX(c,t)` for a Pauli the CNOT moves. On `AliceBob.prog` it gives the statements of
`--and-open` for every body, and the audit root's `AliceBob.qppm` lowers with it to the `.qec` of the chip's
stage (`compiler/test/cat_cells.ml`). The premise of `S-AND` is the same and is not checked there either.

**What it is not.** It is not the paper's cell qubit for qubit. The paper teleports its Hadamard through a
`|CZ>` state made from two `|i>` states and a third kept as a catalyst for the whole operation; the template
takes three `|Y+>` states per Hadamard and keeps none. The paper prepares Bell pairs so that its two CNOT
corrections are chosen after the fact; the template applies them under their records. The paper's uncompute
takes a delayed-`CZ` state (two `|i>`) for every AND; the lowering of `CZ` under the readout's record takes
three `|Y+>` states when the record is 1.

**Lean.** The template's channel is proved in `FormalRV/QParamPPM/CczTeleport/And` (`and_channel`,
`and_channel_clean`, `and_observable`). Its text is `Allocation.andTelAt`, the text of `Tmpl.andTel`, checked
against the OCaml output in `Descent/Passes/CczLeaf/AndText.lean` (`and_text_fixture`); the text allocates to
that command at a placement (`AndAlloc.lean`, `and_allocated`), and the allocated command is one observable
capsule with error zero for the measured reset of the target followed by the Toffoli window (`AndSound.lean`,
`rotsSound_and`; on a clean target, `OCapsule.reset_clean`).

The form is `TofForm.andOpen`. Under it P4 applies `M-CxPCx` before the merge (`Rules.conjugateCx`,
`mergeRunW`, `mergeW`), and P5 takes `S-AND` and `S-AND-OPEN` only where the window is the head of its run's
merged rotations and the run's first source gate is that Toffoli (`Rules.andHead`, `selectRunSrc`), `S-ACCX`
and `S-ACCX-OPEN` at every other window, and `S-HX` and `S-CXCX` (`Rules.matchH`, `matchCxPair`, in
`selectRunR`). `S-HX` reads the wire the statement after the run measures, which `markReadsL` writes into the
run (`Run.read`). The two Clifford rewrites are equalities of rotation products (`CczLeaf/CatIdeal.lean`): a
rotation of any angle about a `Z` or an `X` on `c` or `t` between two equal `CNOT(c,t)` has the ideal of the
rotation about the conjugated axis (`ideal_cxConj`, from `cnot_conj_padX` beside `cnot_conj_padZ`), so P4's
output has the product of the run's source (`conjugateCxF_ideal`, `mergedW_ideal`); the six quarters of
`CX(c,t) CX(c,u)` have the ideal of P4's five rotations of them, for either sign of the Pauli `Z_c`
(`ideal_cxPair`). The `X`-coupled quarter is `Tmpl.quarterX` (text `Allocation.quarterXAt`). Its gadget is the
quarter gadget conjugated by `H` on its ancilla: `QParamPPM/Quarter/GenericQuarterX.lean` proves it is the
rotation `rotOf (−π/4) P`, or `rotOf (π/4) P` with the frame after it, followed by junk on its resource wires
(`quarterXCommand_channel`, `quarterXCommand_frame_channel`, `qxJunk`), and `CczLeaf/QuarterXSound.lean` that
the template scopes, allocates (`quarterX_allocated`) and is one observable capsule with error zero for its
rotation (`rotsSound_quarterX`). The run lemma `Mixed.mixed_acc_withR` covers every choice of P5, for every
read. The chain is sound against the
lowering relation `AndL` (the source's execution with the measured reset of the target in front of those
Toffolis; `CczLeaf/AndRef.lean`), with the run rule `runSound_and` and the endpoints
`ground_endpoint_synth_and`, `CliffordT.ground_endpoint_ct_and` (`CczLeaf/AndRun.lean`,
`CczLeaf/AndEndpoint.lean`). Where every Toffoli the refinement resets finds its target at `|0>`
(`CcxClean`), the refinement has the source's channel (`andRef_elim`), so the artifact meets the source's
specification (`endpoint_spec_and`, `CczLeaf/AndElim.lean`); the premise is established on a command by
`CleanTriple` and on a source by the judgment `CleanJ` (`CczLeaf/AndClean.lean`: known bits and known
agreements of two wires, sound for every execution of a judged source). For `AliceBob.prog` its contracts are
`Audit/AliceBob/Semantic/Clean`, and the cat-form stage meets the program row with the premise proved
(`cat_artifact_meets_spec_e2e`, `Audit/AliceBob/Semantic/Compilation/CatEndToEnd.lean`).
`Examples/MeasAdder/AndEndpoint.lean` takes the measured adder at two bits through all of it: under `.andOpen`
it meets the program row with every wire beyond the adder at `|0>` (`measAdder_and_meets_spec`). On
`MeasAdder.prog` (12 gadgets) and `AliceBob.prog` (52 gadgets) Lean's text under `.andOpen` is OCaml's under
`--and-open` for every gadget and for the program, checked by kernel reduction against the OCaml output; the
installed `--and-open` artifacts are the cat-form stages `AliceBobCat.qppm` and `AliceBobLdpcCat.qppm`, whose
bodies are Lean's compilation under `.andOpen` (`Audit/AliceBob/Semantic/Compilation/CatStage.lean`). Not in Lean: `S-AND` at a window that is not the head of its run, or whose
run's first source gate is not its Toffoli (OCaml lays `AndTel` there, Lean `S-ACCX`); neither program has
such a window.
