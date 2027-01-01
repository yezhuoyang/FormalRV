# Toffoli gates through one CCZ-type state: the window rules of P5

The front end writes a Toffoli as seven π/8 rotations between two Hadamards, and pass P5 (`Pass_select`) by
default gives each π/8 rotation one `|T>` state. Most resource estimates count one distilled CCZ state per
Toffoli instead. The optional rules of this document recognize the rotations of a whole Toffoli, called its
*window*, and replace them by one template that consumes one `|CCZ>` or one `|AutoCCZ>` state. The chain around
P5 is described in [PROG_TO_QPPM_PASSES.md](PROG_TO_QPPM_PASSES.md). The section numbers from 8.1 on are the
ones that the code cites, so they are not consecutive.

## The window and the rules

`Q(P)` is the positive π/4 rotation about the Pauli product `P`, and `ccz(a,b,c)` stands for the seven π/8
rotations of the gate dictionary. P3 writes `CCX(a, b, t)` as

```
Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)
```

P4 never merges a π/8 rotation, so the seven rotations stay next to each other. A rule applies only if P3
recorded that the three wires are distinct. The selection is greedy from the left. Where no rule applies, the
rotations are selected one by one, so a program compiles with an option exactly when it compiles without it.

```
ccz ∈ opts     d ⊢ a≠b, a≠c, b≠c     d ⊢ rs ⇒S* ts
────────────────────────────────────────────────────── [S-CCZ]
d ⊢ ccz(a,b,c) ++ rs ⇒S* CczTel(a,b,c) :: ts
```

| Rule | Window | Template | State |
|---|---|---|---|
| `S-CCZ` | `ccz(a,b,c)` alone | `CczTel` | `\|CCZ>` |
| `S-CCX` | The whole Toffoli | `CcxTel` | `\|CCZ>` |
| `S-ACCX` | The whole Toffoli | `AutoCcx` | `\|AutoCCZ>` |
| `S-CCX-OPEN`, `S-ACCX-OPEN` | The Toffoli without its last `Q(Z_t)` (§8.16) | `CcxTel`, `AutoCcx` | as above |
| `S-AND`, `S-AND-OPEN` | Both Toffoli windows, on a target that is `\|0>` (§8.17) | `AndTel` | `\|CCZ>` |

The cost of one Toffoli, with the π/4 rotations of its Hadamards. `N_L` counts measurements and `|Y+>` states,
`N_T` counts `|T>`, `|CCZ>` and `|AutoCCZ>` states (`noise_count.ml`).

| Selection | Ancilla sites | Records | `N_L` | `N_T` |
|---|---|---|---|---|
| No window rule | 25 | 42 | 56 | 7 |
| `S-CCZ` | 16 | 32 | 45 | 1 |
| `S-CCX` | 12 | 24 | 33 | 1 |
| `S-ACCX` | 9 | 18 | 18 | 1 |
| `S-AND` | 12 | 24 | 33 | 1 |

The noise header charges a `|CCZ>` and an `|AutoCCZ>` state at the same rate `pT` as a `|T>` state, and the
resource row counts all three in `magicT`.

## `S-CCZ` and `S-CCX`: teleportation through `|CCZ>`

The state occupies three sites `s, s+1, s+2`. The template measures `Z_a Z_s`, `Z_b Z_{s+1}` and `Z_c Z_{s+2}`
with outcomes `m1, m2, m3`, then reads the three sites in `X` with outcomes `x1, x2, x3`. The data receives, up
to a sign,

```
CCZ · CZ(b,c)^m1 · CZ(a,c)^m2 · CZ(a,b)^m3 · Z_a^(x1 ⊕ m2·m3) · Z_b^(x2 ⊕ m1·m3) · Z_c^(x3 ⊕ m1·m2)
```

Every factor is diagonal and is its own inverse, so the corrections are the same factors: three conditional `CZ`
gates, each made of three π/4 rotations, and conditional frames. `S-CCX` is the same template seen through a
Hadamard on the target. The target couples through `X_t Z_{s+2}`, its frames are `X_t`, and the two conditional
`CZ` gates on it become `CNOT(b,t)` and `CNOT(a,t)`. The code is `Ppmc.ccz_tel` and `Ppmc.ccx_tel`.

## 8. `S-ACCX`: the Toffoli through one `|AutoCCZ>` state

An auto-corrected CCZ state (Gidney and Fowler 2019, arXiv:1905.08916) carries its own `CZ` corrections. The
choice to apply a correction is the basis in which two of its qubits are read, so no Clifford gate touches the
data.

### 8.1 The template

`Ppmc.auto_ccx` uses nine sites and 18 records. Sites `s, s+1, s+2` hold the CCZ state `x, y, z`. Each possible
correction has a *routing pair*: `(s+3, s+4)` for `(b,t)`, `(s+5, s+6)` for `(a,t)`, `(s+7, s+8)` for `(a,b)`. A
pair is prepared as `CZ|++>` and linked by CNOTs from its two state qubits.

1. Prepare `|AutoCCZ>`.
2. Measure `Z_a Z_x`, `Z_b Z_y` and `X_t Z_z` into `m0, m1, m2`, and read `x, y, z` in `X` into `m3, m4, m5`.
3. For each pair, take its choice record: `m0` for `(b,t)`, `m1` for `(a,t)`, `m2` for `(a,b)`. If the record is
   1, read both sites in `Z`; this applies the correction. If it is 0, read both in `X`. The outcomes of the
   pair give frames on its two data wires.
4. Apply the frames that depend on two records, then the frames of `m3, m4, m5`.

The readout frames stand last because the scoper keeps the names of ancilla sites only through guards that read
an ancilla (`ScopedCalls.readsAnc`), and the pairs read their sites after the first guards.

The example is `cuccaroUMA` of the program `GE2021`, compiled with `S-ACCX-OPEN` (§8.16). The source:

```
gadget cuccaroUMA[q: max(a, max(b, cin)) + 1](a, b, cin):
  CCX(a, b, cin)
  CX(cin, a)
  CX(a, b)
```

The start of the output, with the pair of the correction on `(b, cin)`:

```
gadget cuccaroUMA(a, b, cin):
  prepare |AutoCCZ> -> anc[0]
  measure Z q[a] Z anc[0] -> m[0]
  measure Z q[b] Z anc[1] -> m[1]
  measure X q[cin] Z anc[2] -> m[2]
  measure X anc[0] -> m[3]
  measure X anc[1] -> m[4]
  measure X anc[2] -> m[5]
  when m[0]:
    measure Z anc[3] -> m[6]
    measure Z anc[4] -> m[8]
    when m[8]:
      frame Z q[b]
    when m[2]:
      frame Z q[b]
    when m[6]:
      frame X q[cin]
    when m[1]:
      frame X q[cin]
  when !m[0]:
    measure X anc[3] -> m[7]
    measure X anc[4] -> m[9]
    when m[7]:
      frame Z q[b]
    when m[9]:
      frame X q[cin]
```

### 8.2 Why it is a Toffoli

- **Pair lemma.** A pair linked to state qubits `(y, z)` is `Σ (-1)^((p⊕y)(q⊕z)) |p q>/2`. Read in `Z`, it
  multiplies the state by the phase of `CZ(y, z)` and of two `Z` frames. Read in `X`, it gives two frames only
  (`pair_z`, `pair_x`, `pair_read` in `CczTeleport/Auto/AutoAlgebra.lean`).
- **Teleportation.** `phase_teleport` moves the diagonal phase of any three-qubit phase state to the data,
  shifted by the three outcomes. `pair_shift` and `ccz_shift` show that the shifted phases and the frames give
  `CCZ` up to a sign.
- **Channel.** On inputs that are clean on the template's records, the template is `CCZ` on the data followed by
  junk on its own sites and records (`auto_channel`). Through a Hadamard on the target it is `CCX`
  (`auto_ccx_channel`). The junk is invisible to observables on the data (`invis_autoJunkX`).

The proof of the other two templates has the same three parts. The table names the theorems.

| | `S-CCZ` | `S-CCX` | `S-ACCX` |
|---|---|---|---|
| The template is the gate, then junk | `ccz_channel` | `ccx_channel` | `auto_ccx_channel` |
| The junk is invisible | `invis_cczJunk` | `invis_ccxJunk` | `invis_autoJunkX` |
| The rotations of the window are the gate | `ccz_ideal` | `ccx_ideal` | `ccx_ideal` |
| The rule in the pass chain | `rotsSound_ccz` | `rotsSound_ccx` | `rotsSound_accx` |

The first three rows are in [`FormalRV/QParamPPM/CczTeleport`](../../FormalRV/QParamPPM/CczTeleport/README.md),
the last in `FormalRV/Descent/Passes/CczLeaf`. `matchCcz_spec` and `matchCcx_spec` prove that a matched window
has the rotation product of the run it was taken from, and `mixed_acc_with` covers a run in which window
templates and single rotations are mixed. `compile_sound_at_with` is the soundness of the chain
`compileKW ccz tof` with the options. `ground_endpoint_synth_with` and `ground_endpoint_ct_with` are its
end-to-end theorems, for every Toffoli form except the one of §8.17, which has its own.

### 8.3 The two language constructs

| Statement | Lean | Meaning |
|---|---|---|
| `prepare \|AutoCCZ> -> anc[e]` | `QParamPPMAST.prepAutoCcz` | Claims the nine sites `e … e+8` and prepares the state of §8.1 from `\|0>` (`ToCirc.prepAutoCirc`) |
| `when !c:` | `QParamPPMAST.condNot` | Runs the body when record `c` is 0: `X w; cif w body; X w` on the wire `w` of the record |

`|AutoCCZ>` is a constructor of its own in Lean and not a `MagicSpecies`. Several definitions decide the number
of sites by the test `sp = .cczState`, and a new species would pass through them with the wrong count. The body
of a negated guard must neither read nor write its own record; the bodies that the template writes satisfy this.

### 8.4 The option

`Pass_select.tof_form` holds the Toffoli form of a compilation, and `Pass_select.ccz_enabled` switches `S-CCZ`.
Lean has the same forms in `TofForm` (`FormalRV/Descent/Passes/Rules.lean`).

| Form (OCaml, Lean) | Rules | Option |
|---|---|---|
| `TofOff`, `.off` | None | default |
| `TofPlain`, `.plain` | `S-CCX` | `prog_passes --ccx`, `prepare_mapped_qppm --ccx` |
| `TofAuto`, `.auto` | `S-ACCX` | `prog_passes --accx` |
| `TofPlainOpen`, `.plainOpen` | `S-CCX`, `S-CCX-OPEN` | `prepare_mapped_qppm --ccx-open` |
| `TofAutoOpen`, `.autoOpen` | `S-ACCX`, `S-ACCX-OPEN` | `prepare_mapped_qppm --accx-open` |
| `TofAndOpen`, `.andOpen` | The cat form (§8.17) | `prepare_mapped_qppm --and-open` |

`prog_passes` compiles each unit of its corpus with the form of the table `Progc.uses_tof`. `S-CCZ` is reached by
`prog_passes --ccz` only. The stored artifacts of the audits are pinned to their form by
`Semantic/Compilation/ArtifactIsTheCompilation.lean`:

| Form | Audits |
|---|---|
| `.plainOpen` | `CainXu2026`, `IonQ`, `Jacinto2026` |
| `.autoOpen` | `GidneyEkera2021`, `Gidney2025`, `Zhou2025`, `AliceBob` |
| `.andOpen` | `AliceBobCat` and `AliceBobLdpcCat` (`CatStage.lean`) |

### 8.6 `when !` in the normalization and hygiene passes

`Desugar` keeps a negated guard whole and does not rewrite its body: `Desugars` has no congruence rule for
`condNot`. The check for α-variants (`Hygiene.alphaB`) refuses a program that contains one, because the renaming
law of `condNot` is not proved.

### 8.12 Lowering to `.qec`

The chain of [QPPM_TO_QEC_PASSES.md](QPPM_TO_QEC_PASSES.md) lowers `when !m[…]` as `when`, with the negated
selector (`WhenNot` and `CondFrameNot` in `lower_ir.ml`). `|AutoCCZ>` becomes a delivery on nine blocks. Under
`dead-port-read` a routing pair is read out in both branches: the branches exclude each other, so a port that
one of them reads is still live in the other (`Lower_resolve.arm`).

### 8.15 What is not proved below `.qppm`

`Instrument.evalBody` gives `when !` its meaning, and the `.qec` syntax has the negated selector (`CSel.not`)
and the state (`MagicKind.autoCczState`). Two parts are missing:

- the passes L4 and L5 have no rule for `condNot` and `prepAutoCcz` (`Select.lean`, `SelectLayout.lean`);
- the canonical source algebra has no carrier for the nine-site state (`CanonicalPreparation.sourceLeaf`), and
  the encoding refuses its delivery (`EncodingInstance.speciesOf`).

So the `.qppm` of a program with `|AutoCCZ>` is verified and its lowering to `.qec` is not. `prepare_qec` prints
this (`Qec_lowering.s_accx_status`). A program with `|CCZ>` only does not have this gap.

### 8.16 Open windows: `S-ACCX-OPEN` and `S-CCX-OPEN`

Let the gate after the Toffoli be a CNOT whose control is `t`. Its rotations include `Q(−Z_t)`, and P4 cancels
this one against the last rotation of the window. The closed window is gone, and without a further rule the
Toffoli costs seven `|T>` states. Cuccaro's `UMA` and the first segment of Gidney's adder have
this shape. The open rule takes the window without its last rotation and gives the inverse back to the run:

```
d ⊢ a≠b, a≠t, b≠t     d ⊢ Q(−Z_t) :: rs ⇒S* ts     rs does not start with Q(Z_t)
───────────────────────────────────────────────────────────────────────────────── [S-ACCX-OPEN]
d ⊢ Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) ++ rs ⇒S* AutoCcx(a,b,t) :: ts
```

`S-CCX-OPEN` is the same rule with `CcxTel`. The rule is sound because `Q(Z_t) Q(−Z_t)` is the identity
(`idealRotations_unQuarterZ`). In the example of §8.1, `N_L` is 68 and `N_T` is 7 without a window rule, 36
and 1 with `S-ACCX-OPEN`, and 51 and 1 with `S-CCX-OPEN`.

### 8.17 The cat form: `S-AND`, `S-HX`, `S-CXCX`, `M-CxPCx`

`S-CCX` and `S-ACCX` measure a product with an `X` letter on the target and a `Z` letter on an ancilla. A
bias-preserving qubit, such as the cat qubit of arXiv:2610.37839, measures products of `X` letters and products
of `Z` letters, and no product that mixes them. The form `TofAndOpen` keeps mixed products out of the text.

**`S-AND` and `S-AND-OPEN`** take the windows of `S-CCX` and `S-CCX-OPEN` and lay `Ppmc.and_tel`, which writes
the AND of `a` and `b` to `t`. The target must be `|0>`. The pass does not check this premise: the template
reads `t` in `X` before it writes it, so on another state it is another channel. The template uses one `|CCZ>`
and nine `|Y+>` states, six of them in the conditional corrections.
In the table, `[i]` is the value of record `i`, and `x, y, z` are the three legs of the `|CCZ>` state.

| Records | Measurement | Effect |
|---|---|---|
| 0, 1 | `Z(s+3) Z(s+4) Z(s+5)`, `X(s+5)` | The pair `(s+3, s+4)` becomes `CZ\|++>` up to a frame |
| 2, 3, 4 | `Z(s+2) Z(s+3)`, `X(s+2)`, `X(s+3)` | The leg `z` moves to `s+4` through a Hadamard, so `s+4` holds `x·y` |
| 5, 6, 7, 8 | `Z_a Z(s)`, `Z_b Z(s+1)`, `X(s)`, `X(s+1)` | `x = a + [5]`, `y = b + [6]` |
| 9 | `X_t` | `t` leaves `\|0>` for `\|+>` or `\|->` |
| 10, 11 | `Z_t Z(s+4)`, `X(s+4)` | `t` takes the leg |
| 12–17, 18–23 | `CNOT(b,t)` under record 5, `CNOT(a,t)` under record 6 | The two corrections |

With `k = 1 + [0] + [1] + [2] + [9] + [11]`, the frames after the corrections are
`X_t^(1 + [0] + [1] + [3] + [4] + [10] + [5][6])`, `Z_t^k`, `Z_a^([7] + [6]k)` and `Z_b^([8] + [5]k)`, with sums
modulo 2.

The other three rules treat Clifford gates. Each is an equality of rotation products.

| Rule | What it does | When it does not apply |
|---|---|---|
| `S-HX` (`Pass_select.match_h`) | The middle rotation `Q(X_t)` of a Hadamard couples its ancilla through `X` and reads it in `Z` (`QuarterX`) | A whole Hadamard at the end of its run, right before the measurement of `t`: the encoded stage reads the pair as one `X` readout (`reset-read`) |
| `S-CXCX` (`match_cx_pair`) | Selects the six rotations of `CX(c,t) CX(c,u)` again, so that `fuse-cx` finds each CNOT | Other shapes |
| `M-CxPCx` (`Pass_merge.conjugate_cx`, before the merge) | Replaces `CX(c,t) P CX(c,t)` by the conjugated Pauli, for `P` a `Z` or an `X` on `c` or `t` | Other Paulis |

`prepare_qec --opt cat-cells` (`Cat_cells`) reaches the form without the source. It reads the templates of a
`.qppm` in the forms of §8.4 back to their rotations and selects them again with `TofAndOpen`. It refuses a body
that is not the allocator's output for standard templates and names the first statement that differs. The
premise on the target is not checked there either.

**Lean.** `and_channel` is the channel of the template, `and_channel_clean` its case on a clean target, and
`rotsSound_and` the rule: on every target the template is a measured reset of `t` followed by the Toffoli. The
chain with `.andOpen` is therefore sound for the source with such a reset before these Toffolis
(`ground_endpoint_synth_and`, `ground_endpoint_ct_and`). Where every such target is `|0>` (`CcxClean`), the
artifact meets the specification of the source (`endpoint_spec_and`). `CleanJ` (`CczLeaf/AndClean.lean`)
establishes that premise on a source program by tracking known bits. Two programs carry the whole argument: the
measured adder at two bits (`measAdder_and_meets_spec`) and the audit program `AliceBobCat`
(`cat_artifact_meets_spec_e2e`). The Clifford rules are `rotsSound_quarterX`, `ideal_cxPair` and
`conjugateCxF_ideal`.

## Checks

| Test (`compiler/test`) | What it checks |
|---|---|
| `pass_pipeline.ml` | Each form gives a Toffoli one state and no `\|T>`; an open window stays seven `\|T>` under the closed forms; the allocation contract holds |
| `and_form.ml` | On the state vector, `S-AND` agrees with `S-CCX` on a clean target and differs on another; the measured adder gives the same state in both forms; `S-HX`, `S-CXCX`, `M-CxPCx` |
| `cat_adder.ml` | The adder in the cat form lists in the operations of a cat qubit (`cat-gates`), and through `\|AutoCCZ>` it is refused |
| `cat_cells.ml` | `cat-cells` gives the output of `--and-open`, body by body, and refuses other bodies by name |

`prog_passes check` compares the compiled units with the stored artifacts.

## Limits

- The Lean chain applies `S-AND` only to a window that starts its run and is the first gate of the run
  (`Rules.andHead`), and `S-ACCX` to every other window. The OCaml pass applies `S-AND` to every window. The two
  agree on the programs that are pinned to `.andOpen`.
- `cat-cells` has no Lean theorem. `prepare_qec` prints this with its output.
- The cat form does not reproduce the AND cell of arXiv:2610.37839 qubit for qubit. The template takes three
  `|Y+>` states for its Hadamard and three for each correction that runs, and it keeps no catalyst state.
- A state `|+>` that the source prepares by a Hadamard on `|0>` costs three `|Y+>` states in the cat form. A
  rule for it needs the premise that the wire is `|0>`.
