# R3. LP24, the current `.qec` grammar, and how a logical PPM is lowered today

Read-only study, 2026-10-06. Nothing was compiled, built or run except one small Python script
(`R3_lp24_stats.py`, beside this file; bit masks only, about 30 s). Every figure in section 1 is that script's
output. File and line references are to the working tree on 2026-10-06.

One disclosure: to see the listing form of one merge I read two member files of the installed
`CainXu2026.sysprog` stage folder directly (`cuccaroMAJ.sysprog` and the header `CainXu2026.sysprog`), because
joining the 347 MB stage through the shared reader was too heavy while the M4 compile runs. Every other stage
was read through `scripts/program_sources.py`.

## 0. Findings that shape the design

1. **A joint-measurement statement already exists in the `.qec` language, and the staged compiler refuses it.**
   `mergebatch` with a `canonical_batch` template is read and printed by the OCaml reader and printer
   (`compiler/lib/syntax/qec_text_input.ml:231-248`, `:401-415`; `qec_print.ml:101-103`, `:205`), emitted by R1
   under `--opt batch` (`compiler/lib/qppm_to_qec/optional_passes.ml:41-42`, `local_plan.ml:107-141`) and
   lowered only by legacy R2 (`compiler/lib/legacy_r2/rules2.ml:2610`, `:4464`). The staged compiler stops:
   `sysc_expand.ml:2026` "mergebatch is an optional R2 extension outside the staged core". The Lean reader of
   the canonical text does not read its descriptor (section 4.5).
2. **That statement is not high-rate surgery.** Its template says `ancillas=products` and
   `checks=(base_checks,P_i*X[a_i],X[a_i])`: one helper qubit and one check pair per product, the data ladders
   run one after another (`docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:317-326`). The design doc
   says so itself: "The high-rate surgery that qLDPC papers assume (§1.2) is not modelled" (`:328`). No ancilla
   system is declared anywhere in today's `.qec`.
3. **Today's `merge` is not a surgery gadget in the paper's sense either.** A product of weight up to 1,532 is
   measured through one check qubit by a serial controlled ladder, 24 times, with `distance=unclaimed` in the
   template (section 3). So the new construct is the first place where an ancilla system, a merged code and
   its checks would be stated at all.
4. **The declared LP24 rows are heavy and overlap almost always.** Weights 124-1,486 (X) and 128-1,532 (Z);
   99.7 % of X pairs and 98.5 % of Z pairs share a data qubit; the largest pairwise-disjoint family found is 2
   (X) and 9 (Z). A layer of 1,160 rows puts about 600 rows on one data qubit (section 1).
5. **316 of the program's merges name their logical by a symbolic index** `(base + i) % 1480`
   (`docs/design/QEC_TO_SYS_PASSES.md:1529`, finding F8). An ancilla system written as literal rows in the
   `codes:` section fixes its logical set at compile time. The design must say how a symbolic set selects a
   declared system (section 6).
6. **A lowering to existing `.sysprog` operations is possible if the ancilla system is explicit.** The merged
   code is then one more declared check set over (block + ancilla), and its round is the same kind of unit as
   today's `surfaceRound` helper. That needs no new `.sysprog` operation and no VM change (section 5.2).

## 1. LP24: the data, where it comes from, and how the logical rows overlap

### 1.1 Files

`FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/`:

| File | Content |
|---|---|
| `extraction.qec/` (stage folder: `extraction.qec`, `main.qec`, `sources`) | 6,791 lines joined. `codes:` holds one block `LP24 [[5278,1480,24]]:` with 3,822 `stab` rows, `logX[0..1479]` and `logZ[0..1479]`. The program is one `extract ... rounds=rounds` and one `decode`. |
| `extraction.sysprog/`, `repeated.sysprog/` | the compiled one-round and 24-round extraction (round helpers `surfaceRound`, `surfaceRoundLogicalAncilla`) |
| `input.machine`, `input.sysspec` | an engineering machine (11,033 qubits, 16 gate slots, 4 decoders); it carries one `#` comment line |
| `AUDIT.json` | hashes and the two VM results: peak 8,147 qubits; 3.83 s (1 round) and 91.9 s (24 rounds) on that machine |

`AUDIT.json` states `"distance_status": "paper_upper_bound"`, `"check_rows": 3822`, `"check_weight": [10]`,
`"basis_source": "FormalRV\\QEC\\Codes\\LiftedProduct\\LP24BasisImport.lean"` and
`"full_paper_comparison_allowed": false`.

### 1.2 Representation and provenance

- **Checks.** Each is a text row `stab    X[57]X[712]...` of weight 10: 1,911 X rows, then 1,911 Z rows.
  `CainXu2026Codes/README.md:8-11` says the seed is `main.tex` equation `seed_lp24`, a 3-by-7 monomial matrix
  over a length-91 circulant ring. Each data qubit is in 3 X checks and 3 Z checks (4,459 qubits) or 7 and 7
  (819 qubits).
- **Logical rows.** `logX[j] X[..]X[..]...` and `logZ[j] Z[..]...`, numbered consecutively from 0 (the reader
  refuses a gap, `compiler/lib/syntax/qppm_parse.ml:658-672`). They are numerical data from
  `LP24BasisImport.lean`. Its header (`:2-17`) says: generated by an untrusted external GF(2) solver; no
  certificate theorem ("no need to find the optimal one", owner's ruling 2026-08-25); checked numerically for
  the CSS condition, kernel membership, exact pairing over all 1,480² pairs and non-triviality.
- **The OCaml compiler re-checks them** on every compile: `Code.check_wf`, admission invariant A1
  (`docs/design/QEC_TO_SYS_PASSES.md:109-110`): checks commute, logicals commute with checks, the X and Z rows
  form a symplectic basis.
- **The audit program repeats the block verbatim.** `FormalRV/Audit/CainXu2026/CainXu2026.qec` (10,017 lines
  joined) carries the same 3,822 checks and 2 × 1,480 rows in its header, then three template lines
  (`merged1`, `merged2`, `merged3`, joined lines 6787-6789), then 68 gadgets and the program.
- **The rows are not minimum weight.** The paper's distance upper bound is 24; the lightest declared row has
  weight 124. No weight reduction by stabilizers was attempted, here or in the import.
- The task text quotes weights "66..1486". I did not find 66 anywhere: the declared X rows are 124..1,486 and
  the Z rows 128..1,532, in both the component and the audit program.

### 1.3 Statistics (`R3_lp24_stats.py`)

| Quantity | logX | logZ |
|---|---:|---:|
| weight min / median / mean / max | 124 / 480 / 442 / 1,486 | 128 / 682 / 711 / 1,532 |
| rows of weight below 200 | 366 | 149 |
| rows of weight 1,000 or more | 13 | 349 |
| pairs sharing no data qubit, of 1,094,460 | 3,698 (0.34 %) | 15,905 (1.45 %) |
| overlap of a random pair: mean / median / max | 110 / 84 / 608 | 197 / 173 / 1,159 |
| largest pairwise-disjoint family found (greedy, 301 orders) | 2 | 9 |
| data qubits in at least one row, of 5,278 | 3,854 | 4,520 |
| opposite-type checks meeting one row (60 rows): mean / max, of 1,911 | 612 / 1,518 | 928 / 1,520 |
| product of 2 / 8 / 33 consecutive rows, mean weight | 432 / 449 / 537 | 548 / 699 / 871 |

Y rows (support = union of the X and Z rows): weight 245 to 2,081, mean 1,058.

A layer of t rows measured at once:

| Layer | sum of weights (X) | most rows on one qubit (X) | sum of weights (Z) | most rows on one qubit (Z) |
|---|---:|---:|---:|---:|
| rows 0..32 | 4,888 = 0.9 n | 26 | 11,606 = 2.2 n | 26 |
| rows 0..129 (the paper's ECC-256 P) | 20,276 = 3.8 n | 82 | 56,594 = 10.7 n | 85 |
| rows 0..1159 (the paper's RSA-2048 P) | 421,684 = 79.9 n | 602 | 781,216 = 148 n | 600 |
| 1,160 random rows | 509,772 = 96.6 n | 602 | 816,014 = 155 n | 603 |

What this says for a design:
- **A union of disjoint graph ancilla systems cannot serve more than 9 rows of one block** with the declared
  basis. This agrees with the Lean comment at `FormalRV/QParamQEC/File.lean:1405-1411` (greedy family 9 for
  lp24) and with `docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:65-66` ("up to 602 checks on one data
  qubit").
- **An ancilla system built per measured row, with size proportional to the row's weight, is 80-155 times the
  block for P = 1,160.** The paper's own definition of high-rate surgery bounds the ancilla by the data code
  size (`main.tex:439`, quoted in `R1_paper_claims.md` H5). With the declared basis the two are far apart.
  Either a different basis (lighter, structured rows), or a construction whose ancilla is not a sum over rows,
  is needed. Which one the cited papers give is R2's question.
- A merged code that measured 600 rows through one data qubit would not be LDPC unless the construction
  spreads that load; the paper's condition (ii) is "the merged code remains qLDPC" (`main.tex:435`, H7 in R1).

### 1.4 How many logicals one PPM touches in the program

Static count over the installed `CainXu2026.qec` (`d` = a `LogicData` factor, `p` = a factor on a fresh
`LogicalAncilla` block; each port block is a whole LP24 block used at logical 0):

| Shape | merges | | Shape | merges |
|---|---:|---|---|---:|
| `Z d · Z p` | 92 | | `X d · Z p` | 16 |
| `X p` | 57 | | `Z d` | 5 |
| `Z p` | 56 | | `Z d · Z d · Z p` | 3 |
| `X p · X d` | 38 | | `Y d · Z p`, `Y d · Z d · Z p`, `X p · X d · X d` | 1 each |
| `X p · Z d` | 17 | | **total** | **287** |

Templates used: `merged2` 164, `merged1` 118, `merged3` 5. No `* PROD` family is in the installed text.
So one PPM touches at most two data logicals, and 113 of the 287 merges touch no data block at all (single
port readouts). The parallelism the paper needs is across many such PPMs whose data logicals lie in one block.
The dynamic demand per layer is R4's subject (`R4_program_demand_model.py`).

## 2. The current `.qec` grammar

Sources: OCaml reader `compiler/lib/syntax/qec_text_input.ml` (461 lines), AST `qec_ast.ml`, printer
`qec_print.ml`, the shared code-block reader `qppm_parse.ml:601-676`; design text
`docs/design/QPPM_TO_QEC_PASSES.md`, `SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md`,
`YOKED_COLD_STORAGE_PROPOSAL.md` (phases), `MULTICODE_LAYOUT.md`.

### 2.1 Top level (`qec_text_input.ml:367-461`)

```
file     ::= [ "params " id {"," id} ]
             [ "witness " id "=" nat {"," id "=" nat} ]
             "codes:" code-row+
             { "gadget " id signature ":" [ "requires " pred ] block }
             "program" signature ":" block
signature::= "[" "LogicData:" e "," "c:" e "," "ancilla:" e "]" "(" formal {"," formal} ")"
formal   ::= id                         an index parameter
           | CODE "[" e "]" id          a family: `e` blocks of code CODE, named id
```

Any other top-level line is refused (`:451`). There is no `machine`, `spec` or comment form in a `.qec`.

### 2.2 The `codes:` section (`qppm_parse.ml:601-676`, `qec_text_input.ml:387-432`)

```
code-row ::= NAME " [[" n "," k "," d "]]:"                       a code block header
           | "stab " oper                                         one check, signed, any letters
           | "logX[" j "] " oper  |  "logZ[" j "] " oper          representative j, consecutive from 0
           | "phase " NAME " every " period " checks [" lo "," hi ")"
           | NAME " = canonical_product base=" CODE " factors=" nat " requires=" <one fixed string>
           | NAME " = canonical_batch base="   CODE " products=" nat " requires=" <one fixed string>
oper     ::= [ "-" ] { ("X"|"Y"|"Z") "[" nat "]" }
```

- A code block is explicit matrices as text. `phase` rows split the checks into named groups with a period
  (cold storage, P1); declared phases must tile `[0, |stabs|)` (`compiler/lib/inputs/code.ml:114-116`).
- A **template** line declares a merged-code *type* by a descriptor, not by matrices. The suffix is compared
  with one literal string and anything else is "unsupported canonical product specification"
  (`qec_text_input.ml:419-423`):

  ```
  merged2 = canonical_product base=LP24 factors=2 requires=commuting_factors(P) blocks=distinct(family,block)
            n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1
            checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a])
            check_prepare=|+> check_read=X split=Z
  ```
  (one line in the file; CainXu joined lines 6787-6789). So the descriptor is documentation that the reader
  pins, with two free fields: the base code and the factor count. `base=operand_codes` is the reserved
  multi-code base (`qec_admission/qec_families.ml:8`).
- The batch template's fixed suffix is `commuting_products(P) blocks=union(family,block) ancillas=products
  checks=(base_checks,P_i*X[a_i],X[a_i]) check_signs=decoded_outcomes check_prepare=|+> check_read=X split=Z`
  (`qec_text_input.ml:405-407`).
- `prepare_qec --codes-from FILE.qec` (`compiler/bin/prepare_qec.ml:11`, `:32`) takes code blocks from another
  `.qec`; that is how the LP24 block of the extraction component reaches the audit program.

### 2.3 Addresses, bands, factors, selectors

```
band     ::= REG "[" e "," e ")"            half-open; REG in ancilla, LogicalAncilla, c, syndrome
address  ::= FAMILY "[" e "][" e "]"        block index, logical index; FAMILY a declared formal
factor   ::= ("X"|"Y"|"Z") "[" address "]" [ "^" selector ]      qec_text_input.ml:87-100
target   ::= factor { " " factor }          a product of factors
selector ::= "c[" e "," e ")" | "syndrome[" e "," e ")" | "source " ("c"|"m") "[" e "]" | "¬" selector
```

`^selector` makes a factor present only when the band's parity is 1 (addition A of
`SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md`). A merged block is addressed as `NAME[0][0]`
(`qec_text_input.ml:292-293`).

### 2.4 Statements (`qec_text_input.ml:149-330`)

| Statement | Form |
|---|---|
| allocation | `alloc ancilla[lo,hi)` / `alloc LogicalAncilla[lo,hi)` |
| physical prepare | `prepare \|+> -> ancilla[lo,hi)` |
| logical prepare | `prepare \|0>` / `\|+>` / `\|Y+>` `-> LogicalAncilla[lo,hi)` or `-> F[b][l]` |
| magic | `e magic \|T>` / `\|CCZ>` / `\|AutoCCZ>` `-> LogicalAncilla[lo,hi)` |
| **merge** | `TEMPLATE NAME = merge target [ " * PROD " v " from " lo " to " hi " if " mask " . " factor ] with ancilla[..) checks ancilla[..) -> c[..) commuting=proved` (or `required`) |
| **mergebatch** | `TEMPLATE NAME = mergebatch target { " & " target } with ancilla[..) checks ancilla[..) -> c[..) commuting=...` |
| extraction | `extract ADDR [phase=NAME] rounds=e using ancilla[..) -> syndrome[..)` |
| decode | `decode rounds=e syndrome[..)` / `decode rounds=e c[..)` |
| split | `target = split NAME` |
| destructive readout | `measure factor -> c[lo,hi)` |
| frames | `frame target` / `frame on selectors target` |
| rotation | `ppmrot([-]pi/2^e) target with e magic states rounds=e ancilla[..) c[..) requires=commuting_factors(P) commuting=...` |
| classical | `parity c[..) <- ⊕ v < n . (sel ∧ ... ∧ mask)` ; `source c[i] <- selector` |
| control | `for lo <= v < hi:` ; `when selectors:` ; `g(args)` ; `uncompute g(args)` ; `skip` |

Rules the reader and the admission checks enforce on a merge:
- **One merge is active at a time in a lexical block.** `qec_text_input.ml:200`, `:232`: "a canonical merge is
  already active in this block". A loop, a guard or a call may not cross an open merge (`:323`, `:344`,
  `:353`), and a block may not end with one open (`:363`).
- **Fixed protocol order.** `merge; extract NAME[0][0]; decode syndrome; decode c; split`, with equal rounds
  (`qec_admission/qec_surgery_completion.ml:20-39`; invariant A4, `QEC_TO_SYS_PASSES.md:114-115`).
- **Band widths.** `manc` 1, `mcheck_anc` 2r, `mout` 2r, extraction `parents · r · |S|`
  (`sysc_expand.ml:1123-1125`). For LP24 with r = 24: 48 check qubits, 48 outcome bits, 91,728 syndrome bits
  per parent block.
- **Split returns exactly the merge's operands** (`:252-254`).
- The factor count must equal the template's (`:221`); every factor's family must be of the template's base
  code (`:222-224`).
- The outcome of the measured product is the parity of the last pair of `mout`, i.e. `c[hi-2,hi)`
  (`local_plan.ml:57-58`).

### 2.5 Example from the audit program (`CainXu2026.qec`, gadget `cuccaroMAJ`, joined lines 8370-8387)

```
  alloc LogicalAncilla[0,1)
  prepare |+> -> LogicalAncilla[0,1)
  alloc ancilla[0,1)
  prepare |+> -> ancilla[0,1)
  alloc ancilla[1,49)
  merged2 LogicDataMerged0 = merge Z[LogicData[(rv_database + cin)/1480][(rv_database + cin)%1480]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,49) -> c[0,48) commuting=proved
  extract LogicDataMerged0[0][0] rounds=24 using ancilla[49,183505) -> syndrome[0,183456)
  decode rounds=24 syndrome[0,183456)
  decode rounds=24 c[0,48)
  Z[LogicData[(rv_database + cin)/1480][(rv_database + cin)%1480]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0
  alloc ancilla[183505,183506)
  prepare |+> -> ancilla[183505,183506)
  alloc ancilla[183506,183554)
  merged3 LogicDataMerged1 = merge X[LogicalAncilla[0][0]] X[LogicData[(rv_database + b)/1480][(rv_database + b)%1480]] X[LogicData[(rv_database + a)/1480][(rv_database + a)%1480]] with ancilla[183505,183506) checks ancilla[183506,183554) -> c[48,96) commuting=proved
  extract LogicDataMerged1[0][0] rounds=24 using ancilla[183554,(1 - (1 - (...)) + 2)*91728 + 183554) -> syndrome[183456, ...)
```

Later in the same gadget: `frame on c[94,96) Z[LogicData[...]]`, `1 magic |CCZ> -> LogicalAncilla[1,4)`,
then six more merges on the CCZ ports. The whole Toffoli is nine merges in sequence.

Things this text already states, which the new construct should keep stating: the measured product, the
ancilla bands, the rounds, the outcome band, the parent extraction with its syndrome band, the decode of
both, and the split. Things it does not state: any check of the merged code other than the two per round
named in the template, and any qubit of an ancilla system beyond one helper and 2r check qubits.

### 2.6 The OCaml AST (`qec_ast.ml`)

`merged_blk = { mty; mname; manc; mcheck_anc; mout; mcommuting; mfan : fan option }` (`:175-184`),
`fan = { fbinder; flo; fhi; fmask; ffactor }` (`:173`), statements `MergeOp of ltarget * merged_blk option`
(`:296`), `CondMerge` (`:297`, legacy, refused), `MergeBatch of ltarget list * merged_blk option` (`:302`),
`Extract of idx * extract_site option`, `Split of split_site option`; the file record has
`merged_decls : (string * string * int) list` (template, base, count; `:526`). The code record is
`Code.block = { name; n; k; d; stabs; log_x; log_z; phases }` (`compiler/lib/inputs/code.ml:106-117`).

Every pass that matches on `MergeOp`/`MergeBatch` would have to learn a new statement. From a search of
`compiler/lib`: `qec_admission/` (`qec_families.ml:81`, `qec_operand_families.ml:6-9`, `qec_scalar_scope.ml:17-20`,
`qec_surgery_completion.ml:28-29`, `qec_surgery_preparation.ml:21`), `qppm_to_qec/` (`local_plan.ml`,
`rules1.ml:1341`, `:1466`, `:2631`, `lower_passes.ml:401`, `qec_blocks.ml:31`, `:74`, `:152`,
`spacelike.ml`, `spacelike_chain.ml`), `export/lean_export.ml:221-243`, `qec_to_sys/sysc_expand.ml:1961`,
`:2026`, `:2200`, `sysc_listing.ml:1696`, and `legacy_r2/` (`rules2.ml`, `ssa_check.ml:597-605`).

### 2.7 The Lean side: three places, two dialects

| Module | Role | What it knows about joint measurement |
|---|---|---|
| `FormalRV/QParamQEC/Syntax.lean` | the AST mirror of `qec_ast.ml` (`:4-9`) | `Stmt.mergeBatch (targets : List LTarget)` with **no** descriptor (`:111`); `MergedBlock` has no family field (`:55-62`); `LFactor` has no selector (`:23-29`); `File.mergedDecls` (`:227`) |
| `FormalRV/Compile/Artifact/ArtifactRead.lean`, `ArtifactSurface.lean` | the total reader and printer of the canonical compiler text (`ArtifactRead.lean:4-10`) | reads `canonical_product` with the one literal suffix (`:752-761`) and `= merge ... with ancilla.. checks ancilla.. -> c.. commuting=` (`:846-862`); prints `mergebatch` bare (`ArtifactSurface.lean:169`); no reader arm for `mergebatch`, `canonical_batch`, `* PROD` or `^` (searched: none) |
| `FormalRV/QParamQEC/File.lean`, `ParserProgram.lean`, `Statements.lean` | the older resource-projection reader (`anc[lo,hi)` bands, `QEC.Kernel.QECStmt`) | `<code[[n,k,d]]> T = mergeBatch F & F with anc[lo,hi)` and `mergeBatchHR` (`File.lean:2082-2160`, `ParserProgram.lean:415-490`); obligations C11 physical disjointness (`File.lean:1372-1393`), C11′ logical disjointness plus an ancilla floor (`:1395-1447`), C12 GF(2) independence (`:1449-1507`), merged `k = Σk − t` (`:1529-1556`) |

Also `FormalRV/Compile/Code/CanonicalProduct.lean` (the merged code of a canonical product keeps each
distinct block once).

Two facts for the design:
- The Lean mirror already lags the OCaml AST on the neighbouring forms (merge families, selected factors,
  batch descriptors). `SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:203-212` gives the reason: a new field
  breaks about 129 library files and a new constructor about 37; that document chose an additive leaf module.
  A first-class surgery statement in `Syntax.lean` meets the same cost.
- The older dialect's `mergeBatchHR` is the nearest prior statement of the paper's hypothesis. It checks only
  that the products are logically disjoint and that the band is at least as wide as the heaviest operator; its
  own comment says the `Õ(kω)` bound is not derived and that a parsed `mergeBatchHR` says "NOTHING about a
  gadget existing to serve it" (`File.lean:1413-1420`). It names no ancilla system either.

## 3. How a logical PPM on an LP24 block is lowered today (staged compiler)

Sources: `docs/design/QEC_TO_SYS_PASSES.md` §3, §4.2, §4.2a, §4.6a; `compiler/lib/qec_to_sys/sysc_expand.ml`
(`expand_merge`, about `:1110-1350`; helpers `:349-462`), `sysc_templates.ml` (C2), `sysc_listing.ml` (L1-L3).

### 3.1 The template (`QEC_TO_SYS_PASSES.md:133-137`, `sysc_expand.ml:1162-1165`)

For `merge P̄ = ∏ P_f` with helper `h` in `|+>` (the `.qec`'s `prepare |+> -> ancilla[..)`), each of r rounds is:

```
H c0;  controlled-P_f from c0 onto the representative of every factor f  [Z c0 if a row is negative];
CNOT c0 -> h;  measure X c0 -> out[2s];     H c1;  CNOT c1 -> h;  measure X c1 -> out[2s+1]
```

then `split` is `measure Z h`. `c0` measures `P̄ ⊗ X_h`, `c1` measures `X_h`; the product's outcome is the
parity of the last pair. r is the code's declared distance: 24 for LP24 (`sysc_expand.ml:1122`). The parent
blocks' own r rounds of base checks are the separate `extract` statement.

How the controlled-P_f is produced depends on the logical index:
- **Literal index:** the row's gates are inlined, one two-qubit gate per site, all from `c0`
  (`sysc_expand.ml:1134-1139`).
- **Symbolic index** (every data factor of CainXu, `(...)%1480`): a call of the representative helper
  `logicalLadder<K>(sel, cq, dbase)`, a `case sel:` with one arm per declared row, 1,480 arms
  (`sysc_expand.ml:371-376`, `:1144-1161`). The helper's step is its heaviest arm.
- **`--opt fan-ladders`:** the helper is `fanLadder<K>(sel, cq, dbase, cw)`. The control is copied into a
  workspace of M cells by ⌈log₂ m⌉ doubling layers, the row's sites are cut into m chunks of ⌈w/m⌉ each driven
  by one cell, then the tree is undone. m is the power of two up to `min(256, max_parallel_gates)` that
  minimizes `2 + 2·log₂ m + ⌈w/m⌉` (`sysc_expand.ml:386-433`, cap `fan_cap = 256` at `:402`;
  `QEC_TO_SYS_PASSES.md:480-491`). One workspace group of width M per merge, defined before its rounds
  (`sysc_expand.ml:1142`, `:1153-1156`, `:1295`).
- **`--opt cat-checks`:** a family merge, or a literal product of more than 8 sites, is measured through a cat
  state with one cat qubit per member or per chunk of 4 gates (`QEC_TO_SYS_PASSES.md:380-394`,
  `sysc_expand.ml:1168-1222`, `:1261-1306`). It needs literal representatives, so it does not apply to
  CainXu's symbolic factors (`:1262-1263`).

### 3.2 What the installed listing shows (`CainXu2026.sysprog`, gadget `cuccaroMAJ`, lines 8-210)

Machine of that listing (header): `gate2q_ns: 20000`, `measure_ns: 400000`, `route_latency_ns: 1000`,
`max_parallel_gates`, `qubits` and `decoders` 10¹², `factories: 1160`.

```
  @22824000 ns  request_ancilla  count=1   ancilla[rv_anc + 97006]                     the helper h
  @22834000 ns  request_ancilla  count=48  ancilla[rv_anc + 97007:rv_anc + 97054]      2r check qubits
  for 0 <= rv_s9 < 24 every 30641000 ns:
    @22934000 ns  H  ancilla[rv_anc + 2*rv_s9 + 97007]
    @22944000 ns  call logicalLadderZ((cin + rv_database)%1480, rv_anc + 2*rv_s9 + 97007, 5278*((cin + rv_database)/1480))
    @53585000 ns  route ...
    ... 182 CZ onto the port block (logZ[0] of the fresh LogicalAncilla block), then CNOT c0 -> h ...
    @57266000 ns  measure  basis=X  ancilla[rv_anc + 2*rv_s9 + 97007]  -> c[rv_qrec + 2*rv_s9]
    ... H c1; CNOT c1 -> h; measure X c1 ...
  for 0 <= rv_r11 < 24 every 951000 ns:
    call surfaceRound(5278*((cin + rv_database)/1480), ...)        the data block's 24 base rounds
    call surfaceRoundLogicalAncilla(rv_anc, ...)                   the port block's 24 base rounds
  ... three decodes, measure Z h, releases
```

- The ladder call is charged 30.641 ms: 1,532 gates × 20 µs + a 1 µs route, the heaviest Z row. The mean Z
  row would be 14.2 ms, the mean X row 8.8 ms.
- One merge with one data factor therefore costs about 24 × 30.64 ms = 0.735 s of ladders, against
  24 × 0.951 ms = 22.8 ms for the block's 24 rounds of all 3,822 base checks. The serial ladder is 32 times a
  full extraction round. The gap report's S4 line quotes a close figure ("31.6 ms serial ladders",
  `CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md:291`; round period "31.6 ms against 1 ms", `:256`).
- A port block is a whole fresh LP24 block (5,278 qubits, `request_ancilla count=5278 patch`) used at logical 0.

### 3.3 What the checkers establish about a merge

| Check | What it reads | What it establishes for a merge |
|---|---|---|
| P1 A1-A5 | the `.qec` | code well-formed; index below k; each representative commutes with every check; protocol order and band widths; records SSA (`QEC_TO_SYS_PASSES.md:107-116`, §4.1) |
| C2 | the P2 output (VPC) | Stabilizer simulation of the emitted rounds plus the split on the Choi state: the reported outcome equals the declared signed product, and the data returns to the code up to a Pauli frame affine in the outcomes (`sysc_templates.ml:319-411`; `QEC_TO_SYS_PASSES.md:144-158`). One simulation per merge shape, over the possible identifications of blocks (at most 5 symbolic blocks, `:341`). A dispatched factor is simulated at representative 0; the other representatives follow by the template lemma (`Ladder.ctrl_list_prod`, `ctrl_neg`, `ctrl_conj`), and every helper arm is checked against its declared row (`QEC_TO_SYS_PASSES.md:171-180`). Fan arms: the arm rule and the callers' rule (`sysc_templates.ml:787`, `:888`). |
| C4 | VSC | every ancilla requested before use and released; a route before every two-qubit gate |
| C5 | ASC | allocated indices injective per namespace and within the declared totals |
| C6 | TSC | per-qubit and per-record program order kept; each trip fits its period; every capacity within the machine (`QEC_TO_SYS_PASSES.md:68`) |
| K4-K6 | each later stage against the one before | the listing keeps the operations C2 validated (`QEC_TO_SYS_PASSES.md:1207-1217`) |
| L1 | the final listing | helper discipline; each round-helper check simulated against its declared row; each ladder or fan arm is exactly the controlled declared row (`:1100-1113`) |
| L2 | `.qec` unit against listing unit | census: rounds per present slot, decoded bits, magic states, calls; the listing must hold at least the demand (`:1114-1127`) |
| L3 | the final listing | every decoded band is written bit for bit before its decode; every syndrome bit is decoded (`:1129-1131`) |

What no check establishes: fault tolerance. `distance=unclaimed` in the template; "Noise and fault tolerance
are out of scope" (`QEC_TO_SYS_PASSES.md:158`); the fan ladder is "Not fault tolerant, like the serial ladder
it replaces" (`:524-526`). A single check qubit coupled to 1,532 data qubits is not a distance-preserving
measurement. The current lowering is an ideal-semantics implementation with an honest gate count.

### 3.4 Why two PPMs on the same block run one after another

1. **The `.qec` cannot say otherwise.** One merge is open at a time; a second `merge` before the `split` is a
   parse error, and no loop, guard or call may sit inside (section 2.4). Each merge is followed by its own
   `extract` of every parent block for 24 rounds. Two PPMs on one block are two complete
   merge-extract-decode-split regions, and the block is extracted twice.
2. **R1 emits them that way.** `local_plan.ml:62-69` builds each measurement as one closed region. The only
   joint form is `place_batch` under `--opt batch` (`:107-141`), used for the three twisted CCZ readouts.
3. **P6 keeps per-qubit order, and a ladder call covers the block.** A call is a barrier whose footprint is
   every qubit its callee may touch (`sysc_schedule.ml:785-802`). `logicalLadder<K>` has 1,480 arms, whose
   union is 3,854 (X) or 4,520 (Z) of the block's 5,278 qubits, so two calls on one block always conflict.
   Even with exact supports they would: 98.5-99.7 % of row pairs share a qubit (section 1.3).
4. **Concurrent trips on a shared block are refused or listed.** The family path runs members together only
   when `members_injective` proves distinct blocks (`sysc_expand.ml:1263`; `QEC_TO_SYS_PASSES.md:528-545`);
   overlapping members on a shared block are "C6 trips unverified" (`:557-562`). The independent VM refuses
   overlapping trips that borrow one input: `LOOP_BORROW_OVERLAP` (`ftq_vm/ocaml/resource_vm.ml:2001-2034`;
   `SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:61-63`).
5. **Even the batch would serialise on the data.** R2's `batch_circuit` shifts product i's data ladder to
   start when product i−1's ends (`SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:321-322`).

So serialisation today is structural at three layers (language, R1, scheduler), and it is also physically
forced for the present template, because each product's ladder acts on overlapping data qubits from its own
single control.

## 4. What exists and can be reused

| Piece | Where | State |
|---|---|---|
| `mergebatch` / `canonical_batch` text, AST, R1 placement with per-product slices | `qec_text_input.ml`, `qec_print.ml`, `qec_ast.ml:302`, `local_plan.ml:107-141` | present, OCaml only |
| Admission of a batch region as one surgery region | `qec_surgery_completion.ml:29` | present |
| Lean lemmas on batch slices (`batchSlice_disjoint`, `batchSlice_within`, `batchLadders_ordered`) | `FormalRV/PPM/Semantics/SelectedMeasurement.lean` (per `SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:198-201`) | additive leaf, not in the aggregator |
| Lean obligations for a parallel seam (C11, C11′, C12, `Σk − t`) | `FormalRV/QParamQEC/File.lean:1372-1556` | older dialect only |
| Round helper per declared code, with per-check simulation | P2 templates, L1 | present; one helper per code (and per phase) |
| Check phases in a code block | `phase NAME every p checks [lo,hi)` | present (P1 of cold storage) |
| Multi-code files, `--codes-from` | `MULTICODE_LAYOUT.md`, `prepare_qec.ml` | present |
| Staged lowering of a batch | `sysc_expand.ml:2026` | **refused** |

## 5. The `.sysprog` side

### 5.1 If a new `.sysprog` operation were added (the S1 phase 2 pattern)

By analogy with the masked block-product ladder of `plan_2026_10_05/S1_fanout_shared_blocks.md:147-161`
("a parser and printer in OCaml and in Lean (`QParamSys/Parser.lean`), the OCaml and Python VMs (charge,
footprint = the block), C2 (simulate the op at instances, product computed independently), and the L2
census"; 7-10 days), an operation "measure a set of commuting logical Paulis on one block with an explicit
ancilla system" would touch:

| Layer | File | Change |
|---|---|---|
| `.sysprog` AST and printer | `compiler/lib/syntax/sys_ast.ml` (`opkind`, `:323-421`; printer `:431-446`; counts `:948-973`) | a new operation kind with its operands (block, ancilla band, outcome band, the set) |
| scope and export | `compiler/lib/qec_to_sys/sys_scope.ml:49`, `:133`; `compiler/lib/export/sysc_lean.ml`, `lean_export.ml` | index scoping and the Lean export of the new node |
| Lean parser | `FormalRV/QParamSys/Parser.lean` (operation words `:253-267`; duration table `:897-906`), `RoundTrip.lean`, `FromSys.lean` | a production, its duration key and the round-trip |
| OCaml VM | `ftq_vm/ocaml/resource_vm.ml` (operation table `:2131`; durations `:4566`; operand shapes `:4572-4623`; demand `:4665-4687`) | charge (time, gate slots, routing, classical bits), footprint, lifetimes |
| Python VM | `ftq_vm/sysprog.py` (operation classes `:22`, `HOLD_KEYS` `:26`, `:490-563`, `:700`) | the same, independently |
| C2 | `sysc_templates.ml` `simulate` | either a native rule for the op (trusting its semantics) or an expansion to gates for simulation |
| L1 / L2 / L3 | `sysc_listing.ml`, `sysc_prove.ml` | L1 has no template to compare an opaque op with; L2 needs census entries (rounds, decoded bits); L3 needs its written bands |
| K4-K6, C4, C5, C6 | `sysc_keep.ml`, `sysc_syscall.ml`, `sysc_alloc.ml`, `sysc_schedule.ml` | the operation's canonical key, its requests and routes, its ancilla width, its footprint and duration |

The weak point of this route is that an opaque operation carries its own cost model. Its duration and its
ancilla count would be declared, not derived from gates, which is what the owner's rules forbid for a paper
assumption ("charge every operation and ancilla"; no machine service for a compilation trick,
`SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:360-361`).

### 5.2 If the `.qec` construct is lowered to existing operations (no new `.sysprog` operation)

When the `.qec` states the ancilla system as explicit rows, the merged code is a declared check set over the
block's data qubits and the ancilla qubits. Its lowering is then made of forms the listing already has:

| Step of the surgery | Existing form |
|---|---|
| allocate and initialise the ancilla system | `request_ancilla count=|A|`, `H` loops (as the port block preparation, listing lines 2-4) |
| one round of the merged code | a round helper generated from the declared rows, like `surfaceRound(dbase, abase, cbase)`: one check qubit per row, CNOT/CZ per site, `measure` into a syndrome band |
| r rounds | `for ... every <round>:` over that helper |
| outcomes of the measured logicals | `parity c[..) <- ⊕ ...` over the declared product of merged checks (record parity exists) |
| decode | `decode_syndrome rounds=r` on the merged syndrome band and on the outcome band |
| split | `measure` every ancilla qubit in the declared basis, then `release_ancilla`; frames by `pauli_frame_update` |

Consequences:
- **Parser, printer, Lean `QParamSys/Parser.lean` and both VMs are unchanged.** Every gate, measurement,
  request, route and decoded bit is an ordinary listed operation, so the VM charges it without a new rule.
- **C2 gets a new certificate kind, not a new op.** For a declared system it must show: (i) the merged checks
  commute; (ii) every measured logical is the declared product of merged checks (a GF(2) identity on rows);
  (iii) after the split the block is back in the base code up to a frame affine in the outcomes. (i) and (ii)
  are sparse GF(2) checks on the declared rows. (iii) is the existing Choi-state simulation, now on
  n + |A| qubits.
- **L1 reuses the round-helper rule** (each requested check qubit is one check, simulated against the row of
  the syndrome bit it writes, `QEC_TO_SYS_PASSES.md:1104-1109`), with the merged code's rows as the declaration.
- **L2 gains entries** for the merged rounds and the merged syndrome bits; the `.qec` statement names both.
- **C5/C6** see a wider ancilla group and a longer round; no new rule.
- **Time, order of magnitude only (MODEL):** a merged round is a round of low-weight checks. If its depth is
  like the base round's (0.951 ms on the installed listing), 24 rounds are about 23 ms, against 0.735 s per
  data factor today. This is a property of having an LDPC ancilla system at all, and it holds for one
  measured logical as well as for many. It is what the gap report's S4 line models
  (`CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md:291`).
- **What stays unpaid is the construction.** The rows of the ancilla system must come from somewhere: a
  generator pass in R1 that implements a cited construction and prints its rows, checked by (i)-(iii). If no
  cited construction yields a system for the sets the program needs on this code, the statement cannot be
  emitted, and that is the paper's gap, stated on the artifact.

## 6. Extension points for a first-class `.qec` construct (input to the design step)

These follow from the grammar as it is; they are options, not a design.

1. **Where an ancilla system can be declared.** The `codes:` section already holds two kinds of rows: code
   blocks as explicit matrices, and template lines as pinned descriptors. An ancilla system fits the first
   kind: a named block with a header, its own rows and its link to a base code. The reader hook is
   `Qppm_parse.parse_codes_block` plus the template partition at `qec_text_input.ml:392-394`; the Lean hook
   is `readCodes` (`ArtifactRead.lean:763-777`) and `CodeBlock` (`Syntax.lean:210-221`).
2. **What the declaration must carry so that nothing is implicit:** the base code; the measured set (logical
   products in the base's declared basis); the ancilla qubit count; the merged checks as rows over data and
   ancilla sites (today's `oper` has one index space, so rows need a way to name ancilla sites); for each
   measured product, which merged checks multiply to it; the split basis; the rounds. Distance of the merged
   code is either claimed with a certificate or printed `unclaimed`, as today.
3. **What the statement must carry:** template or system name, a binding name, the list of products
   (the `&` separator of `mergebatch` is available), the ancilla band of width |A|, the check-qubit band, the
   rounds, the outcome band with one slice per product, `commuting=`. The region shape of section 2.4
   (statement, `extract NAME[0][0]`, two decodes, `split`) can stay, which keeps
   `qec_surgery_completion.ml` nearly as it is.
4. **The single-active-merge rule can stay** if the set is one statement. It is the set that is parallel, not
   two open merges.
5. **Symbolic logical indices are the hard constraint.** A declared system has literal rows, but the program
   addresses logicals as `(base + i) % 1480` and blocks as `(base + i) / 1480`, with `base` a gadget
   parameter. Options the design has to choose between: (a) systems declared for index patterns and selected
   by a `case` on the index, as `logicalLadder<K>` selects a row (1,480 arms there; the number of *sets* is
   far larger); (b) a system that measures a fixed large set of which the statement uses a sub-pattern, when
   the construction supports "restricted patterns" (`main.tex:439`, H3 in R1); (c) a layout pass that makes
   the measured indices literal per block (it changes the program's addressing); (d) a basis change so that
   the needed sets are translates of one another under the code's cyclic symmetry (length-91 circulant), so
   one system serves all shifts. Which of these a cited construction supports on LP24 is not known here.
6. **Mixed products.** The program's PPMs are two-body: one data logical times one port logical
   (`Z d · Z p` and so on, section 1.4). A set of t such PPMs touches one data block and t port blocks. The
   paper's multi-block form uses a bridge between two ancilla systems (`main.tex:441`, H8 in R1). The
   declaration needs either rows spanning several blocks or a declared bridge.
7. **Reader strictness.** Both readers compare template suffixes with one literal string. A new declaration
   kind should be parsed structurally (rows), not as another pinned sentence, or every construction variant
   becomes a reader change in OCaml and in Lean.
8. **Lean cost.** Adding a constructor to `Stmt` or a field to `CodeBlock`/`File` in `Syntax.lean` rebuilds
   its dependents and breaks non-wildcard matches (the survey in
   `SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md:203-212`). A `.qec` that contains the new statement is
   unreadable by the Lean artifact reader until that reader has the arm. Which Lean modules read the CainXu
   `.qec` today was not surveyed here.
9. **Program-file rules that apply:** no `#` comments in `.qec`; the stage is a folder (header, gadget files,
   `main`, `sources`), and the declaration would live in the header file `NAME.qec` with the code block; a
   large ancilla system adds rows there (the LP24 block is already 11.5 MB of the header).

## 7. Not found / not done

- Weight 66 for any LP24 logical row: not found (section 1.2).
- A declared ancilla system, bridge or merged-code check matrix in any `.qec`, `.sysprog` or code file of the
  repository: not found. `FormalRV/QEC/Codes/LiftedProduct/LPSurgeryCostModel.lean` exists by name; I did not
  read it.
- Whether a lighter or more structured LP24 logical basis exists (for example minimum-weight representatives,
  or a basis aligned with the circulant symmetry): not computed. It needs a GF(2) search beyond this task's
  budget, and it decides the figures of section 1.3.
- The cited constructions themselves (ancilla size, hypotheses): R2's task; nothing was read for it here.
- No compile, VM run or Lean build was done. The time figures of section 3.2 are read from the installed
  listing; those of section 5.2 are a model.
