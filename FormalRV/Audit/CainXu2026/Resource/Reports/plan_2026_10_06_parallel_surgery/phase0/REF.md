# Phase 0, item REF: the six references that were unread on 2026-10-06

Date: 2026-10-06. Read-only study of sources under `Library/`, plus two small scripts. Nothing was compiled.
This item answers open question Q8 and decision D14 of `../DESIGN_parallel_surgery.md`.

## Result

**None of the six references supports the paper's two assumptions for a parallel layer on a high-rate block.**
The assumptions are 2d/3 rounds per layer (CX:766) and an ancilla of gamma x (6P/r) with gamma = 1-3 (CX:778).

- **Size.** The sentence that carries the "1-2x" figure cites `zhang2025time` (CX:753). That paper does not contain it.
  Its two figures stop at 30 and 50 operators, on codes of distance 16 and 5, and its cheapest plotted cost there is
  4.3 n to 4.9 n. The figure matches a different cited paper, `zheng2025high` (H:743-747), which is already in the
  gap statement as numerical and same-type only.
- **Rounds.** Every one of the six states d code cycles (or Theta(d)) for a surgery or measurement step, except
  `xu2025batched`, whose one-round result holds for a batch of identical surgeries on many blocks.
  [Corrected in verification: in `xu2024fast` the d cycles are the preparation of the ancilla code; the
  interaction with the data block is of constant depth. See section 2.3 and the Verification section.]
- **Mixed ZX layers.** No reference gives a one-step construction for a layer that mixes ZZ and ZX products at
  bounded ancilla. Zhang-Li does it in two to four rounds of same-type measurements with ancilla logical qubits.
- **Lifted-product codes.** Only `gu2026` constructs a parallel gadget on an LP subfamily. Its codes have rate at
  most 1/d, LP24 is not in the family, and its distance statement for that family is a numerical search at k = 8.

The sentence "subject to the unread references" in the design and the gap template can be removed. Section 5 gives
the replacement text.

## 0. Labels, tags and scripts

| Label | Meaning |
|---|---|
| QUOTED (file:line) | text or a table entry read at that line |
| COMPUTED (script) | printed by the named script from files under `Library/` |
| MODEL (script) | arithmetic on quoted values; no code was built and no distance was computed |

| Tag | File under `Library/` | Bibliography key (CX `main.bbl` line) |
|---|---|---|
| CX | `2603.28627/source/main.tex` | the audited paper |
| ZL | `2408.01339/source/arxiv.tex` | `zhang2025time` (bbl:615) |
| XB | `2510.06159/source/main_arxiv.tex` | `xu2025batched` (bbl:462) |
| XF | `2407.18490/source/main_arXiv.tex` | `xu2024fast` (bbl:687), `xu2025fast` (bbl:265) |
| XC | `2308.08648/source/Main2.tex`, `SI.tex` | `xu2024constant` (bbl:230) |
| CO | `2110.10794/source/apssamp.tex` | `cohen2022low` (bbl:250) |
| QG | `2603.05398/source/main.tex` | `gu2026qgpuparallellogicquantum` (bbl:732) |
| H | `2510.08523/source/main.tex` | `zheng2025high`; read in `../notes/R2_cited_constructions.md` |

Scripts, both re-runnable from any directory, each under 100 MB and a second:

| Script | Reads | Prints |
|---|---|---|
| `REF_zhangli_fig_extract.py` | `Library/2408.01339/source/cost.pdf`, `costII.pdf` | the plotted points of ZL's two cost figures |
| `REF_model_numbers.py` | nothing | formulas of the references at the paper's parameters and at LP24 |

Depth of reading. ZL: main text, theorem statements, cost and general-Pauli appendices; proofs not read. XB: main
text sections on BSE and batched Cliffords, formal BSE theorem, the single-shot surgery note, the compilation
lemmas; the BSE proof and the BB cultivation appendix not read. XF: summary, GPPM section, gadget table, adder
section; the homomorphism proofs not read. XC: main text on teleportation and discussion, Methods on
teleportation, SI distance theorem and parallel teleportation. CO: whole main text by statement; appendix proofs
not read. QG: overview, product-surgery lemma and theorems, limitations, fault-tolerance section, discussion,
overhead tables; code-construction proofs and the gate appendices not read.

## 1. What the paper takes from each reference

| Key | Where CX cites it | For what |
|---|---|---|
| `zhang2025time` | CX:228, :236, :409, :439, :753 | "parallel surgery operations" (CX:228); the scheme that `cowtan2025parallel` improves (CX:439); "hundreds of logical operators on distance-~10 codes with ancilla overhead on the order of 1-2x the code size" (CX:753) |
| `xu2025batched` | CX:238 | "single-shot surgery", which "could remove the requirement for d ~ 20 cycles per operation"; stated as future improvement |
| `xu2024fast`, `xu2025fast` | CX:171, :236, :238, :755 | PPMs in the operation zone (CX:171); "alternative approaches such as homomorphic measurements" (CX:755) |
| `xu2024constant` | CX:162, :177, :190, :295, :526, :536 | codes, atom motion, noise model; not cited for parallel surgery |
| `cohen2022low` | CX:194, :236, :409, :414 | origin of code surgery; single-operator ancilla |
| `gu2026qgpu...` | CX:439 | "restricted patterns of Z-type and X-type logicals with an ancilla size O(n)"; one of four bases for "more advanced schemes ... can approach this goal" |

## 2. Reference by reference

### 2.1 Zhang-Li, arXiv 2408.01339 (`zhang2025time`)

**Set measured at once.**
- Any set of Z-type (or X-type) logical operators of one block, with arbitrary overlap of supports and of logical
  qubits (ZL:151, :170-171). Two schemes: devised sticking (one ancilla system on the union of supports) and
  brute-force branching (ZL:138, :149).
- General commuting Pauli sets, including Y and mixed X/Z terms: not in one step. Each operator gets "one (or
  three in some cases) ancilla logical qubit(s)" and the set is measured by "two rounds (or four rounds in some
  cases) of simultaneous measurements on X and Z logical operators" (ZL:1361). The set must first be made
  "regular" (ZL:1150, :1258, :1315). Operators with anticommuting X and Z parts need ancilla logical qubits in
  |y+> and a Y-basis readout, by a transversal S gate or distilled |y+> states (ZL:1123, :1147, :1337).

**Ancilla size.**
- A measurement sticker is the hypergraph product of a glue code H_G with a repetition code of distance d_R
  (ZL:453-457). The glue code has n_G <= n_N + 2(k_N - q)(q + 1) bits and r_G <= w_max(H_X) n_N + 2(k_N - q)(q + 1)
  checks, where n_N is the size of the union of supports, q the number of operators and k_N - q the number of
  unwanted logicals inside the union (ZL:849-853).
- Distance needs d_R = d (ZL:186, :1342). Printed bounds: O(n_N d q) for devised sticking, O(n_N d t) at logical
  thickness t (ZL:207, :227, :1342-1344); O(L d q (d + log q)) for branching (ZL:1355). For q = Theta(k), "the
  bound n_N = Theta(n) is applicable" (ZL:207), so the ancilla is O(n d) at best: "O(kd) x Theta(d)" in its own
  table (ZL:218).
- The paper's numbers. COMPUTED (`REF_zhangli_fig_extract.py`), median over 100 random sets of Z operators that
  each act on up to 5 logical qubits (ZL:196, :1350):

| Code | q | devised sticking, t = 1 | devised sticking, t = q | branching, t = 1 | branching, t = q |
|---|---:|---:|---:|---:|---:|
| [[1922,50,16]] | 1 | 1,264 = 0.66 n | 1,264 | 1,264 | 1,264 |
| [[1922,50,16]] | 10 | 8,556 = 4.45 n | 8,219 = 4.28 n | 19,545 = 10.2 n | 22,083 = 11.5 n |
| [[1922,50,16]] | 30 | 9,461 = 4.92 n | 9,995 = 5.20 n | 35,369 = 18.4 n | 66,016 = 34.4 n |
| [[578,162,5]] | 10 | 1,531 = 2.65 n | 1,471 = 2.55 n | 3,181 = 5.50 n | 3,842 = 6.65 n |
| [[578,162,5]] | 50 | 2,765 = 4.78 n | 2,486 = 4.30 n | 18,753 = 32.5 n | 21,653 = 37.5 n |

  The largest q plotted is 30 (of k = 50) and 50 (of k = 162). The only plotted points with q > 1 at or below 2 n
  are q = 5 on the distance-5 code. Whether "qubit cost" counts check qubits is not stated in the parts read.
  [Added in verification: the ratios "x n" divide by the data qubits n of the memory. They are not gamma in the
  paper's unit (data qubits plus one basis of checks, CX:774). The conversion is not established, because the
  content of "qubit cost" is not stated. The source read is arXiv v3 (files dated 2025-03-11); the journal text
  was not compared.]
- MODEL (`REF_model_numbers.py`, section 2). A sticker has at least (d - 1) n_N qubits. It is within gamma x n
  only if the union of supports is at most gamma / (d - 1) of the block (this uses n_G >= n_N, which holds for
  the coarse code at ZL:845 and is our reading of the duplication construction at ZL:915 for the fine code; the
  proof was not read): 33 % at d = 10 and gamma = 3, 15.8 % at
  d = 20, 13.0 % at d = 24. On LP24 with the whole block as support: at least 121,394 qubits (23.0 n), and
  167,258 (31.7 n) with one check column per X check. One operator of weight 224 (CX:450): 5,152 to 21,280 qubits
  (0.98 n to 4.03 n).

**Rounds.** "repeat this for d_T times" (ZL:181); "Usually, we take d_T = Theta(d)" (ZL:205). A constant-time
variant is named as a possibility only (ZL:205).

**Distance and fault tolerance.** Theorem: the deformed code is LDPC and has distance at least min(d/|S|, d_R),
with |S| = 1 available (ZL:185-190, :805). This is a code-distance statement. No fault-distance theorem, no
measurement-error analysis, no threshold and no logical-error simulation were found; the numerics are qubit
counts only.

**LP codes, mixed products.** Any qLDPC code, including subsystem codes (ZL:106), so LP24 is covered in principle.
The two example codes are hypergraph-product codes (ZL:124, :207, with the HGP reference). Mixed products: see
above.

**Does it support CX:766 and CX:778?**
- CX:753 attributes to it "up to hundreds of logical operators on distance-~10 codes with ancilla overhead on
  the order of 1-2x the code size". Not found in ZL. ZL has no code of distance near 10, no point above 50
  operators and no cost at or below 2 n beyond q = 5. The figure does match H:743-747: "for the largest SC code
  with 245 logical qubits, our scheme performs ~200 randomly sampled logical measurements in parallel with
  roughly twice the memory overhead". That the citation at CX:753 is misplaced is our inference.
  [Added in verification: the code in question is listed as [[1125, 245, <= 10]] (H:137, H:717), which matches
  "distance-~10" as well. H:743 states the factor of 2 for "the space-time cost relative to the memory
  overhead"; whether it is a pure qubit ratio was not checked. CX:778 itself cites `zheng2025high`, not
  `zhang2025time`, for gamma ~ 1-2 at d ~ 10.]
- gamma = 1-3: not supported. ZL's own scaling is O(n d) for a layer of Theta(k) measurements.
- 2d/3 rounds: not supported; ZL states Theta(d) without a constant, and a ZX layer costs two to four rounds of
  simultaneous measurements.

### 2.2 Xu et al., arXiv 2510.06159 (`xu2025batched`)

**Set measured at once.** The same operation on many blocks: "batched fault-tolerant operations that apply the
same logical gate across many code blocks in parallel" (XB:133); "each gadget must apply the same logical gates to
multiple blocks of the same code in parallel" (XB:155). It does not address many different logicals of one block.
QG states the contrast: XB executes "the same logical operations in parallel across multiple patches" (QG:203).

**Ancilla size.** Batched syndrome extraction on k_C blocks uses 2(n_C - k_C) ancillary blocks of the same code
and a classical [n_C, k_C, d_C] LDPC code with d_C >= d (XB:226). MODEL (`REF_model_numbers.py`, section 5): 1.5
ancilla blocks per data block for the [7,4,3] Hamming code and 6 for the [12,3,6] code, the two codes simulated
(XB:236). For single-shot surgery the blocks are copies of the merged code (XB:1981, :2008).

**Rounds.** One round of syndrome extraction and a constant-depth circuit (XB:221, :226). "a single round suffices
if we measure the merged code stabilizers using the BSE gadget" (XB:1981).

**Distance and fault tolerance, with hypotheses.**
- The formal theorem needs H_C^1 full rank, H_C and (H_C^1)^T expanding with delta < 1/4, H_C LDPC and
  d_C = Omega(d) (XB:1446-1452).
- The proof is for "a phenomenological noise model" (XB:1405, :1984), with "a minimum-weight decoder ... and fast
  classical computation" (XB:192).
- The surgery result is a success probability 1 - O(p^{d/4}) for surface-code patches and an extension to the
  homological-measurement framework (XB:1988, :2008-2053).
- Simulations: preparation of |0> on toric codes of distance 3 and 5 (XB:234-236). No surgery simulation was
  found. No classical code with d_C >= 20 is named.

**LP codes, mixed products.** "arbitrary CSS qLDPC codes" (XB:135). LP codes are not treated separately. The
surgery note covers one Pauli type per merged code (XB:1984).

**Does it support CX:766 and CX:778?** No, and the paper does not claim it: CX:238 lists it under improvements
that "could remove the requirement for d ~ 20 cycles per operation". It would apply to a layer only if the layer
is a batch of identical merged codes on at least k_C blocks. The layers of CX:763-764 are different products on
different logical qubits of the processor and factory blocks. XB itself bounds the cost of non-identical
patterns: a worst-case compilation overhead of Omega~(k_1) (XB:817-821).

### 2.3 Xu et al., arXiv 2407.18490 (`xu2024fast` / `xu2025fast`)

**Set measured at once.** On a hypergraph-product code in its canonical basis the logical qubits form a
k_1 x k_2 grid. A "Grid PPMs" gadget measures the products of one Pauli type over a product pattern
{e_r x e_c} of row subsets and column subsets (XF:1146-1160). "the main constraint is that inheriting the product
structure, the pattern of Pauli products needs to form a grid structure" (XF:249). The number of parallel PPMs
equals the number of logical qubits of the ancilla code (XF:461, :820). This is a Steane-type measurement with
homomorphic CNOTs, not surgery.

**Ancilla size.** An ancilla code and a mask code obtained by puncturing and augmenting the base classical codes;
"the data, the ancilla, and the mask code are all of size O(k)" (XF:1189). No finite-size numbers.

**Rounds.** "it only takes d + O(1) code cycles" (XF:1189); "one logical cycle (consisting of d code cycles for a
distance-d code)" (XF:271). [Corrected in verification: the d cycles are the ancilla preparation, not an extra
cost. XF:1189 says "only step 3 of Alg. ... takes d cycles while other steps are of constant depth", and step 3
of the algorithm (XF:1166-1188) is the preparation of the ancilla and mask codes by "measuring d rounds of
stabilizers". The earlier text added a second d.] The transversal CNOTs with the data block and the readout are
of constant depth. Whether ancilla codes can be prepared ahead of time, so that the data block waits fewer than
d cycles per layer, is not discussed in the lines read: not established. Single-shot preparation is shown only
for 4D homological product codes (XF:1876-1877).

**Distance and fault tolerance.** Argued from a large-distance ancilla, constant-depth transversal CNOTs and
fault-tolerant preparation and readout (XF:461, :1046). No threshold theorem for the gadget and no simulation:
"Another important direction is efficient decoding and numerical simulations of our protocol" (XF:1453).

**LP codes, mixed products.** HGP only. "could potentially be also generalized to other product codes, such as
lifted product codes" (XF:178). Mixed X/Z patterns are "possible ... if combining the homomorphic CNOT with other
Clifford operations such as the fold-transversal H-SWAP gate"; "we focus only on these CSS-type GPPMs" (XF:1191).

**Does it support CX:766 and CX:778?** Not as stated.
- Rounds: d + O(1) code cycles per gadget, not 2d/3. [Corrected in verification: the d cycles are the ancilla
  preparation, counted once.]
- Size: O(k) with unstated constants, for grid patterns on HGP codes. HGP codes at the paper's rates of 20-30 %
  and d = 20 are not shown.
- Pattern: arbitrary disjoint pairs are not grid patterns. XF's own bound for a layer of Theta(k) Clifford gates is
  O(k^{3/4}) logical cycles (XF:1243), and its adder takes c_1 sqrt(k) log k + c_2 k logical cycles (XF:1376).
- CX cites it as an "alternative approach" (CX:755), not as the basis of the estimate.

### 2.4 Xu et al., arXiv 2308.08648 (`xu2024constant`)

**Set measured at once.** One logical operator per ancilla patch. The parallel version uses "a separate ancilla
patch for each logical qubit" and works for "any set of m <= k_0 logical qubits with distinct column coordinates",
k_0 = sqrt(k), on an HGP code (XC SI:489, :498). The operator must be of minimum weight so that it "contains no
sublogicals" (XC Main2:1657).

**Ancilla size.** A patch with parameters [[O(d_comp d_mem), 1, min(d_comp, d_mem)]] per operator
(XC Main2:203). Total O(m sqrt(k) d_comp), kept at O(k) by taking m = O(sqrt(k) / polylog) (XC SI:499). The space
overhead is sub-leading only "as long as the number of such patches used is o(sqrt(k))" (XC Main2:386).

**Rounds.** "we perform d rounds of QEC after each of the merge and split steps" (XC Main2:1671).

**Distance and fault tolerance.** Dressed distance of the merged subsystem code at least min(d_A, d_B)
(XC SI theorem `prop:subsystem-distance`). "Note that we do not analyze the case of measurement errors"
(XC SI:484). Circuit-level simulation of one teleportation between an HGP code and surface codes of distance 3, 5
and 7 (XC Main2:410, :416).

**LP codes.** LP codes are simulated as memories only (XC Main2:184, :373). The teleportation is built and
simulated for HGP codes (XC Main2:390-407).

**Does it support CX:766 and CX:778?** No. It states the opposite as a limitation: "fault tolerance during gate
operation requires Theta(d) QEC cycles, and the low encoding rate of the ancilla and computational code patches
limit the logical parallelism when maintaining low space overhead" (XC Main2:429).

### 2.5 Cohen-Kim-Bartlett-Brown, arXiv 2110.10794 (`cohen2022low`)

**Set measured at once.** Several operators, one ancilla system each. Disjoint supports: independent. Same type
with intersecting supports: "we can still independently measure each logical operator" (CO:257), which raises the
qubit degree; ZL names this as the problem it solves (ZL:122). Different types with intersecting supports: a
pairing rule that merges generators (CO:257). Products X1 X2, X1 Z2 and Y are built by joining single-operator
systems (CO:212, :224, :239).

**Ancilla size.** n_a = (1 + q/2) w_L r (CO:333-334), with "r = d, as in Theorem 1" (CO:336). [Corrected in
verification: the line for r = d is CO:336. The theorem as printed at CO:307 asks for "at least 2d - 1 layers";
the source is inconsistent on this point. With r = 2d - 1 the LP24 figures below become 42,112 to 84,224
qubits (8.0 n to 16.0 n), MODEL, hand arithmetic (1 + q/2) x 224 x 47.]
- "if we want to make a parity measurement of all X logical operators in the code we would require Omega(nd)
  ancilla qubits ... the number of logical qubits measured in a single parity measurement should be kept at a
  constant" (CO:344).
- QUOTED table (CO:86-94), with ratios by `REF_model_numbers.py`: [[1922,50,16]] at parallelism 20: 5,000 ancilla
  = 2.6 n. [[7938,578,16]] at parallelism 68: 15,000 = 1.9 n; at parallelism 578: 120,000 = 15.1 n.
- HGP row trick: one system per row or column measures up to 17 operators with about 3,528 qubits on
  [[7938,578,16]] (CO:348). The formula reproduces 3,528 (MODEL).
- MODEL on LP24, one operator of weight 224 with r = d = 24: 21,504 to 43,008 qubits (4.1 n to 8.1 n).

**Rounds.** "we can repeat this step d times" (CO:206).

**Distance and fault tolerance.** The merged subsystem code has distance at least d "as long as the ancilla
system has at least 2d - 1 layers" (CO:307). Check weight and qubit degree at most max(w + 3, q + 3) (CO:264). No
fault-distance theorem and no simulation were found in the parts read.

**LP codes, mixed products.** Any CSS LDPC code. The examples are hyperbicycle and hypergraph-product codes
(CO:80-99). Mixed products one at a time, as above.

**Does it support CX:766 and CX:778?** No. It is the low-rate baseline: Omega(n d) ancilla for a full layer, d
rounds.

### 2.6 Gu et al., arXiv 2603.05398 (`gu2026qgpuparallellogicquantum`)

**Set measured at once.** "parallel product surgery": the auxiliary patch is a second copy of the data patch,
joined by a "product connection code" (QG:229, :856-866).
- Each non-zero row of the connection Z-check matrix H'_Z merges some Z-type logicals; the number of measured
  products is M = rank H'_Z (QG:1047-1052, :1086-1090).
- At most k/2 same-type merges in one round (QG:1177-1183).
- Pattern limits: two same-type operators can be merged "only if they are supported in different sectors, or if
  they are aligned along the same row or column within a sector" (QG:237, :1250-1262). Other patterns fall back
  to gauging-based measurement (QG:237).
- One Pauli type per round. A CNOT uses "both X- and Z-basis logical PPMs" (QG:192). A round that mixes X and Z
  products was not found.

**Ancilla size.** One copy of the data patch: "Space 2N", counting auxiliary data and check qubits (QG:1199-1208);
[[136,8,14]]: 272 = 136 + 136 (QG:1234). In the paper's unit (data qubits plus one basis of checks) that is
gamma = 1 against one block.

**Rounds.** "Measure the stabilisers of the merged code for d rounds" (QG:1001); "each surgery round requires d
rounds of stabiliser measurements to ensure fault tolerance" (QG:1482).

**Distance and fault tolerance, with hypotheses.**
- Criterion: LDPC maps and "phenomenological distance at Omega(d)" (QG:1322-1326).
- Proved: distance preservation for hypergraph-product codes with an LDPC hypergraph-product connection code
  (QG:1334, :1464, appendix at :1782).
- Clustered-cyclic (CC) codes, the LP subfamily: numerical only. For the k = 8 codes all 256 merged codes were
  estimated with QDistRnd (QG:1368-1370). Distance preservation for CC codes in general is stated as a
  conjecture: "it is natural to conjecture" (QG:1478).
- No simulation of a surgery round was found; the simulations are memory experiments (QG:217-218, :2073).

**LP codes.** Yes, but a narrow subfamily. A CC code is an LP code with square seed matrices over
F_2[x]/(x^p + 1), prime p, binomial or zero entries, full rank (QG:528). Parameters [[N = 2 p n_a n_b,
k = 2 n_a n_b, d <= p]] (QG:210).
- MODEL (`REF_model_numbers.py`, section 4): the rate is k/N = 1/p <= 1/d. Listed codes: [[136,8,14]] at 5.9 %,
  [[198,18,10]] at 9.1 % (QG:592). At d = 20 the rate is at most 1/23 = 4.3 %; at d = 24 at most 1/29 = 3.4 %.
- [Added in verification: the bound rate <= 1/d holds for CC codes only. The distance proof is for
  hypergraph-product codes, which have no bound of that form; no hypergraph-product code at rate 20-30 % and
  d = 20 appears in the six references (not established either way).]
- LP24 has a 3 x 7 monomial seed and lift 91 = 7 x 13 (CX:357-363). It is not a CC code. The product-surgery
  lemma itself is stated for any LP code and connection code (QG:856-858), but which logicals it measures and
  whether distance is kept are established only for HGP and CC codes.

**Does it support CX:766 and CX:778?**
- gamma: supported at gamma = 1 for same-type layers of the restricted pattern, on a code family whose rate at
  d = 20 is at most 4.3 %. The paper's formula divides by r = 20 % or 30 % (CX:774). At rate 1/23 the processor
  term 6P/r is 4.6 to 6.9 times larger than the paper assumes (MODEL: 0.20 x 23 and 0.30 x 23).
- 2d/3 rounds: not supported; QG states d.
- ZX layers: not supported.
- CX:439 describes it correctly as "certain restricted patterns".

## 3. Summary table

| | ZL | XB | XF | XC | CO | QG |
|---|---|---|---|---|---|---|
| Parallel set on one block | any same-type set; any commuting set in 2-4 rounds with ancilla logical qubits | none; same surgery on many blocks | one-type grid patterns | one operator per patch; distinct columns | one system per operator | same-type merges, sector or row/column pattern, up to k/2 |
| Ancilla | O(n_N d q), O(n_N d t); 4.3-4.9 n plotted at q = 30-50 | 2(n_C - k_C) blocks per k_C blocks | O(k), constants not given | O(d_comp d_mem) per operator | (1 + q/2) w_L d per operator; Omega(n d) for a full layer | one copy of the block |
| Rounds | Theta(d) | 1 | d + O(1); the d is the ancilla preparation (corrected) | d + d | d | d |
| Distance statement | code distance >= min(d, d_R), theorem | theorem, phenomenological, expander code, minimum-weight decoder | argument, no theorem for the gadget | dressed distance theorem, no measurement errors | subsystem distance theorem, 2d - 1 layers | theorem for HGP; QDistRnd at k = 8 for CC; conjecture beyond |
| Surgery simulated | no | no (state preparation, d = 3, 5) | no | one teleportation, HGP | no | no |
| LP codes | any qLDPC; examples HGP | any CSS; none shown | HGP; LP "potentially" | LP as memory only | any CSS; none shown | CC subfamily, rate <= 1/d |
| Mixed X/Z in one step | no | no | no ("possible", not built) | no | pairwise rule, one system each | no |
| Supports gamma = 1-3 (CX:778) | no | no | not established | no | no | gamma = 1, restricted patterns, rate <= 1/d |
| Supports 2d/3 rounds (CX:766) | no | no (different setting) | no | no | no | no |

## 4. The two assumptions, reference by reference

**CX:766, one layer of parallel two-body PPMs in tau_s = 2d/3 rounds, d = 20, three layers in 2d = 40 rounds.**

| Part of the assumption | Supporting reference | Under which unverified hypothesis |
|---|---|---|
| a layer of same-type two-body products runs as one step | ZL (any same-type set), QG (pattern-restricted), XF (grid patterns), H and L (from R2) | ZL: only a code-distance theorem, no fault-distance result. QG: distance on LP-type codes is conjectured. XF: HGP codes only. |
| a layer with ZX products runs as one step | none of the six | ZL needs two to four same-type rounds and ancilla logical qubits, some in |y+>. P (from R2) is the only one-step proof, with ancilla O~(k omega). |
| the step takes 2d/3 rounds | none of the six | All state d or Theta(d); in XF the d cycles are spent on the ancilla code (corrected). The paper's own justification is one single-operator gadget on bb18 (CX:452, :489). |
| the step could take about one round | XB | Only for a batch of identical merged codes on k_C blocks, with an expander classical code of distance at least d, phenomenological noise, minimum-weight decoding. The paper lists this as future work (CX:238). |

MODEL (`REF_model_numbers.py`, section 6): at d = 20 the paper uses 13.3 rounds per layer; the references give 20
(CO, QG; XF 20 + O(1) including its ancilla preparation, corrected), 40 (XC), Theta(d) (ZL) or 1 under XB's
hypotheses.

**CX:778, ancilla gamma x (6P/r), gamma = 1-2 at d ~ 10 for X- or Z-type, extended to gamma = 1-3.**

| Part of the assumption | Supporting reference | Under which unverified hypothesis |
|---|---|---|
| gamma ~ 1-2 at d ~ 10, same type | H only (H:743-747); CX:778 cites H for it | sampled distances; no certificate (R2 section 3.3). ZL does not contain the figure that CX:753 attributes to it. |
| gamma <= 3 at d = 20, same type | QG at gamma = 1 | restricted patterns; CC codes of rate at most 1/23 where the paper assumes 20-30 %; distance conjectured. XF: O(k) for grid patterns on HGP, constants not given. |
| gamma <= 3 for "more complex PPMs" (ZX) | none | not established anywhere in the cited literature that was read |
| gamma <= 3 by the general proved schemes | none | ZL: at least (d - 1) n_N, so 19 n at d = 20 for full support; plotted 4.3-4.9 n at q = 30-50. CO: Omega(n d). |

## 5. Updated gap statement

Replacement for the last sentence of the template in section 6 of the design ("All statements about the paper's
ancilla size are subject to the unread references ..."):

> All six references that were unread on 2026-10-06 have been read (`phase0/REF.md`). None changes items (1) to
> (7). In detail:
> (i) The figure "hundreds of logical operators on distance-~10 codes with ancilla overhead on the order of
> 1-2x the code size" is attributed to `zhang2025time` at CX:753. It is not in that paper. Its plotted costs are
> 4.3 n to 4.9 n for 30 to 50 same-type operators on codes of distance 16 and 5, and its stated scaling for a
> layer of Theta(k) measurements is O(n d). The figure matches `zheng2025high` (H:743-747), a sampled-distance
> result for one Pauli type.
> (ii) `gu2026qgpuparallellogicquantum` gives gamma = 1 for same-type merges of a restricted pattern, on
> clustered-cyclic codes whose rate is at most 1/d (4.3 % at d = 20), with a distance proof for hypergraph-product
> codes and a numerical search at k = 8 for its own family. LP24 is not in that family.
> (iii) No cited reference that was read gives 2d/3 rounds for a parallel layer. Five state d or Theta(d); in
> `xu2024fast` these d cycles prepare the ancilla code and the data block is touched for a constant depth.
> `xu2025batched` gives
> one round for a batch of identical surgeries under hypotheses that the paper's layers do not meet, and the
> paper cites it as future work only (CX:238).
> (iv) No cited reference gives a one-step construction for a layer with ZX products at ancilla O(n). Zhang-Li
> measures such a layer in two to four same-type rounds with ancilla logical qubits.

Changes to other statements of the design.

| Design text | Change |
|---|---|
| Summary for the owner, "Two references that carry the size claims are not in `Library/` and are unread" | Both are read. `zhang2025time` does not carry the claim; `gu2026` carries a narrower one. |
| Section 1.2 table, rows `zhang2025time` and `gu2026...` | "no; unread" becomes "yes; read in phase 0". Role of `zhang2025time`: general same-type scheme at O(n_N d q); the "1-2x" figure is not in it. |
| Section 1.3 item 2 and gap item (c)(2), ZX layers | Stands. Add: Zhang-Li's route costs two to four rounds per ZX layer, which is the same order as our letter-consistent windows. |
| Section 1.3 item 5 and gap item (c)(3), rounds | Stands: no reference read states a gadget time below d code cycles outside the batched setting. [Corrected: "stronger" removed. XF's d cycles are ancilla preparation, and the four single-shot surgery papers of CX:238 are unread.] |
| R2 section 2, "What I know about the absent Zhang-Li paper comes only from P's description" | P's description (P:286-289) is confirmed, with one correction: the space bound for devised sticking is O(n_N d q), where n_N is the union of supports. |

## 6. Not established

- The source of the "1-2x" figure at CX:753. The match with H:743-747 is our inference from the numbers.
- Whether ZL's "qubit cost" includes check qubits.
- Any finite-size ancilla for XF's grid gadget, and any HGP code at rate 20-30 % and d = 20.
- Whether parallel product surgery (QG) measures a useful set of logicals on LP24, and its merged distance there.
  QG proves neither outside HGP and CC codes. This would need an experiment of the X2 or X5 kind.
- A classical expander code with distance at least 20 and the expansion constants XB's theorem needs.
- Circuit-level fault distance of any parallel gadget in the six references: none states one.
- Four cited papers are still not in `Library/`: `cowtan2025fast` (2510.14895), `chang2026constant` (2603.02157),
  `baspin2025fast` (2510.04521), `zhang2025constant` (2505.06981). CX:439 and CX:755 name the first two among the
  bases of "more advanced schemes"; QG:1483 says of the second that it reaches constant time for HGP codes. They
  concern single-shot surgery (CX:238) and were not read.
- The proofs listed under "Depth of reading" were not checked.

## 7. Contribution to the phase 0 gate

The gate of section 7.2 has five criteria. REF decides none of them directly; it closes Q8 and D14 and bears on
three design choices.

| Gate criterion | Contribution of REF |
|---|---|
| bridge degree and new-check weight at t = 64 | none |
| text size of parts and helpers | none |
| A-S4 within 1 GB | none |
| V0 answered, D4 decided | none |
| frame rule passes T2 and T3 | none |

| Design choice | What REF adds |
|---|---|
| D8, r = d in the main artifact and 2d/3 as a sensitivity folder | Confirmed for surgery. Every surgery construction read states d rounds or more for one block (XF is a Steane-type gadget, not surgery; its d cycles are on the ancilla). 2d/3 stays a paper assumption. |
| D7, distance field `unclaimed` in the main artifact | Confirmed. No reference adds a distance rule with checkable premises for LP24. ZL's rule min(d/|S|, d_R) is a code-distance rule for a sticker of d layers; it is the same cost class as L's rule (i), m >= d. |
| D9, mixed layers by partition into letter-consistent windows | Confirmed as the state of the art: ZL also splits a general set into two regular same-type sets, at two to four rounds. |
| choice of the support hypergraph of H as the construction (section 2.1) | Unchanged. The alternatives found are a d-layer sticker (ZL, at least (d - 1) n_N qubits) and a whole-block copy (QG, pattern-restricted and unproved on LP24). A QG-style copy could be written in the same `part` / `system` syntax; that is a possible later experiment, not a phase 0 item. |

No finding of REF argues for stopping the plan. One finding raises the stated paper gap: the size claim at CX:753
has no support in the paper it cites.

Process note. `docs/codemap/owners.json` was not edited, because this item may write only under `phase0/`.

## Verification

Adversarial check on 2026-10-06 by a second agent. Corrections in the text above are marked "[Corrected in
verification ...]" or "[Added in verification ...]".

**Re-checked.**
- Both scripts were re-run. Their output agrees with every number of sections 2 to 4.
- Figure extraction, checked independently of the script (inline PyMuPDF read, not kept as a file): the y axis has
  two labelled decades in each figure, 129.1 px (cost.pdf) and 117.3 px (costII.pdf), equal to the script's
  minor-tick calibration within 0.2 %; the legend colours map to the series as the script assigns them; all 40
  plotted points and the table of section 2.1 agree. The marker centres are exact vector coordinates, so the
  "about 3 %" reading error stated in the script is an allowance, not a measured error.
- QUOTED lines opened and compared with the claim: CX:228, :236, :238, :357-370, :409, :414, :439, :450-452,
  :489, :753-755, :763-766, :774, :778-780; ZL:106, :122, :124, :138, :149, :151, :170-171, :181, :185-190, :196,
  :205, :207, :218, :227, :453-457, :805, :845-853, :1123, :1147, :1150, :1258, :1315, :1337, :1342-1344, :1350,
  :1355, :1361; XB:133, :135, :155, :192, :221, :226, :234-236, :817-821, :1405, :1446-1452, :1981, :1984,
  :1988, :2008; XF:178, :249, :271, :461, :820, :1046, :1146-1160, :1166-1189, :1191, :1207, :1243, :1376,
  :1453, :1876-1877; XC Main2:184, :203, :373, :386, :410, :416, :429, :1657, :1671; XC SI:484, :489, :498,
  :499; CO:80-99, :206, :212, :224, :239, :257, :264, :307, :333-336, :344, :348; QG:192, :203, :209-210,
  :217-218, :229, :237, :528, :592, :856-866, :1001, :1047-1052, :1086-1090, :1177-1183, :1199-1208, :1234,
  :1250-1262, :1322-1326, :1334, :1368-1370, :1464, :1478, :1482-1483; H:137, :717, :743-747; bbl keys at
  `main.bbl` 230, 250, 265, 462, 615, 687, 732. All support the claim made, except the items corrected below.
- A search of ZL for other codes, for "hundred", and for simulation or threshold text found only the two codes
  [[1922,50,16]] and [[578,162,5]] and no error-rate numerics. The arXiv listing shows three versions, the last
  of 12 March 2025; the files in `Library/` are dated 2025-03-11, so the source read is v3.
- MODEL numbers are labelled MODEL where they appear. No MODEL number is presented as computed.

**Corrected.**
1. `xu2024fast` rounds. The text said "d + O(1), plus a d-cycle ancilla preparation". The d cycles are the
   ancilla preparation (step 3 of the algorithm, XF:1166-1189); the total is d + O(1). Section 2.3, the summary
   table, section 4, section 5 and the D8 row were changed, and the label of that row in
   `REF_model_numbers.py` section 6. Consequence: the sentence "no reference gives fewer than d rounds on one
   block outside the batched setting" is weakened to "no reference read states a gadget time below d code
   cycles"; in XF the data block itself is touched for a constant depth.
2. Cohen et al. layers. r = d is at CO:336, not CO:333-334, and the printed theorem (CO:307) asks for 2d - 1
   layers. Both are now stated, with the LP24 figure for each.
3. Units. The ratios "x n" for Zhang-Li and Cohen et al. are per data qubit of the memory, not gamma in the
   paper's unit. This is now stated in section 2.1.

**Added.** H:137 and H:717 give the code of the "twice the memory overhead" sentence as [[1125, 245, <= 10]],
which strengthens the inference that CX:753 means `zheng2025high`. CX:778 cites `zheng2025high` for the same
figure. The QGPU rate bound 1/d is for clustered-cyclic codes only.

**Remains doubtful.**
- That the citation at CX:753 is misplaced is still an inference. The journal version of Zhang-Li
  (PRL 134, 070602) was not compared with arXiv v3.
- The lower bound (d - 1) n_N for a Zhang-Li sticker rests on n_G >= n_N for the finely devised glue code, read
  from the construction, not from a proved statement. "Whole block as support" on LP24 is an assumption of the
  model, not a property of the paper's layers; the union support of a real layer was not computed here.
- Whether XF-type ancilla codes can be prepared in advance, which would put a layer below d cycles on the data
  block at a larger ancilla, is not established. XF covers hypergraph-product codes and grid patterns only.
- The claim on rounds covers the six references read. `cowtan2025fast`, `chang2026constant`, `baspin2025fast`
  and `zhang2025constant` are unread; QG:1483 says constant-time surgery exists for hypergraph-product codes.
  The paper cites these as future improvement (CX:238), not as the basis of 2d/3.
- "Not found" statements (no fault-distance theorem, no surgery simulation) rest on keyword search plus the
  parts read. Lines not re-opened in this check: XC Main2:390-407, the XC SI theorem text, XB:1981-2053 beyond
  the lines listed, QG:1782 onward, QG:2073 onward, P:286-289.
- H:743 speaks of space-time cost relative to memory overhead; whether "twice" at H:747 is a qubit ratio was
  not checked.
