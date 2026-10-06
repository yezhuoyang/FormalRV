# R1. What Cain-Xu 2026 claims about surgery and parallel PPMs

Source: `Library/2603.28627/source/main.tex` (791 lines) and `main.bbl` (812 lines). Every quote below is
verbatim with its `main.tex` line. "Not found" means the text was searched and the item is absent.
Read-only task; nothing was compiled or run.

## 0. Headline finding

The 97-day / 102,000-qubit RSA-2048 figure belongs to the **time-efficient architecture** only
(`main.tex:81`, `:164`, `:228`, `:230`, `:236`). That architecture is not built on the LP24 memory
code `[[5278,1480,24]]`, the `lp^{3,5}_{20}` processor or the `bb_18` factory. It uses unnamed codes from
an "in preparation" reference at `d = 20` and rate 20-30 %, with no block size given. Its parallel PPM
layers are an explicit assumption with no construction, and the paper says so itself.

The paper's *constructed and benchmarked* surgery (Extended Data Table "Surgery systems") is
**low-rate, one logical operator per gadget, strictly sequential**. It gives 4e4 days (space-efficient)
and 1e4 days (balanced) for RSA-2048 (`main.tex:79-80`).

## (a) Assumptions, verbatim

### A. Sequential architectures (space-efficient, balanced): no parallelism

| # | Line | Text |
|---|---|---|
| S1 | 194 | "In this scheme, each PPM is sequentially implemented via a surgery gadget, such that the total runtime is proportional to the Toffoli count of the algorithm." |
| S2 | 211 | "Each PPM is implemented in a single \emph{surgery cycle} consisting of $2d/3$ stabilizer measurement cycles, chosen to minimize the total logical error rate (see Ref. [cross2024improved] and Appendix [surgery] for justification), where $d$ is the processor code distance." |
| S3 | 446 | "These PPMs are implemented using \emph{low-rate surgery} techniques (see the previous section) such that one logical operator of the above form is measured at a time using a single surgery gadget." |
| S4 | 226 | "The runtimes for both the space-efficient and balanced architectures are limited by the fact that Toffoli gates and PPMs are executed sequentially." |
| S5 | 209 | "All PPMs in our scheme are of the form $\bar{Z}_i\bar{P}$ or $\bar{X}_j$, where $\bar{Z}_i$ (resp. $\bar{X}_j$) is a single-qubit logical ... operator on the memory or factory code, and $\bar{P}$ is an arbitrary logical operator on the processor code" |
| S6 | 448 | "it suffices to reserve an operation zone with enough qubits to accommodate the largest ancilla configuration, namely $\max_{A_m,A_p,A_f}(|A_m| + |A_p| + |A_f|)$ (note that here we do not include ancilla qubits for the bridge systems, which are subleading in size)." |
| S7 | 448 | "this space saving comes at the cost of increased overhead in classical processing and control, as one must construct the distinct surgery gadgets in real-time and adaptively program the corresponding ancilla configurations." |
| S8 | 489 | "We assume that each surgery gadget is implemented in $\tau_s \approx 2d/3$ code cycles, where $d$ denotes the distance of the processor code." |
| S9 | 452 | "With $\tau_s = 15 \approx 2d/3$, the surgery error rates are within an order of magnitude of the bb_18 block failure rate at idling ... We expect similar behavior for the larger gadgets in Extended Data Table [surgery], and leave detailed simulations to future work." |
| S10 | 209 | "Therefore, we take the memory zone error rate as an approximation for the total architecture error rate." |

### B. General definition of high-rate (parallel) surgery

| # | Line | Text |
|---|---|---|
| H1 | 439 | "\emph{High-rate surgery}: $\dim \ker H_X^{\prime T} = t > 1$. This gadget measures up to $t$ logical operators in parallel. Note that this entails that the ancilla system $\mathcal{A}$ is either a graph with multiple connected components (i.e. a union of disjoint, graph-based ancilla systems) or a hypergraph." |
| H2 | 439 | "Ref. [cowtan2025parallel], improving upon Ref. [zhang2025time], introduces a general scheme that can measure an arbitrary set of logical operators (including $\overline{Y}$-operators and a mixture of $\bar{X}$-type and $\bar{Z}$-type operators) of an $[[n,k,d]]$ qLDPC code with logically disjoint support with a provable bound on the ancilla size $\tilde{O}(k\omega)$, where $\omega$ is the maximum physical weight of any logical Pauli being measured" |
| H3 | 439 | "Refs. [zheng2025high, cowtan2025fast, chang2026constant, gu2026qgpu...] present techniques for measuring certain restricted patterns of $\bar{Z}$-type and $\bar{X}$-type logicals with an ancilla size $O(n)$, i.e. bounded by the code block size, for $t = O(k)$." |
| H4 | 439 | "Ref. [zheng2025high] also presents a randomized algorithm that can measure a more flexible set of $\bar{Z}$-type or $\bar{X}$-type logicals with low overhead and numerically observes that it can measure up to $t \sim k$ logicals for a variety of codes with an ancilla size comparable to the original code size." |
| H5 | 439 | "Here, with a slight abuse of definitions, we refer to any scheme that can measure multiple logicals in parallel using an ancilla whose size is bounded by that of the data code, i.e. $|\mathcal{A}| = \tilde{O}(n)$, as a \emph{high-rate surgery} gadget." |
| H6 | 439 | "Note that, although we do not know such a construction yet that can measure an arbitrary set of logically non-overlapping logicals (including $Y$- and $XZ$-type) for any code with a guaranteed low overhead, we expect that more advanced schemes based on Refs. [zheng2025high, gu2026qgpu..., chang2026constant, zheng2026high] can approach this goal, at least for certain structured codes." |
| H7 | 435 | Fault-tolerance conditions: "(i) the merged code $\tilde{Q}$ has distance $\tilde d = \Theta(d)$, (ii) the merged code remains qLDPC, and (iii) $\tau_s = \Theta(d)$." Also the structural restriction: "We focus on protocols in which $f_X^{\prime T}$ has the structure that a subset of qubits in $Q$ is connected one-to-one with a subset of $X$-checks in $S_X'$." |
| H8 | 441 | Multi-block PPMs: "one can construct two independent ancilla systems $\mathcal{A}$ and $\mathcal{A}'$ ... and then connect them through a bridge system $\mathcal{B}$ [cross2024improved, swaroop2024universal] ... the bridge system requires as few as $d$ qubits and $d-1$ checks" |

### C. Time-efficient architecture (the 97-day claim)

| # | Line | Text |
|---|---|---|
| T1 | 218 (Fig. 3 caption) | "We emphasize that the time-efficient runtimes are based on the assumption that up to $P$ Toffoli gates are executed in parallel using high-rate surgery, as motivated by Ref. [zheng2025high]." |
| T2 | 228 | "in the time-efficient architecture, we consider parallelizing the Toffoli gates in core algorithmic subroutines assuming the use of parallel surgery operations [zhang2025time, cowtan2025parallel, zheng2025high]. Such surgery operations have previously been constructed for hundreds of parallel PPMs on related code families, and have demonstrated comparable performance to an idling code block in numerical benchmarks on $\approx$ 10 PPMs [zheng2025high]." |
| T3 | 228 | "we generate and consume CCZ states in parallel batches of size $P$, where the gate teleportation and $\overline{CZ}$ feedback are directly implemented in three parallel surgery cycles [horsman2012surface, zheng2025high]. The estimated speedup increases with $P$, with projected runtimes of 10 days for ECC-256 ($P=130$) and 97 days for RSA-2048 ($P=1{,}160$)." |
| T4 | 230 | "By assuming that the surgery system scales with the size of codes undergoing parallel operation, in line with prior work [zheng2025high], we estimate that approximately 26,000 qubits are required for ECC-256 ($P=130$) and 102,000 qubits are required for RSA-2048 ($P=1{,}160$) ... We emphasize that these estimates are preliminary" |
| T5 | 753 | "we assume logical gadgets capable of measuring many logically disjoint PPMs on high-rate codes in parallel. Such capabilities have been demonstrated using, e.g. high-rate surgery techniques [zhang2025time, cowtan2025parallel, zheng2025high] ..., achieving parallel measurements of up to hundreds of logical operators on distance-$\sim$10 codes with ancilla overhead on the order of 1-2x the code size [zhang2025time]. Ongoing work further develops these constructions for LP codes [zheng2026high]. We characterize variants of the time-efficient architecture by the \textit{parallelism} $P$, defined as the number of CCZ states distilled and consumed simultaneously." |
| T6 | 755 | "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate resource estimate for architectures supporting highly parallel Toffoli gates. The schemes outlined below rely on continued improvements in such parallel logical gadgets, which we expect to arise from further optimized high-rate surgery techniques [zheng2025high, cowtan2025fast, chang2026constant, zheng2026high] or alternative approaches such as homomorphic measurements [huang2022homomorphic, xu2025fast]." |
| T7 | 758 | "In our time-efficient architecture, we perform logical operations directly on code blocks used for processing, thereby avoiding costly communication overhead with the memory blocks. Upcoming work finds codes at sufficiently high distance hosting $\gtrsim 100$ logical qubits with 20% encoding rates, and $\gtrsim 600$ logical qubits with 30% encoding rates [caltech2026codeatlas], which we leverage for processing and as factory code blocks." |
| T8 | 763 | "The resulting magic states are teleported into the computation using a single layer of parallel $\overline{ZZ}$ PPMs between the factory codes and the processor codes." |
| T9 | 764 | "Subsequent $\overline{CZ}$ fix-ups on the processor codes are performed using two layers of parallel $\overline{ZZ}$ or $\overline{ZX}$ measurements with the assistance of up to $3P$ ancilla logical qubits [horsman2012surface], which could come from e.g. the factory codes that are freed after the CCZ teleportation." |
| T10 | 766 | "Assuming each layer of parallel two-body PPMs can be implemented in parallel using, e.g. high-rate surgery, the total time cost of gate teleportation and fixups is therefore $3\tau_s = 2d$, where $d$ is taken to be 20 and $\tau_s$ denotes the surgery cycle time." |
| T11 | 768 | "for layers involving fewer than five Toffoli gates, we delay the fixups until the next layer involving more than five Toffoli gates, at which point they are performed at negligible increase to the surgery system size." |
| T12 | 770 | "At each step, the maximum possible number of Toffolis are implemented, corresponding to either $P$ (consuming a full factory) or the number of remaining Toffoli gates in the current Toffoli layer, whichever quantity is smaller. As soon as the produced CCZ states are fully consumed, another batch is produced and the computation proceeds." |
| T13 | 763 | "we allow the surface codes to be injected into the $\overline{T}$ block in a variable number of batches $n_\text{batch}$, resulting in a time cost per distillation of $8\times15n_\text{batch}$" |
| T14 | 776 | "we estimate the operation zone size by noting that at most $6P$ logical qubits are operated on in parallel at once (corresponding to three blocks for the CCZ states, and 3$P$ processor logical qubits)." |
| T15 | 778 | "We estimate the required ancilla size as $\gamma (6P/r)$, where $\gamma$ is the ratio between the ancilla size for measuring a layer of parallel PPMs and the size of the corresponding codes. For reference, $\gamma \approx 1$-$2$ for $d\sim 10$ codes with $X$- or $Z$-type measurements using high-rate surgery [zheng2025high]. To account for larger codes and more complex PPMs, we consider $\gamma = 1$-$3$ and plot results with $\gamma = 2$ in Fig. [resources]." |
| T16 | 778 | "We further assume that the ancilla cost for injecting T states during distillation does not exceed this bound. Because some physical qubits are freed up after the distillation factory terminates (including all of the surface code qubits and two factory blocks), these extra qubits are re-purposed for the operation zone for teleportations and fixups, further reducing its total size. We re-emphasize that the operation zone size is an estimate, and future work can benchmark and optimize logical gadgets for measuring parallel PPMs." |
| T17 | 774 | "For $P<600$ ($P\geq600$), we assume processor encoding rates of $r=20\%$ ($r=30$%) based on upcoming work [caltech2026codeatlas]. Note that because we do not specify the concrete block size, these numbers are correct up to rounding errors of one block" |
| T18 | 776 | "we require five factory blocks each encoding $P$ logical qubits which can be transversally coupled (note that each factory block can be assembled from smaller, independent code blocks). We assume these codes have the same rate as the processor ... We also require $P/n_\text{batch}$ surface codes for T cultivation." |
| T19 | 780 | "For RSA-2048 we consider $P=100$ and $P=1{,}160$ for which we choose $n_\text{batch}=2$ ... In the main text, we assume $\gamma=2$ ... $67{,}000^{+4{,}000}_{-3{,}000}$ qubits ($P=100$) and $102{,}000^{+28{,}000}_{-4{,}000}$ qubits ($P=1{,}160$) for RSA-2048" |
| T20 | 780 | "We compute the factor speedup compared to the balanced architecture by comparing to the time cost of the ripple-carry adder, given by $\frac{2d}{3}\cdot25n$ and $\frac{2d}{3}\cdot2\cdot 15n$ for non-controlled and controlled addition, respectively. We take the ratio of these time estimates with the depth of the carry-lookahead adder, and take the average of the speedups for both controlled and non-controlled adders." |
| T21 | 751 | "As a proxy for the time reduction relative to these serial architectures, we consider replacing linear-depth ripple-carry addition ... with logarithmic-depth quantum carry-lookahead addition [draper2004logarithmic]. Similar linear-to-logarithmic-depth reductions are also possible in lookup tables [zhu2024unified] ... As a result, we expect that the speedup between the ripple-carry and carry-lookahead adder is a reasonable proxy for the speedup of the full circuit." |
| T22 | 760 | "the circuits are comprised of $\approx 4\log(n)$ parallel layers of Toffoli gates, each acting on a potentially different subset of logical qubits ... The Clifford cost for the carry-lookahead adder is minimal---at most six layers of CNOTs in the entire adder---and therefore we neglect it in our estimates." |
| T23 | 218 | "the time-efficient architecture uses the circuit in Ref. [gidney2019how]" (the sequential architectures use [gidney2025how]). |

### D. Parallel surgery inside the magic factory (used by all three architectures)

| # | Line | Text |
|---|---|---|
| M1 | 509 | "the transversal faulty $\overline{T}$ measurements on the $\overline{T}$ block are implemented by parallel teleportation of $k_f$ cultivated T states, each hosted in a small ... surface-code patch. For the parallel teleportation we use parallel code surgeries [zhang2025constant] (Appendix [surgery]), followed by local $\overline{S}$ corrections via teleportation of Y states." |
| M2 | 511 | "the protocol in Ref. [zhang2025constant] requires a surgery ancilla system with size $\tilde{O}(k_f d_f)$ and $O(d_f)$ code cycles ... However, because we are performing transversal distillation across different high-rate blocks rather than within a high-rate code block, we can allow for correlated errors within the $\overline{T}$ block." |
| M3 | 513 | "it is sufficient to use surgery ancillas of size $\tilde{O}(k_f d_s)$ and $\tau_s^{cult.} = O(d_s)$ code cycles ... We assume that each layer of surgery takes $\tau_s^{cult.} = 2 d_s/3$ code cycles" |
| M4 | 515 | "The total time cost is approximately $8\times (\tau_T + 2\tau_s^{cult.})$ ... As for space cost, the surgery ancilla is typically much smaller than the ancilla required for performing fully fault-tolerant logic for other modules of our architecture ... so we neglect it here and do not include it into the space cost of the operation zone. This can also be justified if we can pipeline the surgery operations across the full architecture" |
| M5 | 520 | "our factory produces $k_f = 10$ CCZ states ... using 2,565 total qubits in $8\times(5+2\cdot 5)\approx 120 = 6 d_p$ cycles ... in our space-efficient or balanced architecture, where we consume these CCZ states sequentially, we will neglect the time cost for producing each CCZ state." |

## (b) Which reference is cited as the construction

Bib keys resolved from `main.bbl`; "Library" says whether the paper is held under `Library/`.

| Assumption | Bib key | Title / id (`main.bbl` line) | Library |
|---|---|---|---|
| S2, S3, S8 low-rate graph gadgets, 2d/3 rounds | `cross2024improved` | Cross, He, Rall, Yoder, "Improved QLDPC Surgery: Logical Measurements and Bridging Codes", arXiv:2407.18393 (bbl:255) | yes `2407.18393` |
| S3, S5 | `williamson2024low` | Williamson, Yoder, "Low-overhead fault-tolerant quantum computation by gauging logical operators", arXiv:2410.02213 (bbl:441) | yes `2410.02213` |
| H8, S5 bridges | `swaroop2024universal` | Swaroop, Jochym-O'Connor, Yoder, "Universal adapters between quantum LDPC codes", arXiv:2410.03628 (bbl:571) | yes `2410.03628` |
| Review of surgery; Y-type coupling (l.411, 454) | `he2025extractors` | He, Cowtan, Williamson, Yoder, "Extractors: QLDPC architectures for efficient Pauli-based computation", arXiv:2503.10390 (bbl:446) | yes `2503.10390` |
| l.409, 435 | `cohen2022low` | Cohen, Kim, Bartlett, Brown, "Low-overhead fault-tolerant quantum computing using long-range connectivity", Sci. Adv. 8 (2022) (bbl:250); no arXiv id in bbl | no |
| l.409, 435 | `ide2024fault` | Ide, Gowda, Nadkarni, Dauphinais, "Fault-tolerant logical measurements via homological measurement", arXiv:2410.02753 (bbl:722) | yes `2410.02753` |
| H2, T2, T5 general parallel scheme | `cowtan2025parallel` | Cowtan, He, Williamson, Yoder, "Parallel logical measurements via quantum code surgery", arXiv:2503.05003 (bbl:620) | yes `2503.05003` |
| H2, T2, T5 (the "hundreds of operators, 1-2x" data point) | `zhang2025time` | Zhang, Li, "Time-efficient logical operations on quantum low-density parity check codes", Phys. Rev. Lett. 134, 070602 (2025) (bbl:615); no arXiv id in bbl | **no** |
| H3, H4, T1-T4, T6, T15 (the main cited basis: "motivated by", "in line with", gamma reference) | `zheng2025high` | Zheng, Jiang, Xu, "High-rate surgery: towards constant-overhead logical operations", arXiv:2510.08523 (bbl:270) | yes `2510.08523` |
| H3, T6 | `cowtan2025fast` | Cowtan, He, Williamson, Yoder, "Fast and fault-tolerant logical measurements: Auxiliary hypergraphs and transversal surgery", arXiv:2510.14895 (bbl:404) | **no** |
| H3, H6, T6 | `chang2026constant` | Chang, He, Yoder, Zhu, Jochym-O'Connor, "Constant-time surgery on 2D hypergraph product codes with near-constant space overhead", arXiv:2603.02157 (bbl:645) | **no** |
| H3, H6 | `gu2026qgpuparallellogicquantum` | Gu et al., "QGPU: Parallel logic in quantum LDPC codes", arXiv:2603.05398 (bbl:732) | yes `2603.05398` |
| H6, T5, T6; low-weight LP basis and the actual gadgets of the table (l.450, 452) | `zheng2026high` | Zheng, Zheng, Jiang, Xu, "In preparation" (2026) (bbl:576) | **unpublished** |
| T3, T9 CZ fix-ups with 3P ancilla logical qubits | `horsman2012surface` | Horsman, Fowler, Devitt, Van Meter, "Surface code quantum computing by lattice surgery", New J. Phys. 14, 123011 (2012) (bbl:630) | **no** |
| T6 alternative | `huang2022homomorphic` | Huang, Jochym-O'Connor, Yoder, "Homomorphic Logical Measurements", arXiv:2211.03625 (bbl:743) | no |
| T6 alternative | `xu2025fast` | Xu et al., "Fast and parallelizable logical computation with homological product codes", Phys. Rev. X 15, 021065 (bbl:265) | no |
| T7, T17 codes of the time-efficient architecture | `caltech2026codeatlas` | Caltech & Oratomic, "Atlas of atomic fault-tolerant quantum memory" (2026), "In preparation" (bbl:635) | **unpublished** |
| M1, M2 factory T-state loading | `zhang2025constant` | Zhang, Zhu, Yuan, Li, "Constant-overhead magic state injection into qLDPC codes with error independence guarantees", arXiv:2505.06981 (bbl:758) | **no** |
| CCZ teleport + CZ corrections (l.576) | `litinski2022active` | Litinski, Nickerson, "Active volume ...", arXiv:2211.15465 (bbl:692), Fig. 15 | no |
| T21, T22 adder | `draper2004logarithmic` | Draper, Kutin, Rains, Svore, "A logarithmic-depth quantum carry-lookahead adder", QIC 6, 351 (bbl:625) | no (not checked beyond the folder list) |

Also held in `Library/` and relevant, although the paper does not cite them for this step:
`2603.05082` ("Parsimonious Quantum Low-Density Parity-Check Code Surgery") and `2607.28605`
("Logical computation with canonical lifted product codes"). Whether `2607.28605` is the promised
`zheng2026high` is not established by `main.bbl` (the entry carries no title or id).

## (c) The quantitative model

**Rounds per surgery.** `tau_s = (2/3) d_p` stabilizer cycles per PPM (`:211`, `:279`, `:489`, `:586`).
Benchmarked only for `bb_18` with `tau_s = 15` (`:452`). In the time-efficient architecture `d` "is taken
to be 20", so `tau_s = 40/3` cycles and one Toffoli layer's teleport + fix-ups cost `3 tau_s = 2d = 40`
cycles (`:766`). Factory surgery uses `tau_s^cult = 2 d_s/3 ≈ 5` at `d_s = 7` (`:513`, `:520`).

**Sequential model (what the paper constructs).**
- PPMs per computation unit: `tau(C_i) = (4 m_i + 4 beta_i + gamma_i) tau_s` (`:583`).
- Toffoli = 3 `Z''·P'` PPMs + 3 `X` PPMs + CZ corrections absorbed in the frame (`:570`, `:576`); the
  "4 beta" in the formula against the 6 PPMs listed at `:576` is not reconciled in the text (not found).
- Amortized time per Toffoli: RSA-2048 `43 tau_s` (space-efficient), `10 tau_s` (balanced) (`:713-714`).
- Ancilla (operation zone): `max(|A_m| + |A_p| + |A_f|)`, bridges excluded (`:448`, `:455`); one gadget
  at a time. Table rows (`:468-481`): memory lp20 (342, 200, 143) and lp24 (364, 208, 157), logical weight 1;
  processor bb_18 (189, 104, 86) logical weight 9 and lp^{3,5}_20 (813, 460, 357) logical weight 69;
  factory bb_18 (39, 20, 20). `N_A` = 894 / 924 (space-efficient, lp20 / lp24 memory) and 1,874 / 1,904
  (balanced) (`:489`, `:615`), "using only one basis of ancilla qubits" (`:626`).
- Totals: 9,739 / 11,033 / 11,961 / 13,255 qubits (`:618`). Runtimes 4e4 and 1e4 days (`:79-80`).

**Parallel model (time-efficient, the 97 days).**
- Parallelism `P` = number of CCZ states distilled and consumed simultaneously (`:753`); RSA-2048 uses
  `P = 1,160`, `n_batch = 2` (`:780`).
- Layers per batch of up to `P` Toffolis: 1 layer of parallel `ZZ` PPMs factory-to-processor (`:763`)
  + 2 layers of parallel `ZZ` or `ZX` PPMs for the CZ fix-ups using up to `3P` ancilla logical qubits
  (`:764`). Three layers, `tau_s` each (`:766`).
- PPMs per layer: not stated as a number. Derivable bound: up to `3P` two-body PPMs in the teleport
  layer (three qubits per CCZ); the fix-up layers act on "at most 6P logical qubits" (`:776`).
- Logical sets: each PPM is two-body, "logically disjoint" from the others in its layer (`:753`).
  Layer 1 is `Z`-type on a factory block and a processor block. Layers 2-3 mix `ZZ` and `ZX`.
- Ancilla: `gamma · (6P / r)` (`:778`), `gamma = 2` plotted, range 1-3; `r = 30 %` for `P >= 600`
  (`:774`). For `P = 1,160`: `6P/r = 23,200`, so `2 x 23,200 = 46,400` before the reuse credit of
  T16. Whether `6P/r` counts data qubits `n` or the footprint `N = n + floor((n-k)/2)` is not stated.
- Distillation time per batch: `8 x 15 x n_batch` cycles (`:763`), i.e. 240 cycles at `n_batch = 2`.
- Space: processor (logical count of the [gidney2019how] compilation + `n - 2 log n` adder ancillas,
  divided by `r`) + five factory blocks of `P` logical qubits + `P / n_batch` surface codes + operation
  zone (`:774-778`). Result `102,000 (+28,000, -4,000)` (`:780`).
- Time: a **speedup ratio** applied to adders only: ripple-carry `(2d/3)·25n` and `(2d/3)·2·15n`
  divided by "the depth of the carry-lookahead adder", averaged over controlled and uncontrolled
  (`:780`); lookups assumed to speed up alike (`:751`).

## (d) What the paper declines to specify (the paper's gap)

1. **Any construction for the parallel layers.** "Our goal is not to specify concrete circuits or
   instruction sets" (`:755`); "The schemes outlined below rely on continued improvements in such parallel
   logical gadgets" (`:755`); "future work can benchmark and optimize logical gadgets for measuring
   parallel PPMs" (`:778`).
2. **A known scheme for the mixed-type layers.** The fix-up layers need parallel `ZZ` **or `ZX`**
   measurements (`:764`), yet the paper states "we do not know such a construction yet that can measure an
   arbitrary set of logically non-overlapping logicals (including $Y$- and $XZ$-type) for any code with a
   guaranteed low overhead" (`:439`). The `gamma ≈ 1-2` reference value is for "$X$- or $Z$-type
   measurements" on `d ~ 10` codes only (`:778`). The only cited scheme that covers mixed types
   (`cowtan2025parallel`) has ancilla `Õ(k·omega)` (`:439`), not `gamma·n` with `gamma <= 3`.
3. **The codes.** Processor and factory codes of the time-efficient architecture come from
   `caltech2026codeatlas` ("In preparation"); no parameters, no block size (`:758`, `:774`). LP24, the
   lp^{3,5}_20 processor and bb_18 are not the stated codes of this architecture; only "e.g., the bb_18
   code" for `P < 100` factories (`:776`).
4. **gamma at the paper's scale.** No value is derived for `d = 20-24` or for `P = 1,160`; the range 1-3
   is chosen "to account for larger codes and more complex PPMs" (`:778`).
5. **Distance / fault tolerance of a merged code with ~P parallel gadgets.** Simulated: one gadget
   measuring one high-weight operator on `bb_18` (`:452`); the larger gadgets are "future work" (`:452`).
   The paper's own evidence for parallel surgery is the citation "numerical benchmarks on ≈ 10 PPMs"
   (`:228`). No logical error rate is charged to a parallel layer; not found.
6. **Attribution of the "1-2x" figure.** `:753` credits it to `zhang2025time`; `:778` credits
   `gamma ≈ 1-2` to `zheng2025high`. The text does not reconcile the two.
7. **Where the 3P fix-up ancilla logical qubits live and how they are prepared.** "could come from e.g.
   the factory codes that are freed" (`:764`); preparation, basis and readout PPMs are not listed. The
   fix-up circuit itself is given only by the citation `horsman2012surface`.
8. **Clifford gates other than fix-ups.** "at most six layers of CNOTs in the entire adder ... we neglect it"
   (`:760`). How a CNOT layer is executed on a high-rate block is not stated.
9. **Lookups, and everything that is not an adder.** No parallel lookup circuit is compiled; the adder
   ratio is "a reasonable proxy for the speedup of the full circuit" (`:751`).
10. **The explicit 97-day arithmetic.** The baseline runtime the speedup multiplies is not stated: the
    balanced figure 1e4 days is for the [gidney2025how] circuit, the time-efficient one uses
    [gidney2019how] (`:218`). How the 240-cycle distillation per batch enters the per-layer time is
    not written as a formula. The logical-qubit count of the [gidney2019how] compilation used for the
    processor size is not printed. Not found.
11. **Bridge systems** are excluded from every ancilla count (`:448`); in the parallel layers each
    two-body inter-block PPM would need one.
12. **Classical cost** of building gadgets in real time is acknowledged and not charged (`:448`).
13. **Factory surgery ancilla** is neglected in space (`:515`) and assumed under the `gamma` bound
    (`:778`); the cited construction (`zhang2025constant`) is replaced by a weaker requirement
    (`Õ(k_f d_s)`, marginal error only) without a construction (`:513`).
14. **Decoding of merged codes during parallel surgery**: not found.
15. **Stabilizer-measurement ancillas**: only one basis is counted everywhere, "by assuming that the
    $X$- and $Z$-stabilizers are measured sequentially" (`:213`, `:626`); the cycle time of 1 ms is not
    adjusted for it in the text (not found).

## Consequences for our design (for the owner's review)

- Item A1 of the gap report rests on T10 (`:766`). The paper gives the *interface* of the missing
  primitive precisely enough to design against: a layer is a set of logically disjoint two-body PPMs,
  `tau_s = 2d/3` rounds, ancilla budget `gamma·(size of the codes operated on)` with `gamma` in 1-3.
- The cited construction to follow first is `zheng2025high` (arXiv:2510.08523, in `Library/`): it is the
  reference named at T1, T3, T4 and T15. It covers same-type (`X` or `Z`) sets. The teleport layer
  (`ZZ`, all `Z`-type) fits that; the `ZX` fix-up layer does not, by the paper's own statement H6.
- For mixed types the only cited general scheme is `cowtan2025parallel` (arXiv:2503.05003, in
  `Library/`), with a larger provable ancilla bound.
- Not in `Library/` and needed to follow the citations exactly: `zhang2025time` (PRL 134, 070602),
  `horsman2012surface`, `cowtan2025fast` (2510.14895), `chang2026constant` (2603.02157),
  `zhang2025constant` (2505.06981). `zheng2026high` and `caltech2026codeatlas` are unpublished.
- The paper does not claim parallel surgery on LP24. A parallel-surgery pass applied to our LP24
  program is our extension of the paper's sequential architecture, to be labelled so.
