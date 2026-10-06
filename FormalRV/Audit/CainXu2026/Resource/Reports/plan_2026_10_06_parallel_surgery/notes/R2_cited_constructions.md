# R2 — The constructions Cain–Xu cite for parallel ("high-rate") surgery

Date: 2026-10-06. Read-only study; nothing was compiled or run. All line numbers refer to files under `Library/`.

Short names used below:

| Tag | File |
|---|---|
| CX | `Library/2603.28627/source/main.tex` (Cain–Xu 2026), bibliography `main.bbl` |
| P / PA | `Library/2503.05003/source/parallel_surgery_PRXQresub.tex` / `appendix.tex` (Cowtan–He–Williamson–Yoder, "Parallel logical measurements via quantum code surgery") |
| E | `Library/2503.10390/source/main.tex` (He–Cowtan–Williamson–Yoder, "Extractors") |
| H | `Library/2510.08523/source/main.tex` (Zheng–Jiang–Xu, "High-rate surgery") |
| L | `Library/2607.28605/source/main_PRX.tex` (Zheng–Zheng–Jiang–Xu, "Logical computation with canonical lifted product codes") |
| C | `Library/2407.18393/source/main.tex` (Cross–He–Rall–Yoder, "Improved QLDPC surgery") |
| WY | `Library/2410.02213/source/mainArxivFinal.tex` (Williamson–Yoder, gauging measurement) |
| Q | `Library/2603.05398/source/main.tex` (Gu et al., "QGPU") |

## 1. Main findings

1. **The paper itself says no construction exists for what the time-efficient architecture needs.** CX:437: "we do not know such a construction yet that can measure an arbitrary set of logically non-overlapping logicals (including $Y$- and $XZ$-type) for any code with a guaranteed low overhead". CX:755: "Our goal is not to specify concrete circuits or instruction sets". CX:766 then assumes "each layer of parallel two-body PPMs can be implemented in parallel using, e.g. high-rate surgery" in 3 τ_s = 2d rounds, and CX:778 prices the ancilla as γ·(6P/r) with γ = 1–3, taken from d ≈ 10 codes with X- or Z-type measurements only.
2. **Three different things are cited under one name.** They differ in what can be measured, what it costs and what is proved:
   - (a) *General, proved, expensive*: branching + gauging + adapters (P). Any logically disjoint Pauli products, X/Y/Z mixed, any stabiliser LDPC code. Ancilla O(tω(log t + log³ω)); it is a union of rate-1 graph gadgets, which H calls "low-rate surgery, parallel" (H:281, H:393–394).
   - (b) *General, cheap, unproved*: the randomized hypergraph ancilla (H). One Pauli type per gadget, distance by numerical search (QDistRnd/GAP), tested up to n = 1125, d = 10. No LDPC or distance guarantee (H:922, H:2058, H:2004).
   - (c) *Structured, cheap, proved for a code family*: HGP ancilla for HGP data (H), and intra-/inter-column hypergraph surgery for canonical lifted-product codes (L). L is the only cited construction that is specific to LP codes; LP24 fits its stated hypotheses on paper (monomial 3×7 seed, odd ℓ = 91) but L never treats LP24 itself.
3. **The extractor paper does not give same-block parallel measurement.** E:200: "At the moment, an EAC block measures one logical Pauli operator per logical cycle." E:1151: "If $\ML_1$ and $\ML_2$ have overlapping support, then the current design of extractors cannot measure them simultaneously." Its parallelism is across disjoint groups of blocks only (E:1262–1264).
4. **Every proved fault-distance statement is phenomenological and uses ≥ d rounds per step.** P proves d rounds of branching, then d rounds of measurement, with d rounds of idle padding between steps (PA:324–328); the single-step version is "expected", not proved (PA:328–330, P:955). CX uses τ_s ≈ 2d/3 (CX:489, CX:766).
5. **Papers not in `Library/`** (not downloaded): zhang2025time (PRL 134, 070602), cohen2022low, xu2024constant, xu2024fast / xu2025fast (arXiv 2407.18490), xu2025batched (arXiv 2510.06159), and also cowtan2025fast (2510.14895), baspin2025fast (2510.04521), chang2026constant (2603.02157), zhang2025constant (2505.06981). zheng2026high is listed as "In preparation" in the bibliography (CX `main.bbl`:576–578); `Library/2607.28605` has the same four authors and the content CX attributes to that reference (low-weight algebraic LP basis, seed gadgets), so I treat it as that paper. This identification is my inference, not stated in either file.

## 2. What Cain–Xu cite, and where

| Key | Reference (from `main.bbl`) | In Library | Cited for |
|---|---|---|---|
| cowtan2025parallel | arXiv 2503.05003 (bbl:620) | yes | "parallel surgery operations" CX:228, CX:753; general scheme, bound Õ(kω) CX:437 |
| he2025extractors | arXiv 2503.10390 (bbl:446) | yes | review of surgery CX:411; FT conditions CX:435; fewer gadgets CX:491 |
| zheng2025high | arXiv 2510.08523 (bbl:270) | yes | parallel PPMs CX:228, CX:753; γ ≈ 1–2 at d ~ 10 CX:778; "surgery system scales with the size of codes" CX:230 |
| zheng2026high | "In preparation" (bbl:576) | probably 2607.28605 | LP low-weight basis, 144 gadgets for LP24 CX:450; "Ongoing work further develops these constructions for LP codes" CX:753 |
| cross2024improved | arXiv 2407.18393 (bbl:255) | yes | single-operator surgery, bridges CX:409, CX:439, CX:452 |
| zhang2025time | PRL 134, 070602 (bbl:615) | **no** | CX:228, CX:753 ("hundreds of logical operators on distance-~10 codes with ancilla overhead on the order of 1–2× the code size") |
| cohen2022low | Sci. Adv. 8 (bbl:250) | **no** | origin of code surgery CX:409 |
| xu2024constant | Nat. Phys. 20 (bbl:230) | **no** | codes and noise model CX:162, CX:526 (not a surgery construction) |
| xu2024fast / xu2025fast | arXiv 2407.18490 / PRX 15, 021065 (bbl:687, 265) | **no** | homomorphic measurement as an alternative CX:491, CX:755 |
| xu2025batched | arXiv 2510.06159 (bbl:462) | **no** | single-shot surgery, "could remove" the d cycles CX:238 |
| gu2026qgpu | arXiv 2603.05398 (bbl:732) | yes (abstract only read) | "restricted patterns" with ancilla O(n) CX:437 |
| williamson2024low, swaroop2024universal, ide2024fault | 2410.02213, 2410.03628, 2410.02753 | yes (targeted reads only) | building blocks used by P and E |

What I know about the absent Zhang–Li paper comes only from P's description of it (P:286–289): brute-force branching and devised sticking; same-type (X or Z) products only; CKBB ancilla with space O(tω(log t + d)) and O(t²ωd); Y terms need |Y> states and a transversal S gate or distillation; mixed X/Z needs logical |0> ancillas; CSS only. I could not check the "1–2× the code size" figure CX:753 attributes to it.

## 3. Construction by construction

### 3.1 Cowtan–He–Williamson–Yoder, arXiv 2503.05003 (P)

Read: main text in full; appendix sections on the CSS basis, fault-tolerance proofs and simultaneous branching. Appendix sections on homological algebra and the toy examples (PA:3–237) were read by heading only.

**(1) What can be measured at once on one block.**
- A collection of *logically disjoint* Pauli products: their logical supports are disjoint (P:296–301). Physical supports may overlap arbitrarily (P:303). X, Y and Z terms may be mixed, with no |Y> states or extra code blocks (P:305). Theorem: P:809–811.
- Slight extension: products that have "the same or identity action on every logical operator", e.g. X̄₁Z̄₂ with Z̄₂X̄₃ but not X̄₁Z̄₂ with Z̄₁X̄₂ (P:322, P:824–826). Cost then scales with T = total number of non-identity terms.
- Arbitrary commuting sets: not in one step. Twist-free surgery splits each product into an X part and a Z part using logical |0> and |Y> ancilla qubits; the set is re-expressed as two "regular" generating sets; four parallel steps in total (P:828–839, P:870–872, P:927, P:931–939). Needs O(t) ancilla logical qubits and "a rate loss of at most a factor of 3" (P:946–948).
- Conditions on the code: any qubit stabiliser LDPC code (P:220, P:791–793). No expansion or product structure is assumed of the data code.

**(2) Ancilla system.** Two stages.
- *Logical basis first.* The scheme needs a basis with |x_i ∩ z_j| = δ_ij (P:712–715), obtained by Gaussian elimination (PA:242–262; general stabiliser codes via Gottesman's standard form, P:761–789). Its weights are **not** the minimum weights: bound n − m − k + 1, "ω ∈ O(n)" (P:729); ω throughout is "the largest weight of these chosen representatives" (P:729, P:365–368).
- *Brute-force branching.* A binary tree of hypergraph-product "branching stickers" glued to V = union of the supports. Each branch: the subgraph G₁ of (data qubits S₁, incident X checks χ₁), a transposed copy G₁ᵀ (S₁ become Z checks, χ₁ become qubits) joined 1-to-1, then a copy H₁ joined 1-to-1 (P:494–496). Repeated O(log t) times until every logical sits alone on a leaf (P:500). Cost: "each level of the tree uses O(tω) qubits and checks", total O(tω log t) (P:500). For mixed Paulis the branch is computed after an offline local Clifford that turns every term into Z (P:551–563); on a leaf every representative is a Z product (P:570).
- *Gauging graph on each leaf.* One graph per leaf: vertices = Z checks in 1-to-1 correspondence with the leaf's qubits, edges = new qubits, faces = a cycle basis (P:575–590). Desiderata: connected; O(1) degree; short perfect matchings for each original check, each edge in O(1) matchings; a cycle basis with O(1) length and O(1) congestion; relative Cheeger constant β_d ≥ 1 (P:595–620). Size O(ω log³ω) per leaf, the log³ from decongestion by thickening (P:624). The explicit recipe is in E:612–632: matching edges per check, add a constant-degree expander, decongest, thicken ℓ = max(t, 1/β) times, cellulate; degree ≤ 2(Δ+δ+1), edges ≤ ℓ(Δ+δ+1)|L|.
- *Adapters for products.* Graphs of the terms of one product are joined by universal adapters (P:636–654); "at most two adapters connected to any measurement graph" (P:813). A bridge is d edges between the two ports (E:735–740).
- Total: O(tω(log t + log³ω)) new data qubits and checks (P:684, P:810).

**(3) Rounds and fault distance.** Fault distance d, phenomenological noise (P:380, PA:320). Branching: ≥ d rounds (P:542–543). Gauging measurement: ≥ d rounds (P:630). Unbranching: one round (P:543). The proof inserts d rounds of idling between procedures and at both ends (PA:324–328). Doing everything in about d rounds total is "expected" but "We do not prove that this is possible here" (PA:328–330; also P:955, PA:617). Circuit-level distance is only bounded below by d/c for an unspecified constant c (PA:322). No threshold or logical-error simulation: "we also defer this to future work" (P:966).

**(4) Constructive enough to compile?** Mostly yes.
- Basis: Gaussian elimination. Branching: purely combinatorial from H_X, H_Z and the supports (P:494–500). Local-Clifford relabelling is offline (P:563).
- Gauging graph: needs a constant-degree expander with Cheeger constant ≥ β, a randomized decongestion algorithm (E:563–567) and a perfect-matching step; the paper treats these as black boxes (P:661). Distance is guaranteed by theorem if β_d ≥ 1 holds; certifying a Cheeger constant of a given graph is itself a hard computation, so a compiler would have to use a graph family with a known bound or over-thicken (E:649–654 gives min(1, ℓβ)).
- The authors warn about constants: "the constant factor overheads are formidable" (P:377); "it is imperative to minimise the weights of logical representatives" (P:961); numerical optimisation is left to future work (P:378).

**(5) LP codes; X, Z, mixed.** Applies to any stabiliser LDPC code, so LP24 is covered in principle. All of X, Y, Z and ZX products are covered if logically disjoint. The cost depends on ω of a basis that satisfies the overlap condition, which the general lemma only bounds by O(n).

### 3.2 He–Cowtan–Williamson–Yoder, "Extractors", arXiv 2503.10390 (E)

Read: introduction, main results, discussion, every definition/theorem/lemma statement in the Methods, both "practical considerations" sections. Proofs and the compilation section (E:1338–1520) were not read in detail.

**(1) What can be measured at once.** One logical Pauli per extractor-augmented block per logical cycle (E:92, E:200). Parallelism only across vertex-disjoint connected groups of blocks (E:136, E:1262–1264). Same-block parallel measurement is posed as an open question (E:201). The only same-block route offered is informal: for *non-overlapping* operators, cut the extractor graph into two subgraphs, and then "In practice one should check whether [the subgraph] is distance preserving, and potentially add more edges/qubits if not" (E:1145–1154); or deactivate the bridges between non-overlapping partial extractors (E:1166).

**(2) Ancilla system.** A fixed graph on all n qubits: a cycle per stabiliser on its qubits' vertices, plus a constant-degree expander, decongested, thickened ℓ = max(t, 1/β) with t ≤ O(log³n), cellulated (E:886–903). Degree ≤ 4Δ + 2(δ+1), edges ≤ ℓ(2Δ+δ+1)n ≤ O(n log³n) (E:904–908). Any logical Pauli of any type is measured by restricting the port function to its support (E:870–875, E:964–975). Bridges between blocks: d qubits and d−1 checks (E:97); between extractors, d edges (E:1017–1022). Partial extractors on a qubit subset T cost O(|T| log³|T|) (E:1097–1105).

**(3) Rounds and fault distance.** O(d) rounds, fault distance d (E:975). The fault-tolerance theorem asks for d rounds before, d during and d after (E:521–524); the paper notes that "Theorem [fault distance] asked for 3d rounds" and that practice should be set by benchmarking (E:808).

**(4) Constructive?** Yes as an algorithm (E:886–903), with the same expander and randomized-decongestion ingredients. The paper states that its bounds are loose and that real instances were certified by integer programming, not by the expansion condition (E:797–799).

**(5) LP codes; mixed types.** Any QLDPC code; any Pauli type. LP codes are mentioned only as a place where structure could plausibly be exploited: "We defer these studies to future works" (E:1170–1173). CX cites E for the statement that X-type gadgets "readily extend to other logical types (e.g. Ȳ)" (CX:454); E supports that for a single operator per gadget, not for parallel sets.

### 3.3 Zheng–Jiang–Xu, "High-rate surgery", arXiv 2510.08523 (H)

Read: results, discussion, methods; appendix sections on the general procedure, the HGP-ancilla theorem, the randomized algorithm and mixed-type measurement. The soundness proofs (H:1532–1800) and the HGP-data section (H:1846–1990) were not read in detail.

**(1) What can be measured at once.** The measured space is M = Γ₁(ker ∂₁ᴬ) (H:348–353): any subspace of X-type logicals (or, symmetrically, Z-type) for which an LDPC commuting diagram exists. One Pauli type per gadget for CSS codes (H:292).
- Structured case: the set must have a "generalized parallel structure" — a partition into at most k_D subsets, each the image of ker ∂ᴮ of one common classical code under some map γ₁ⁱ (H:1818–1832). For HGP data codes this is column-wise (H:533–545).
- Unstructured case: any set of X logicals, but "There is no universal gaurantee that for arbitrary logical basis, one can measure exactly an arbitrary logical set through a LDPC choice of Γ₁ and ker ∂₁ᴬ" (H:922); guaranteed LDPC and no gauge logicals only for a canonical basis with puncturing (H:926–928).
- Mixed type: only when the X index set and the Z index set are disjoint, by building the two ancillas in turn and adding logical checks (H:2151). With overlap: twist-free surgery with |Y> states, where "it is unknown how to prepare these Y resource states in parallel" (H:2153), or the canonical basis of P with a mixed-Pauli chain map, described in outline only (H:2155–2161).

**(2) Ancilla system.** A chain complex A₁ → A₀ → A₋₁ (X checks, qubits, Z checks) attached by chain maps Γ₁ (ancilla X checks → data qubits) and Γ₀ (ancilla qubits → data Z checks) with Γ₀∂₁ᴬ = ∂₁ᶜΓ₁ (H:307–335).
- Algebraic: A = HGP(B, D), dim ker ∂₁ᴬ = k_B·k_D, size Θ(n_B·n_D) (H:469, H:480–487). D must be an expander code with d_B, d_D ≥ d (H:477–479, H:1803–1808).
- Worst case without structure: l = 1, k_B = t, D a repetition code; overhead O(d_C), "similar to the devised sticker approach" (H:1840–1843).
- Randomized: start from the data Z checks restricted to the union of supports plus low-weight "logical checks" that remove unwanted kernel elements; then alternate adding qubits/Z checks to raise the distance and whole layers of X checks to keep degrees down (H:933–942; pseudocode H:2006–2046). Check degree limit: data degree + 2 (H:654, H:2048).
- Reported sizes: Gross code [[144,12,12]], up to 11 of 12 logicals, |A| ≤ |C| (H:697); spatially coupled codes up to [[1125,245,10]], about 200 measurements with "roughly twice the memory overhead" (H:743–747). Distances in that table are upper-bound estimates (H:720).

**(3) Rounds and fault distance.** Initialise A₀ in |0>, measure all checks for d rounds, measure A₀ in Z, apply a Pauli correction (H:909–913). Fault tolerance is reduced to the merged-code (dressed, subsystem) distance (H:413–415, H:1473–1480). Sufficient condition: soundness of ∂₁ᴬ up to t ≥ d and ancilla X-distance ≥ d give d_merge ≥ min(1, ρ/|Γ₁|)·d (H:427–433). Proved only for the HGP ancilla with an expander base code (H:477–479). For the randomized construction the distance is obtained by sampling low-weight logicals (H:939, H:2023–2024); the generalisation "loses the asymptotic gaurantee of expander graphs" (H:2004). Circuit-level simulation: Gross code only, 3, 7 and 11 logicals, 3 code cycles (H:736).

**(4) Constructive?**
- Algebraic HGP ancilla: constructive only once the commuting diagram is given; "It is nontrivial to construct such diagrams" (H:1813). "the hidden constant factors might be daunting" (H:1844).
- Randomized: an algorithm, but it needs repeated numerical distance estimation (H:937, H:939), can fail at initialisation (H:2058–2061), and showed a failure mode "when we simulated very large code examples" (H:2140). The authors call it "a proof-of-principle demonstration" (H:788). It is not a certified construction.

**(5) LP codes; mixed types.** LP codes are named as a natural extension that is left to future work: "We leave the exploration of HGP ancilla tailored to these codes and their logical basis to future work" (H:570). No LP instance is benchmarked. Largest distance tested is 10. Mixed type: see (1).

### 3.4 Zheng–Zheng–Jiang–Xu, canonical LP codes, arXiv 2607.28605 (L)

Read: summary sections on the basis and on parallel surgery (L:295–420), the canonical-basis definition and theorem (L:600–708), the parallel-logic section (L:1364–1583), the appendix on parallel hypergraph gadgets (L:4766–4818). The rest (≈ 4000 lines of proofs, graph surgery, extractor, magic injection) was not read.

**(1) What can be measured at once.**
- *Disconnected graph gadgets*: any set whose supports and anticommuting checks have limited overlap (L:1380–1392). In the canonical basis this includes mixed pairs Z̄_{i,j,m}, X̄_{i',j',m'} on different logical qubits, Z̄ operators in different columns, X̄ operators in different rows (L:1396–1397). For heavily overlapping sets L points back to branching (L:1413) and notes the cost "eventually blowing out the space costs" (L:1414).
- *Intra-column hypergraph surgery*: "an arbitrary collection of logically disjoint Z-type (respectively, X-type) PPMs supported on a single column (respectively, row) of logical fibres" (L:407–411, L:1505–1532).
- *Inter-column surgery*: the fixed pattern {Z̄_{i,j,m} Z̄_{i,j',m}} for all i, m between two columns, or {X̄_{i,j,m} X̄_{i',j,m}} between two rows (L:413–417, L:1571–1578). Whether a subset of these pairs can be selected is not found in the parts I read.
- Mixed X/Z products, Y terms and products spanning more than one column in a general pattern: not found in the hypergraph constructions.

**(2) Ancilla system.**
- Intra-column: skeleton hypergraph ∂₁ = B(A), the binary matrix of the classical seed code, attached transversally to one column of physical fibres (L:1510–1522, L:1528). Addressing by puncturing (removing columns of ∂₁) and augmenting (adding weight-2 rows); "when the logical PPMs are logically disjoint, the post-augmentation matrix ∂₁ is still LDPC" (L:1529). Connectivity maps have row and column weight 1 (L:1530). Then thicken with a length-m line graph (L:1524).
- Sizes for the [[1122,148,≤20]] code, one column = 66 logical qubits, m = 10: single-body |V| = 1630, |E| = 2457, |C| = 891; two-body |V| = 1630, |E| = 3757, |C| = 2711; merged stabiliser weight 9 (+1) (L:1455–1460). "ancillas only 2–4× the size of the corresponding data column" (L:411). A length-7 version is only "numerically estimated" from one random sample of 33 qubits (L:1462–1473).
- Inter-column: ∂₁ = A itself, attached to the two columns; "The merged code of this protocol is LP_l(A, B′), where B′ is obtained by appending an extra column with two 1s to B" (L:1572–1573). Ancilla O(n_A·l) (L:277); "no hypergraph thickening" (L:417).

**(3) Rounds and fault distance.** O(d) rounds for both (L:275–277). Distance conditions for an m-thickened hypergraph gadget whose Φ₁ has column weight ≤ 1 (L:1487–1500): (i) always if m ≥ d; (ii) if no gauge logical and (t, ρ_t)-sound, when m·t ≥ d and m·ρ_t ≥ 1; (iii) if no gauge logical, when m·λ(∂₁) + 1 ≥ d with λ(∂₁) = min over u ∉ ker ∂₁ of |∂₁u|. For a monomial seed with m_A ≥ 2, λ ≥ 2 (L:4809–4816). "No gauge logical" holds for monomial A that is "full-row rank except at b = 1+x" (L:4773–4774), and survives puncturing and linearly independent augmentation (L:4801–4802); but for joint (two-body) measurements, linearly dependent augmentation rows "would create genuine logical operators ... We need to add cycle checks to remove these" (L:4805). For inter-column surgery the distance argument is inheritance from the modified LP code; the sentence stating the conclusion is cut off in the source (L:1583 ends "this ensures that the LP inter-column surgery gadget is"). Merged-code distances for the magic-injection use are stated as ≥ d_s and ≥ min(d_s, d) (L:1673).

**(4) Constructive?** Yes, and the most compile-ready of all: the input is the seed matrix A, the column index and the target set; the output is ∂₁ after puncture/augment, the thickening length m and transversal maps. The distance certificate under (iii) is a closed-form inequality plus two rank conditions, with no numerical distance search. The canonical basis itself needs the ring decomposition of F₂[x]/(x^l+1) and an information-set alignment check (L:661–663).

**(5) LP24 and mixed types.** L's examples are [[1122,148,≤20]] and [[4350,1224,≤20]] (L:360); "5278" does not occur in the file. LP24's seed is a 3×7 monomial matrix over F₂[x]/(x⁹¹+1) (CX:357–363), symmetric LP(A, A*), ℓ = 91 odd, so it is of the kind L treats. Only Z-type-in-a-column, X-type-in-a-row and the fixed inter-column/inter-row ZZ/XX pattern are constructed. Residual logical qubits outside the canonical sector are not covered (L:663: "any additional logical qubits are residual").

### 3.5 Cross–He–Rall–Yoder, arXiv 2407.18393 (C) — targeted read of theorem statements

Single-operator gauge-fixed ancilla; the operator must be irreducible ("no smaller X-logical operators in its support", C:353). No bound on the weight of the gauge checks in general (C:356–357). X-distance preserved if ⌈L/2⌉ ≥ 1/β for the boundary Cheeger constant β of the operator's induced Tanner graph (C:492). Fault distance d with ≥ d rounds (C:639–640). Joint measurement of two operators that "do not share support" by min(|X̄₁|,|X̄₂|) bridge qubits (C:786–788); "If X̄₁ and X̄₂ do share support, then X̄₁X̄₂ is best measured with an X ancilla system" for the product as a single operator (C:786). Y measurement assumes X̄ and Z̄ overlap on exactly one qubit (C:915). Nothing on measuring several operators of one block independently in parallel was found in the parts read.

### 3.6 Others present, not read in full

- WY: gauging "can be applied directly to an arbitrary number of logical operators in parallel, provided that no pair of these logical operators act on a common qubit via different nontrivial Pauli operators" (WY:893); the hypergraph generalisation to overlapping commuting operators is posed as a question (WY:332).
- Q (QGPU): "parallel product surgery" using a second copy of the data patch; distance proved for hypergraph product codes and "numerically verify" for clustered-cyclic instances with k = 8 (Q:141). Not an LP construction.

## 4. Summary table

| | P (2503.05003) | E (2503.10390) | H algebraic | H randomized | L intra-column | L inter-column |
|---|---|---|---|---|---|---|
| Simultaneous set on one block | any logically disjoint Pauli products; same-or-identity overlaps | one operator per block per cycle | one Pauli type; "generalized parallel structure" | one Pauli type; any set if a low-weight logical check exists | logically disjoint Z products in one column, or X in one row | fixed ZZ pattern between two columns, or XX between two rows |
| Mixed X/Z/Y | yes | yes (single operator) | only disjoint X and Z index sets | same | no | no |
| Arbitrary commuting set | 4 steps + O(t) logical ancillas incl. \|Y> | no | no | no | no | no |
| Code hypotheses | stabiliser LDPC; basis with \|x_i∩z_j\| = δ_ij | any QLDPC | HGP-like structure; commuting diagram must exist | none stated; may fail | canonical LP, monomial seed, odd l | canonical LP, monomial seed |
| Ancilla size | O(tω(log t + log³ω)) | O(n log³n) fixed | Θ(n_B n_D), O(n) at best, O(d)× at worst | observed ≤ 1–2× block, d ≤ 10 | ≈ m × column; 2–4× column at d ≤ 20 | one column, O(n_A l) |
| Rounds proved | d + d (+ d padding each side) | d before, d during, d after | d | d | O(d) | O(d) |
| Distance guarantee | theorem (Cheeger ≥ 1 per leaf) | theorem (Cheeger ≥ 1) | theorem (expander base code) | numerical sampling only | closed form: mλ + 1 ≥ d, no gauge logicals | inherits LP distance (statement truncated in source) |
| Compile-ready algorithm | yes, with expander + decongestion subroutines | yes, same subroutines | no (diagram not given) | algorithm exists, not certifiable | yes | yes |
| Noise model of the proof | phenomenological | phenomenological | phenomenological | circuit-level simulation, Gross code only | phenomenological | phenomenological |

## 5. Hypotheses that are not automatically true for LP24

LP24 facts used here: [[5278, 1480, ≤24]], 3×7 monomial seed, ℓ = 91, stabiliser weight 10 (CX:357–370). Single-qubit logical operators in the algebraic basis have physical weight at most 224 for 1,476 of the logical qubits (CX:450).

| # | Hypothesis | Needed by | Status for LP24 |
|---|---|---|---|
| H1 | A logical basis with \|x_i ∩ z_j\| = δ_ij whose weights are small | P (ω enters the cost linearly) | A basis exists for every code, but its weight is only bounded by O(n) (P:729). L's canonical basis has this property (L:643) with weight controlled by seed codewords. Whether LP24's weight-≤224 basis (CX:450) is the canonical basis of L, and satisfies δ_ij for all 1480 qubits, is not stated. Must be checked on our supports. |
| H2 | LP24 is "canonical": information sets of the seed align over every irreducible factor of x⁹¹+1 | L (all constructions) | Necessary and sufficient condition at L:661–663. L says a "typical randomized code with odd lift size" qualifies (L:360) but does not treat LP24. To be verified by a rank computation over each factor. |
| H3 | All logical qubits lie in the canonical sector | L | False as counted: canonical sector k_c = r_A·r_B*·l = 4·4·91 = 1456 (L:316, L:663), and LP24 has k = 1480 (CX:366). So 24 qubits are residual and have no L gadget. My arithmetic: the 24 equals the excess of the (1+x) component (6·6 + 2·2 − 16), consistent with L:705–707; unverified. CX's figure of 1,476 low-weight qubits (CX:450) matches neither 1456 nor 1480; unexplained. |
| H4 | Seed "full-row rank except at b = 1+x" (no gauge logicals in the merged code) | L distance criterion (iii) | Stated as a hypothesis (L:4774). Not checked for the LP24 seed. |
| H5 | Thickening m with 2m + 1 ≥ d | L intra-column | For d = 24 this gives m ≥ 12 (my arithmetic from L:1496 and L:4810). L's tables use m = 10 for d ≤ 20. Ancilla grows linearly in m. |
| H6 | Two-body measurements inside a column need extra cycle checks | L intra-column, joint PPMs | L:4805. Raises the X-check count (2711 vs 891 in L:1455–1460). The construction of these cycle checks was not found in the parts read. |
| H7 | The measured set is one Pauli type and lies in one column (Z) or one row (X) | L intra-column | Our program's teleportation and CZ-fixup layers use ZZ and ZX PPMs between factory and processor blocks (CX:764–766). ZX products are outside L's hypergraph gadgets. |
| H8 | An LDPC commuting diagram exists for the target set | H | "nontrivial to construct" (H:1813); no guarantee for a non-canonical basis (H:928). |
| H9 | Numerical distance estimate is trustworthy at d = 24, n = 5278 | H randomized; also CX's own gadgets (CX:452, QDistRnd with ≥ 100,000 trials) | Sampling gives upper bounds only. H's largest instance is n = 1125, d = 10 (H:717). Not a certificate. |
| H10 | Relative Cheeger constant ≥ 1 for every leaf graph | P, E | Guaranteed by construction if a certified expander family and enough thickening are used; otherwise needs integer programming as in E:799. |
| H11 | d rounds per step, with padding | all proofs | CX uses 2d/3 per layer (CX:489, CX:766). The proved round count for P is at least 2d plus padding (PA:324–328). |
| H12 | Circuit-level fault distance | all | Only d/c for an unspecified constant c (PA:322). No circuit-level result exists for any parallel gadget on an LP code in the papers read. |
| H13 | Irreducible operator; bounded gauge-check weight | C | Not guaranteed (C:353, C:356). CX's own low-rate gadgets rely on C and WY (CX:452). |
| H14 | Reconfigurable connectivity between rounds | P (P:372) | Matches the atom-array setting (CX:448). Not a gap. |

## 6. Rough size of the general scheme on LP24 (my estimate, not from any paper)

Purpose: to see whether the proved general construction (P) is compatible with CX's γ = 1–3 (CX:778). Take t = 100 single-qubit measurements with ω = 224 (CX:450). P gives only an asymptotic bound, so the numbers below are orders of magnitude.
- Branching: about log₂ t ≈ 7 levels; each level adds on the order of tω ≈ 22,400 qubits plus as many checks or more (P:500); the first level alone can copy most of the block and its X checks twice (P:494–498). Order 10⁵ ancilla qubits.
- Leaf graphs: one per measured term, at least ω·(Δ+δ+1) edges each before thickening (E:631). Order 10⁵ more.
- Result: tens of LP24 blocks of ancilla for 100 parallel measurements, against γ·(block size) with γ ≤ 3 in CX. The proved general scheme does not support the paper's space estimate; only the structured (L) or unproved (H randomized) routes are in that range.

By the same proportional reading of L's table (|V| ≈ m·n_A·l, |E| ≈ m·m_A·l + (m−1)·n_A·l, which gives 1650 and 2475 against the tabulated worst-case 1630 and 2457 at m = 10 for the 3×5, l = 33 code), an LP24 column (637 data qubits, 364 logical qubits) with m = 12 would need about 7,600 ancilla checks of one type and about 10,300 ancilla qubits for arbitrary single-body Z measurements in that column. That is about two data blocks of ancilla qubits per column, i.e. inside γ = 1–3 for same-type single-column layers only. This extrapolation is mine and unverified.

## 7. What the constructions imply for a `.qec`-level syntax (input to the design step)

All four constructions describe a parallel measurement by the same data, which is what a syntactic form would have to carry and a checker would have to verify:
- the data block and the declared set of measured logical operators (as supports);
- an explicit ancilla complex: ancilla qubits, ancilla checks of each type, and the two attachment maps (ancilla checks → data qubits, data checks → ancilla qubits) (H:307–335; L:1418–1424; graph case E:380–405);
- initialisation basis, number of rounds, final ancilla measurement basis and the Pauli correction rule (H:909–913; E:502–510);
- how each logical outcome is the parity of a named set of ancilla check outcomes (E:507; H:347–353).

Checks that are decidable by sparse GF(2) linear algebra from that data: the merged checks commute (H:333); the measured space equals the declared set and contains no other logical (H:351, L:1423); degree bounds; the count of unfixed gauge logicals (L:1429–1434). The distance of the merged code is not decidable that way; it needs one of: a named theorem with checkable premises (L:1487–1500 for transversal maps; Cheeger ≥ 1 for graphs), or an explicit declared assumption. Mixed-type parallel sets on one block have a proved construction only through P's branching.
