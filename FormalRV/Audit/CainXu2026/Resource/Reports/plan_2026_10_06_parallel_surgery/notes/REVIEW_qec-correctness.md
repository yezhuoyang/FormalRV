# Review (QEC correctness) of DESIGN_parallel_surgery.md

Date 2026-10-06. Read-only review; no compiler, lake or VM was run. One GF(2) script on bit masks was run
(about 2 s, the design's own loader `notes/R3_lp24_stats.py` and `rank` of `notes/D_support_hypergraph_size.py`);
its output is in section 3. Short names as in the design: D = `DESIGN_parallel_surgery.md`;
H = `Library/2510.08523/source/main.tex`; L = `Library/2607.28605/source/main_PRX.tex`;
P = `Library/2503.05003/source/parallel_surgery_PRXQresub.tex`; WY = `Library/2410.02213/source/mainArxivFinal.tex`.

## 1. Verdict

- The skeleton normal form (D:117-126) is correct as stabilizer mathematics for a letter-consistent set, at
  `thicken=1`, with ideal operations. I re-derived: the rows commute; the measured group is
  {L(u) : u in the kernel of the full ancilla boundary}; a logical check that removes any unwanted class always
  exists; the split readout always lies in the image of the boundary, so the frame solve has a solution; the
  [[4,2,2]] example (D:251-275) is right.
- It is not yet correct or complete in five places: the distance rule called "premise-free" (F1, F2), the outcome
  and frame rules under thickening (F3, F4), the logical action of the frame on unmeasured logicals (F5), and the
  meaning of `gauge=` (F6). LP24 numbers computed for this review show that the gauge premise of L's shorter
  rules fails on most rows of the table at D:187-195 (F7).
- Nothing in the cited papers proves the general-letter form; it is the design's own lemma (F8).

## 2. Findings

| # | Severity | Finding | Evidence | Change to the design |
|---|---|---|---|---|
| F1 | blocker (for `distance=theorem(thicken_ge_d)` and owner decision 6) | The rule "m >= d, no other premise" (D:38, D:203, D:239, D:456, D:538) is not what L states. L's theorem is for a hypergraph surgery gadget as L defines it: the data code is CSS (L:1419), and "every nonzero L in Phi_1(ker d_1) corresponds to a nontrivial logical operator of Q" (L:1423), i.e. the measured space holds no stabilizer. The support hypergraph measures every same-type stabilizer supported in Q (D:135, H:351 allows it; L does not). On LP24 that premise fails for the large sets: 475 X stabilizers inside Q at X t = 1,480, 1,104 at Z t = 1,160, 1,141 at Z t = 1,480 (section 3). The proof is written for one Pauli type "without loss of generality" (L:4350-4352), so a mixed-letter system (X[d]Z[p]) is outside what is proved. | L:1419-1424, L:1487-1491, L:4503-4506, L:4350-4352; section 3 | The checker's premise list for `thicken_ge_d` becomes: CSS base codes; one Pauli type in the system; attachment column weight <= 1; no stabilizer in the measured space (dim of stabilizers inside Q = 0), or a written argument that L's proof survives measured stabilizers; m >= d. Until then the large-set rows print `unclaimed`. Remove "premise-free" from D:38, D:203, D:538. |
| F2 | major | The theorem bounds the dressed distance of the merged code as a subsystem code, with ancilla logicals treated as gauge (L:3510, L:3544-3545). It is a static code distance, not a fault distance of the r-round protocol. D:456-457 calls it "phenomenological", which misdescribes it. The proof of part (i) is one paragraph that says "the similar technique holds" (L:4530). | L:3510, L:3545, L:4530; H:413-415 is where fault tolerance is reduced to the merged distance | Rename the field's meaning: "dressed distance of the merged subsystem code >= d (L thm (i)), proof sketch not checked by us". State separately that the fault distance of the window with r rounds is unclaimed in every case. |
| F3 | major (wrong outcome for `thicken > 1`) | D:165 defines record j as the parity of N_q "in one fixed layer". In the thickened complex the data is attached to one layer only (L:4381-4387: "for arbitrary choose i"), and a vertex check of one layer has support on the vertical ancilla qubits V x [m-1]. A product over u_j in one layer therefore has ancilla support and is random. The measured operator is the product over u_j and over all m layers. | L:4357-4372 (boundary map), L:4381-4387 | State the expansion rule of `out[j]`: `new[i]` expands to the m copies (i, 1..m). If "layer" at D:165 means a time round, say "round". Add a thickened outcome test to T4 and a mutant "out over one layer only". |
| F4 | major | The frame solve (D:167-169) is under-specified. (a) The boundary must include the logical-check rows B: uniqueness "up to the measured group" holds only for the kernel of the full boundary; with the E rows alone, solutions differ by the unwanted classes U, which are not measured, and the frame would be wrong on them. For a two-body product the bridge qubit's readout fixes the byproduct on the product of the conjugates. (b) Under thickening only the readouts of the attached layer's E and B qubits enter; the other readouts are detectors only. (c) Existence of a solution relies on the unmeasured ancilla Z operators (cokernel) staying +1 from the \|0> preparation; with faults the readout can leave the image, and the design gives no rule. | own derivation; H:911-913 gives only "Apply Pauli frame correction"; L:4381-4387 | Write the solve as: (full boundary of the attached layer, rows E and B) u = (readouts of those qubits). Say that the cokernel parities of the readout are the checks of the readout, and what is done when they fail (decoded with the last round). `fix solve` must name a deterministic solution rule used by both readers, or be replaced by explicit `fix a[i]` rows only. |
| F5 | major | The frame L(u) is not a stabilizer. It acts as a logical Pauli on every unmeasured logical whose conjugate row meets Q in a set not orthogonal to u. Example on the corpus code: measure only logZ[0] = Z0Z2; Q = {0,2}; readout 1 gives frame Z0 (or Z2), which anticommutes with logX[1] = X0X2, an unmeasured logical. This is correct physics (the preserved operator is X0X2 Z_a), but the `.qec` text of D:279-306 does not say that later statements on the block see a byproduct that is a parity of the split band. D:421 (C2 iii) mentions an affine frame only for the listing. | own derivation; code rows at D:253-258 | Add to section 3.2: the split band carries, per readout bit, a declared physical Pauli (`fix`), and the logical byproduct on each declared logical row is the commutation of that Pauli with the row. Add an admission rule and a C2 clause that the byproduct is the same for every solution. Make T2 (t = 1 on FourTwoTwo) assert the byproduct on logX[1]. |
| F6 | major | `gauge=g` (D:237, D:152-154) counts the Z-type ancilla operators commuting with every new check, i.e. the cokernel of the boundary. L's premise is different: no logical operator of type 2, i.e. modulo the merged stabilizer group (L:1429-1434, L:3468-3473). A cokernel element is a merged stabilizer exactly when it extends to a redundancy of the base checks (H:920 "Z-metachecks"). Two numbers, not one. | L:1429-1434; H:920; H:938 "Verify if the Z-logicals of A are in the stabilizer group" | Print two fields or define `gauge` as the type-2 count (cokernel dimension minus the part generated by merged rows), recomputed by the checker. A-S5 and mutant 10 follow the new definition. |
| F7 | major (evidence, changes D:203-206 and experiment X2) | Computed for the table rows: cokernel dimension g = \|E\| - rank is 2 (X, t = 8, 64, 256), 8 (X, 1,160), 12 (both, 1,480 and Z, 1,160), 186 to 190 (Z, t = 8, 64, 256) and 92 (t = 1, both types). LP24 has only 12 redundant checks per type (1,911 - 1,899), so at most 12 of these are merged stabilizers: the Z sets with t = 8 to 256 have at least 174 type-2 logicals, and a single-logical system at least 80. For these L's rules (ii) and (iii) (m = 8 or 12) do not apply unless that many gauge checks are added; their weights are unknown. For the X prefix sets the count is at most 12 and the premise may hold. All columns of the boundary have weight 3 on these sets (7 appears only at whole-block sets), so lambda <= 3. | section 3; L:1493-1498 | Add g to the table at D:187-195. Replace "Neither premise has been evaluated" by these numbers. The m = 8 and m = 12 columns are not backed by any rule for the Z rows; mark them so. X2 must compute the type-2 count and the weights of the gauge checks needed. The illustrative `gauge=0` at D:312 should not suggest the usual case. |
| F8 | major (honesty of the citation) | The normal form "written for general letters" (D:117) and the claim "any stabilizer code and any [letter-consistent] set" (D:23-24) are not in H's lemma, which is CSS and one type (H:348-353, H:2151 "we have restricted to measurement of logicals of single Pauli type in a CSS code"). H gives the mixed-letter cone only as an outline and warns that commutation is not guaranteed in general (H:2155-2161). WY:893 is about parallel gauging graphs, one per operator, not about one hypergraph; it supplies the letter condition only. My derivation agrees with the design's claim, but it is ours. | H:348-353, H:2151-2161; WY:893 | State the general-letter lemma and its proof (about ten lines: commutation by the q / a_s pairing; measured group = kernel of the full boundary; existence of logical checks by extending a linear functional on K) in the design, and mark it "own lemma, checked per instance by A-S2..A-S4 and C2, not cited". In the gap template D:519-520, "provided by the cited construction" holds for same-type sets, and for disjoint X and Z index sets by H:2151; not for Y letters. |
| F9 | major (gap wording) | D:179 and gap (c)(2) at D:526 say there is "no construction" for X-type and Z-type operators of one block in one window. Letter consistency depends on the representatives. In a basis with \|x_i ∩ z_j\| = delta_ij (P:714) an X logical and a Z logical on different logical qubits never share a qubit, and H:2161 says exactly this removes the obstruction. The obstacle measured so far is our header basis (solver output), not the absence of a construction. The paper's own sentence is narrower: none known "with a guaranteed low overhead" (D:55). | P:714; H:2155-2161 | Reword: "not letter-consistent in the declared basis; a delta_ij basis or other representatives may make it so (experiment X4); weight then unknown". The generator should try other representatives (multiply by stabilizers) before it splits a layer, or the report must say it did not try. |
| F10 | minor | Letter consistency implies that the chosen representatives commute pairwise, so the commutation part of D:110 and A-T2 is implied at the system level. What remains to check is at the statement level (logical labels). | own derivation | Say which check is which; `commuting=` belongs to the statement only. |
| F11 | minor | "one bridge logical check per product" (D:178, D:505) is wrong when products share a factor. The count is dim U. For Z[a]Z[p1], Z[a]Z[p2] it is 3 - 2 = 1. | D:144-148 (the design's own definition of U) | Replace by "dim U logical checks; t for t disjoint two-body products". |
| F12 | minor | Signs for Y letters. L(u) is the plain tensor product of letters; a declared Y logical is i X Z, and on c overlap qubits the tensor product differs by a power of i. A-S3 "sign included" needs phase arithmetic modulo 4, and base-check signs under an earlier tracked frame. | D:165-166, D:348 | A-S3: compute the phase in Z_4; state that base checks named in `out[j] ... base` contribute their tracked sign. |
| F13 | minor | `out[j] ... base slot.i` (D:223): the listed base checks must be kept checks. A deformed check has ancilla support and its bare value is not measured in the window. For CSS same-type sets this holds automatically; for general letters it does not. | D:121-126 | Add to A-S1: a `base` row of `out` is not named by a `deform` row. |
| F14 | minor | Q is "the union of the supports of the declared products" (D:142). For a two-body product inside one block the support of the product row (symmetric difference) and the union of the factor supports differ; with the union each factor lies in K and a logical check is needed; with the product row it may not be. | D:142-148 | Fix the definition (support of each product as one Pauli string) and say so. |
| F15 | minor | Thickened sizes at D:155-156 and D:466-467 omit the copies of skeleton cycle checks: L's faces are C x [m] plus E x [m-1] (L:4366-4368). | L:4363-4368 | Add m\|C\| to "merged rows added" when gauge checks are present. |
| F16 | minor | A logical-check qubit has no Z-type check in the skeleton (it is in new checks only). This is consistent with H (the logical check is a row of the ancilla boundary, H "partial^l" at H:2062-2068), but D:121-126 lists deformed checks "for each s in E" without saying that B qubits have none and that their readout is random and enters the frame (F4). | H:937, H:2062-2068 | One sentence in the normal-form table. |
| F17 | minor | Tests miss three cases that the mathematics distinguishes: a set whose Q contains a base stabilizer; a one-block set with U != 0 (logical check inside one block); a thickened system with a nonzero type-2 count. | D:545-555 | Add them to T2/T4 with their mutants. |
| F18 | minor | Rounds. r = d follows H:911 ("Repeat for d rounds"). P's proof uses d rounds per step with d rounds of padding (R2 item 4, PA:324-328), and no cited text proves r = d for the support hypergraph on LP24. D:170-171 is honest about the default but D:81 groups "at least d" for all cited proofs. | H:911; notes/R2_cited_constructions.md:26 | Keep r as a field; add "sufficiency of r = d for this merged code: unclaimed" to the not-verified list at D:449-457 (it is there as "that r rounds suffice"; keep it and cite H:911 as the only source). |

## 3. Numbers computed for this review (MODEL input, prefix sets of the header basis)

`rank` = rank of the opposite-type checks restricted to Q; `stabInQ` = dimension of same-type stabilizers
supported in Q; g = \|E\| - rank (cokernel of the skeleton boundary, no logical checks).

| Set | \|Q\| | \|E\| | rank | stabInQ | unwanted | g | boundary column weight min/max |
|---|---:|---:|---:|---:|---:|---:|---|
| X, t = 1 | 182 | 273 | 181 | 0 | 0 | 92 | 3/3 |
| X, t = 8 | 279 | 273 | 271 | 0 | 0 | 2 | 3/3 |
| X, t = 64 | 335 | 273 | 271 | 0 | 0 | 2 | 3/3 |
| X, t = 256 | 527 | 273 | 271 | 0 | 0 | 2 | 3/3 |
| X, t = 1,160 | 2,244 | 1,092 | 1,084 | 0 | 0 | 8 | 3/3 |
| X, t = 1,480 | 3,854 | 1,911 | 1,899 | 475 | 0 | 12 | 3/7 |
| Z, t = 1 | 182 | 273 | 181 | 0 | 0 | 92 | 3/3 |
| Z, t = 8 | 639 | 819 | 631 | 0 | 0 | 188 | 3/3 |
| Z, t = 64 | 697 | 819 | 633 | 0 | 0 | 186 | 3/3 |
| Z, t = 256 | 1,431 | 1,365 | 1,175 | 0 | 0 | 190 | 3/3 |
| Z, t = 1,160 | 4,176 | 1,911 | 1,899 | 1,104 | 13 | 12 | 3/7 |
| Z, t = 1,480 | 4,520 | 1,911 | 1,899 | 1,141 | 0 | 12 | 3/7 |

- The \|Q\|, \|E\| and unwanted columns agree with the design's table (D:187-195). The declared rows are
  independent modulo stabilizers in every row.
- Not computed: the type-2 count itself (only the bound g - 12), lambda, any distance, any set other than
  prefixes, any two-body or mixed set.

## 4. What I checked and found correct

1. Commutation of the merged rows for general letters (D:132).
2. Measured group = kernel of the full boundary, including stabilizers in Q (D:133-135; H:348-353 for CSS X).
3. A logical check separating any unwanted class exists (a linear functional on K that vanishes on the
   stabilizers in Q and on span(S) extends to all of Q). Its weight is not bounded, as D:149-151 says.
4. Overlapping supports and shared logical factors of one letter work (D:113-115).
5. X[d]Z[p] across two blocks with one bridge qubit measures the product and neither factor.
6. The readout lies in the image of the boundary in the ideal case, so the frame solve is solvable.
7. Thickening keeps the kernel (the path is connected), so exactness of the skeleton carries over; the qubit
   count \|E\|m + \|Q\|(m-1) matches L:4363-4368; the table arithmetic at D:187-195 is right.
8. The [[4,2,2]] example: rows commute, five independent rows on five qubits, out[0] and out[1] equal the
   declared logicals, the fix on readout restores XXXX.
9. Line references H:909-913, H:920, H:926-928, H:933-942, WY:893, L:1487-1500, L:4357-4372 point at the
   quoted text.

## 5. Not checked

- The proofs of L's theorem and lemmas beyond the statement and the proof paragraph at L:4503-4532.
- P's and E's constructions (not followed by the design).
- The `.qec` grammar, the lowering and the cost model, except where they carry the mathematics above.
