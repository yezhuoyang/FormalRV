# Table contracts: GE2021 and Cain–Xu

Reviewed 2026-09-04 against the current source files and locally stored primary papers. No Lake build was run for this follow-up review. The authorized source edits are the two `tSize` corrections, an inherited bound on accessed table words, and correction of the outcome comments. The outcome event and `1/8` bound are unchanged. No table contents were invented.

## 1. Confirmed missing semantic input: both top contracts still accept semantically unrelated tables

**Priority P1; confidence high.** GE declares `arrays T, Tbar` at [shared source:17](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog:17); its top `requires` is at lines 201–218. Cain–Xu declares the same arrays at [source:26](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/CainXu2026.prog:26); its top `requires` is at lines 317–356. Initially neither precondition read either array. The implemented accessed-word bound now requires `T` to fit its output width, but neither top relates `T` to modular arithmetic or `Tbar` to `T`. Replacing both arrays by zero still satisfies every table condition and preserves all numerical/layout conditions.

This is not a claim that the preconditions are inconsistent. One common scalar witness is `bits=5, cm=1, N=Ninv=15, wExp=wMul=1, W=5, gSep=pieceLen=3, lgPiece=1, numMults=numWinMul=6, nA=5, ehM=4, ehL=1, ehD=8, recSlots=596`. After the stride correction, set `tSize=4`. GE can use `(pBase,wBase,addrZone,accBase,addBase,expWire,recBase,ctrl,dim)=(0,14,28,76,81,87,93,99,696)`. Cain–Xu can use `(pBase,wBase,ancZone,addrZone,accBase,addBase,expWire,recBase,ctrlWire,dim)=(0,14,28,42,90,95,101,107,113,710)`. The arithmetic/layout conditions were checked directly, not by a new kernel theorem. This is the odd semiprime `15=3*5`, with positive second exponent width `ehL=1`.

**Why it matters:** the only exponent-dependent arithmetic in these chains comes through the addressed lookup values. GE shared lines 504–550 and Cain–Xu lines 1375–1411 select table offsets from the exponent window, source window, multiplication index, and pass. Their tops nevertheless demand a positive probability of a nonzero Ekerå–Håstad good pair (GE lines 227–234; Cain–Xu lines 366–373).

At `T=Tbar=0`, every table-selected addition vanishes. Provided the lookup workspace is coherently uncomputed as intended, the exponent remains its initial uniform product state; the inverse Fourier ladder then maps it to zeros. The required nonzero first output word would have probability zero. **This last sentence is a source-level counterexample argument, not a newly compiled theorem about either complete `.prog`.** I did not find an existing complete zero-table semantic refutation in the inspected lanes. Existing zero-table controls such as `ge2021Ideal_sees_the_table` ([Resource/Program.lean:592–598](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Resource/Logical/Gadgets/Program.lean:592)) prove resource sensitivity only.

## 2. The local modular-exponentiation rows do not supply the missing function relation

**Priority P1; confidence high.** GE's `gModExpIdealLoaded` contract at shared lines 442–457 promises clean exponent/address bands from a particular prepared input. `gLaRwAtLoaded` at lines 552–572 preserves a basis exponent and clears workspace. Neither says the residue becomes a modular product. Cain–Xu's `cxModExp` at lines 1435–1444 promises only that two workspace bands remain clean. These rows cannot imply the required Fourier distribution even after their state interfaces become compositional.

GE's existing outcome endpoint explicitly assumes `hborn`, whose conclusion is already the desired `1/8` bound on the actual final state ([Semantic/OutcomesChain.lean:575–576](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Readout/Outcomes/OutcomesChain.lean:575)). Supplying table correctness is necessary before that premise can be discharged from the algorithm; labelling it solely an analytic step obscures this separate semantic input gap.

## 3. `Tbar` needs a relation to `T`; basis-state rows cannot detect wrong relative phases

**Priority P1; confidence high.** GE reads `T` into the lookup output at shared lines 691–694. It measures those output bits in the X basis and conditionally applies `maskedPhaseFlips` at lines 775–782. The correction reads `Tbar` at lines 833–837. Cain–Xu has the same mechanism at lines 1327–1361. The top contracts do not constrain this relation.

The precise relation required by these bodies can be stated without guessing modular table values. Let `w=wExp+wMul`, `kL=w//2`, `kH=w-kL`, and `P(k,a,S)=prod(j<k, 1-bit(S,j)+bit(S,j)*bit(a,j))`; GE already calls this function `ppSpec` at shared line 60. For every used lookup offset `o`, output bit `i<W`, and address `a<2^w`, require

```text
bit(T[o+a], i) =
  (sum L<2^kL, sum H<2^kH,
    bit(Tbar[o*(W*2^kL) + i*2^kL + L], H)
      * P(kL, a%2^kL, L) * P(kH, a//2^kL, H)) % 2.
```

This is the exact phase-polynomial evaluation selected by the current circuit's indices. The relation, rather than a coincidental equality of the two arrays, makes the correction cancel the measurement-induced phase. A constant additive Boolean phase could be allowed only after proving it harmless under the chosen observation; the displayed equality is the straightforward sufficient contract.

For example, on two address values with `T[0]=0`, `T[1]=1`, taking `Tbar=0` leaves the post-measurement address branches proportional to `|0>+|1>` and `|0>-|1>`. Forgetting the measurement yields dephasing. On each separate basis input the sign is global and invisible to a density-matrix equality. Therefore an address-preserving basis row can be true while its intended coherent unlookup use is false. This explains why proving additional basis rows alone does not close the top Fourier argument.

The primary explanation of measurement-induced phases and their correction is [Gidney 1905.07682, local main.tex:200–206](C:/Users/yezhu/Documents/FormalRV/Library/1905.07682/source/main.tex:200). Its correction table is derived from the lookup and measurements, not freely unrelated data.

## 4. Confirmed table-stride defect: corrected with authorization

Both top preconditions formerly required `tSize=2^W`, although `W` is the number of output bits. GE's lookup address has `wExp+wMul` bits (shared lines 541–548), and the subtable offset is `((2*m+pass)*numWinMul+k)*tSize` (line 509). Cain–Xu uses the identical addressing at lines 1376–1385 and 1397. Thus consecutive subtables can overlap whenever `W<wExp+wMul`: with `W=1` and `wExp=wMul=1`, block 0/address 2 equals block 1/address 0.

**Changed:** GE shared line 204 and Cain–Xu line 323 now require `tSize=2^(wExp+wMul)`. `Audit/TableLayout.lean` binds both actual parsed top specs, proves that each precondition implies this clause, proves disjoint addresses for successive subtables, and records the old collision as a kernel-checkable arithmetic example. This fixes storage separation; it does not supply semantic table contents.

**Preservation record:** the earlier shared-source split was checked to preserve all 23 canonical parsed spec blocks and the checked program/35 gadgets, modulo spec ordering. That result describes the split only. The later `tSize` correction and accessed-word bound intentionally change the canonical top precondition. Historical numerical witnesses using `tSize=2^W` must be revalidated against the new precondition; a gate-count theorem that never assumes `requires` may remain true at an inadmissible old point.

### Historical cost witnesses are rejected by the current parsed preconditions

**Confirmed, kernel checked:** [GE `geTopEnv`:498](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Resource/Logical/Gadgets/Program.lean:498) sets `(wExp,wMul,tSize)=(2,2,4)`, whereas the current top requires stride `16`. [Cain–Xu `cxProgEnvAdm`:1938](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/Resource/Logical/Gadgets/Program.lean:1938) sets `(1,2,2)`, whereas the current top requires stride `8`. Their existing cost equalities do not demonstrate current admissibility.

The new [GE rejection lemma:51](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Semantic/Shared/Composition/TableLayout.lean:51) and [Cain–Xu rejection lemma:62](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Semantic/Shared/Composition/TableLayout.lean:62) prove failure of the actual parsed top `requires` for **any** evaluation context with those three lookup values, regardless of its other scalars or arrays. They import neither large `Resource.Program` module and do not retype a substitute precondition. This is a general rejection theorem using numeric pins; the connection to each historical declaration is the explicit source values above, not an imported equality between its environment and a spec context.

The old [Cain–Xu `cainxu2026_admissible_point_satisfies_its_requires`:2195](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/Resource/Logical/Gadgets/Program.lean:2195) proves a historical numerical conjunction containing `2=2^1`. It has no hypothesis or conclusion referring to the current parsed `requires`, so it can remain green while its name and docstring cease to describe the current source. Inline migration notices now flag both witness declarations and the adjacent claimed-admissible sections. Historical theorem statements, docstrings, and count values were preserved as requested.

Validation: direct `lake env lean FormalRV/Audit/Semantic/Shared/Composition/TableLayout.lean` passed with all eight clean gates and no warnings; log: [FormalRV-TableLayout-direct-check.log](C:/Users/yezhu/AppData/Local/Temp/FormalRV-TableLayout-direct-check.log). No Lake build was started for this follow-up.

### Accessed table words now inherit the leaf's width precondition

GE shared line 205 and Cain–Xu line 324 now require `∀ a < 2*numMults*numWinMul*tSize . T[a] < 2^W`. This is the existing `unaryQROMSegCoh` leaf precondition (GE shared line 726) lifted over every top-level call. There are `numMults` multiplication windows, two passes, and `numWinMul` source windows. Their consecutive subtables have `tSize` entries each, and each lookup begins at `base=0`. Consequently the bound covers exactly the contiguous input table region these calls address. It prevents silently truncating a table word that the leaf spec treats as a complete `W`-bit value.

`TableLayout.ge_requires_table_word_bound` and `cx_requires_table_word_bound` extract this exact quantified clause from the parsed top preconditions. The bound constrains representation only: zero tables still satisfy it, and modular arithmetic and phase correctness still require the contracts above. The top outcome comments now state only that the nonzero first word excludes the all-zero record, that the `1/8` margin remains unproved for the circuit, and that the modular `T`/`Tbar` relation is unspecified. The event and its numerical bound were preserved.

## 5. Intended arithmetic constraints are grounded, but require an explicit interface decision

The primary GE paper specifies `g` in the unit group, `y=g^(N+1)`, and the two-exponent function `g^e1 * y^(-e2)` ([1905.09749 main.tex:468–485](C:/Users/yezhu/Documents/FormalRV/Library/1905.09749/source/main.tex:468)). The exact nested window tables appear in [1905.07682 main.tex:463–490](C:/Users/yezhu/Documents/FormalRV/Library/1905.07682/source/main.tex:463): a forward table contains `K_m(e)*u*2^(k*wMul) mod N`; the reverse pass subtracts the corresponding inverse multiplier's product. Since these `.prog` bodies use addition on both passes, their second table must encode the modular negative inverse contribution in the actual register representation. Require every accessed entry to represent that value and fit its `W`-bit lookup output. GE explicitly requires canonical offsets in `[0,N)` in its primary paper ([1905.09749 main.tex:667–670](C:/Users/yezhu/Documents/FormalRV/Library/1905.09749/source/main.tex:667)).

The present tops have no `g`, `y`, or verified table constructor. Add a named table contract or constructor that binds the two exponent sections to these bases, handles the forward/inverse passes, and states the coset/runway encoding. Reuse the existing arithmetic identity `WindowedArith.tableValue` and `windowed_modProductAdd` ([Arithmetic/Windowed/WindowedArith.lean:96–106](C:/Users/yezhu/Documents/FormalRV/FormalRV/Arithmetic/Windowed/WindowedArith.lean:96)); do not duplicate their mathematics. The exact storage/encoding bridge remains work, so I made no speculative source edit for table values.

Cain–Xu's primary source explicitly presents adder replacement as a resource-estimate proxy and does not specify a concrete instruction set ([2603.28627 main.tex:749–755](C:/Users/yezhu/Documents/FormalRV/Library/2603.28627/source/main.tex:749)). Its paper therefore supports preserving the chosen underlying arithmetic while replacing the adder; it does not justify an arbitrary `T`/`Tbar` or determine this repository's exact table encoding by itself.
