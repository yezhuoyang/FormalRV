# SPEC BACKBONE — the three parametric Shor programs

Written to `SPEC_NORM.md`: **`W` → `S` → `A` → `R` → `N`**, every line present, `none` a value,
a missing line is a defect. All obligations ∀-parametric (never at the toy environment).

**Citation discipline.** `Paper.` lines marked **`✓`** were read first-hand this session. Lines marked
**`VERIFY`** are from recollection and MUST be checked against the source before anyone relies on them —
writing an unverified citation is precisely the hallucination this norm exists to prevent.

Three programs, one shape: **prepare → superpose → compute f → transform → measure → post-process.**
They differ in *which* `f`, *which* transform, and *what is recycled*.

---

# I. VANILLA SHOR — order finding  ✓ GROUNDED
**`FormalRV.Shor.Program.shorProgram : Circ` — `FormalRV/Shor/Program/ShorFull.lean`. A REAL
parametric `Circ`, not a skeleton.** The "cost skeleton" note refers to a *different* object,
`QEC.Kernel.ShorD25.vanillaShor : QecProgS` (`FormalRV/QEC/Kernel/ShorD25.lean`) — the two were being conflated.
Stage decomposition proved by `rfl`: `shorProgram_shape` (`FormalRV/Shor/Program/ShorFull.lean`).

**ONLY ONE OF THE FOUR STAGES IS A CIRCUIT.** `npar_H`, `QFTinv`, `measure_phase` are uninterpreted
`prim` names; their meaning is a name→definition **dictionary** (`FormalRV/Shor/ProgramAdapters/DenoteU.lean`,
`FormalRV/Shor/ProgramAdapters/Denote.lean`). So V2/V4/V5 below specify a *dictionary entry*, not a compiled band — and
`Circ.toGate` sends `prim` to `Gate.I`. This is `SPECS.md` F3's PATH GAP, live in the flagship program.

### V0. WHOLE PROGRAM
**W.** `BasicSettingRelaxed a r N m bits` (`FormalRV/Shor/VerifiedShor/RelaxedSetting.lean`):
`0<a<N` ∧ `Order a r N` ∧ **`N² < 2^m ≤ 2N²`** ∧ `N < 2^bits` ∧ `VerifiedCircuitSizing` (`1 ≤ bits`,
`N ≤ 2^bits`, `2N ≤ 2^bits`) ∧ `a·ainv ≡ 1 mod N`. `r` is **not** a syntactic parameter — it enters
via `ShorCfg`.
**THE STRICT BUNDLE IS DEGENERATE AND THIS IS PROVED.** `BasicSetting`'s `2^bits ≤ 2N` together with
`2N ≤ 2^bits` **forces `2^bits = 2N`**, i.e. `N = 2^(bits−1)`: `strict_hyps_force_pow2`
(`strict_hyps_force_pow2` in `FormalRV/Shor/ProgramAdapters/VanillaRelaxed.lean`), `strict_hyps_exclude_odd` (odd `N > 1` ⇒ `False`),
`strict_capstone_cannot_reach_15` (`:175`). **That is the "capstone DEGENERATE" note, and it is repaired**
by the relaxed bundle. Never write the strict one into a spec.
**S.** `∃ p, denoteProbU cfg shorProgram = some p ∧ p ≥ κ/(log₂ N)⁴`, `κ = 4e⁻²/π²`
(`shorProgram_succeedsU_relaxed`, `FormalRV/Shor/ProgramAdapters/VanillaRelaxed.lean`). With `1<N`, `Even r`,
`¬ a^(r/2) ≡ −1 [ZMOD N]`: a factoring bound **and** `∃ d ∣ N, 1<d<N` (`shorProgram_factors_N`,
`VanillaFactoring.lean:150`).
**A.** every modexp workspace qubit returns to `|0⟩`. Not proved parametrically — see the gap below.
**R.** count: `O(n³)` Toffoli | depth: — | space: `dimOf = m + bits + 3·bits+11` (`FormalRV/Shor/ProgramAdapters/DenoteU.lean`);
the exponent register is **not** recycled — the baseline GE2021 improves on.
**N.** moves: the distribution is peaked | false at: `N` even / a prime power / `r=1`; and **at the strict
bundle**, which is uninhabited for odd `N`. Fully discharged, zero hypotheses, at `N=15`:
`shorProgram_succeeds_at_15` (`:168`), `shorProgram_factors_15` (`VanillaFactoring.lean:191`).
**Paper.** ✓ repo-internal; Shor 1994 for the mathematics.

**THE ONE OPEN MATHEMATICAL GAP:** `LibraryAnchor.LibraryFaithful`
(`ProgramAdapters/LibraryAnchor.lean:75`) — the frozen gadget library is **not** proved equal to
`cModMulMCP` parametrically in `bits`; discharged only at `(2,3,2,2)`, `(3,5,2,3)`, `(5,15,2,8)`. And
`Circ.expand shorGadgets = cModMulMCP` is an anonymous `example … by decide` at `bits ∈ {2,3}` only
(`FormalRV/Shor/ProgramAdapters/Equiv.lean`). Its own header calls this *"the one remaining mathematical gap in the vanilla
arc."* ⇒ **This is the vanilla instance of the parametricity problem**, and it is the natural first
target for the canonical path.

### V1. prepare `|0⟩^m |1⟩` — inline, `shorProgram` in `FormalRV/Shor/Program/ShorFull.lean`
**W.** accumulator width `bits`. **S.** accumulator holds `1`, exponent holds `0`. **A.** none borrowed.
**R.** count: 1 `X` | depth: 1 | space: `m + bits`.
**N.** false at: accumulator `0`, which makes every product `0` and every later spec vacuous.
**Paper.** ✓ internal.

### V2. `prim "npar_H" [m]` — a DICTIONARY ENTRY, not a circuit
**S.** the entry denotes `H^⊗m`; then exactly **B1** of `SPECS.md` at `n := m`, **once the prim gap is
closed**. **R.** `m` H, depth 1. **N.** false at: an unbound dictionary entry, where `toGate` gives `I`.

### V3. `forRange j ∈ [0,m). ctrl j (embed m (call "modMulMCP" …))`  — the only real circuit
Exactly **K1** of `SPECS.md`. `W` adds F1's three call conditions and D1's control-disjointness.
`A` carries the **coherence** obligation. ✓ `Equiv.modMulMCP_toGate` (`FormalRV/Shor/ProgramAdapters/Equiv.lean`) is the
gadget-level anchor. Not parametric in `bits` — the `LibraryFaithful` gap above.

### V4. `prim "QFTinv" [m]` — dictionary entry
**S.** `QFTinv n := real_QFTinv_layer n` (`FormalRV/QPE/QPE.lean`), which ✓ **begins with
`bit_reversal_swaps n`** (`:84-89`) — so **H1's bit-reversal clause is satisfied at the dictionary
level**, and a spec omitting it would be false of the entry too.

### V5. `prim "measure_phase" [m]` — dictionary entry
**S.** Born distribution on the phase register `[0,m)`.
**N.** false at: measuring the accumulator instead, which yields `g^e`, not the phase.

---

# II. GIDNEY–EKERÅ 2021 — the coherent ideal-QFT program  the current target
`FormalRV/Shor/Program/GE2021IdealQFT.lean : ge2021IdealQFTFullShor` — 8 leaves, right-nested `Circ.seq`.
Decomposition proved by `rfl` (`IdealQFT/QFTSwap.ideal_program_decomposes`).

### G0. WHOLE PROGRAM
**W.** `N = pq` an RSA integer; `y = g^{N+1}`; `gcd(g,N) = 1`; `p + q < 2^m`; exponent lengths `2m` and
`m`, split at `nA`; coset padding `gpad` sufficient; **`numWinMul · wMul ≥ pieceCount · pieceLen`** (the
2026-08-13 repair — without it the multiply-add covers 2 of 8 factor qubits and computes the wrong
function); every env binding present (an unbound name evaluates to `0` and silently empties a loop).
**S.** measuring the exponent register yields `(e₁,e₂)`; Ekerå–Håstad **lattice** post-processing recovers
`d = log_g y ≡ p + q`; the factors follow deterministically as roots of `p² − dp + N = 0`.
EH **never recovers `r`** — a spec phrased as order-finding is about the wrong algorithm.
**A.** all coset/lookup workspace returns to `|0⟩`; the exponent register is **deliberately NOT
recycled** — that is the point of the coherent variant.
**R.** count: windowed model, `n_e/g_exp` uncontrolled multiplications | depth: — | space: **`n_e = 3m
= 1.5n + O(1)` exponent qubits, which the paper's `3n + 0.002 n lg n` figure EXCLUDES.** This is the
undercount claim, and it is **not yet a theorem** — see `N`.
**N.** moves: the outcome distribution is peaked | false at: `p + q ≥ 2^m`, where EH fails.
**The `R` space claim is currently unproved**: `exponent_arm_footprints` is a `rfl` at one toy
environment on one gadget body, resting on `Circ.wires` (which counts record *slots* as wires). A
parametric qubit **count** needs a cardinality/`Nodup` rule that does not exist.
**Paper.** ✓ `main.tex:482` (`n_e = 3m = 1.5n + O(1)`), ✓ `:485` (two registers, uniform superpositions,
two independent QFTs), ✓ `:533` (*"we assume the use of an ideal QFT"*), ✓ `:530` (recycling — what this
program deliberately does **not** do).

### G1–G2. `cosetPrepFromZero` ×2 — accumulator `p := 1`, workspace `w := 0`
**W.** `N` invertible mod `2^bits`; `cinv` exists with `c·cinv ≡ 1 mod 2^bits` (this repo has **shipped**
the failure of exactly this: a truncated inverse made the uncompute a controlled-add of ZERO and left
`N·reg` as entangled garbage, while all 83 shape guards passed); `pBase`/`wBase` bands disjoint.
**S.** `p` encodes `1` and `w` encodes `0` in the coset representation `√(2^{−gpad}) Σ_j |jN + k⟩`.
The `1` is load-bearing: a stage preparing `0` makes every product `0` and every later spec vacuous.
**A.** none borrowed.
**R.** count: `O(n)` Toffoli | depth: `O(n)` | space: `2(n + gpad)`.
**N.** moves: `|0…0⟩` to a periodic superposition | false at: swapping the two calls' arguments — which
the *current* stage-1 spec (`meas = 0`) cannot detect.
**Paper.** ✓ `main.tex:1007-1009`.

### G3. `hadamards expWire (numMults·wExp)` — the ideal QFT, part one
Exactly **B1**, at `n := n_e`. The semi-classical program has **no such stage** — it introduces `wExp`
qubits at a time because it is about to measure and recycle them. **This stage is the divergence.**
**Paper.** ✓ `main.tex:485`.

### G4. `X ctrl` — hold the lookup control at `|1⟩`
**W.** `ctrl` disjoint from every band.
**S.** the control wire reads `1` and nothing later writes it, making the windowed lookups unconditional.
**A.** none borrowed. **R.** count: 1 `X` | depth: 1 | space: 1.
**N.** false at: leaving it `0`, where every lookup addition is the identity, the accumulator never
moves — **and every resource count is still correct**. This is why `R` alone cannot certify a program.
**Paper.** ✓ `main.tex:590` — windowing turns `n_e` controlled multiplications into `n_e/g_exp`
uncontrolled ones.

### G5. `gModExpIdealLoaded` — the windowed modular exponentiation
**W.** F1's three call conditions; **the `numWinMul` covering condition**; table slices distinct
(the stride must move with the loop bound or slices alias).
**S.** on basis `|e⟩`: accumulator holds `g^{e₁} y^{−e₂} mod N` in coset representation, `eWin := m` so
window `m` addresses its **own** wires.
**A.** **workspace cleanliness** — every lookup/adder ancilla returned. Uncomputed garbage entangled
with `e` destroys the interference G6 depends on, and **no value proof detects it**.
This stage is **not measurement-free** (624 measurements at `idealEnvG`), so the coherence obligation
must go through the **measured channel**, not through linearity.
**R.** count: `numMults · 2 · numWinMul` lookup additions | depth: — | space: reuses the window ancillas.
**N.** moves: the accumulator | false at: `eWin := 0` (the recycled counterfactual), where the stage
covers 2 exponent wires instead of 6.
**Paper.** ✓ `main.tex:696` — additions controlled by *"the n main register qubits, the O(lg n) coset
padding qubits, and the n/gsep reduced runway qubits"*.

### G6. `gIdealIQFT` — the coherent inverse QFT
**W.** both blocks non-empty (`0 < a`, `0 < b`); band fits `dim`; the ladder respects the `nA` boundary.
**S.** the stage's unitary is the **two-block** `IQFT_{e₁} ⊗ IQFT_{e₂}`, **up to bit reversal per block**.
NOT `IQFT_(a+b)` — that spec is refuted at the shipped stage, twice over.
**A.** none borrowed. **measurement-free** — this single field distinguishes the analysed circuit from
the costed one.
**R.** count: per **H1**, per block | depth: `O(n_e)` | space: `n_e`, no reuse.
**N.** moves: the reference is not the identity channel | false at: `a = 0` or `b = 0`.
**Paper.** ✓ `main.tex:485` (two independent QFTs), ✓ `:533` (ideal).
**DISCHARGED** — `BlockComposition.shipped_idealRead_certified`, all five fields.

### G7. `gExpAllMeasure` — read the exponent register
**W.** record band disjoint from the exponent band.
**S.** Born distribution on the record band = the Born distribution of G6's output on `[expWire, +n_e)`.
**A.** none borrowed. **R.** count: `n_e` measurements | depth: 1 | space: `n_e` record slots.
**N.** false at: a read that measures nothing (`meas = 0`).
**Paper.** ✓ `main.tex:485`.

### G8. accumulator `mz` fold
**W.** the **register choice** — the product is in `p` when `numMults` is even and in `w` when odd,
because each multiplication swaps them.
**S.** measures every wire of whichever register holds the product; coset decoding is classical.
**A.** none borrowed. **R.** count: register width measurements | depth: 1 | space: —.
**N.** false at: reading the wrong register, which yields the workspace, i.e. `0`.
**Paper.** ✓ `main.tex:1019-1021`.

---

# III. GIDNEY 2025 — approximate residue arithmetic  ✓ GROUNDED
Paper `Library/2505.15917/source/main.tex`; reference code `assets/gen/detailed_example_code.py`.
Program **`Gidney2025Direct.gShor : Circ` (`Gidney2025Direct.lean:2925`)**, five stages.
**A spec backbone ALREADY EXISTS IN-TREE**: `FormalRV/Shor/Program/Gidney2025Backbone.lean` (815
lines, PURPOSE/PRE/POST/OBLIGE per stage, paper-cited, §5 covers all six limbs). **Use it; do not
re-derive.** It is uncommitted.
`Gidney2025Direct.lean` contains **0 theorems and 85 `#guard`s** — the assurance is entirely untrusted-
evaluator today.

### D0. WHOLE PROGRAM
**W.** `N = pq`, two similarly-sized primes (EH is specialised to that case); `h = g^{N−1} mod N`;
prime set `P` with `Δ_N(∏P) < 2^{−f}` (**Assumption 1**, `main.tex:339`); `L = ∏P ≥ N^m`
(`eq:bound-L`, `:257`); `ell = cl`; `D > cl`; bands disjoint (`#guard` over a 5-point grid, `:1733`).
**S.** ✓ *"The value `g^x h^y (mod N)` is computed under superposition, and discarded"* (`:835`);
repeated `≥ s+1` times; post-processing recovers **`d = dlog_g h`**, w.h.p. **`d = p+q−2`** (`:837-838`);
factors from **`p·(d − p + 2) = N`** (`:851`).
**NOT the GE2021 formulas** — GE2021 has `d = p+q` and `p² − dp + N = 0`. Do not copy that row.
The paper *describes* period finding but *runs* Ekerå–Håstad: ✓ `:188`.
**A.** **the modexp is NEVER UNCOMPUTED** — the output register is pre-loaded with a uniform mask
`s ∈ [0,⌈SN⌉)` and `f̃(x)+s` is measured (`:452-459`). So `A` here is *not* "uncompute cleanly"; it is
"the mask makes the residue safe to discard". A spec written from the GE2021 habit would state the wrong
obligation.
**R.** ✓ `< 1M noisy qubits`, `< 1 week` (`:78`, `:90`, `:1222`). At n=2048: `s=8, ℓ=21, w₁=6, w₃=3,
w₄=5, f=33, m=1280`; peak logical `1409`; **897864 physical**, reported as 1M for slack; **6.5e9
Toffoli**, `1399` qubits (logical cost table). *"The Toffolis column is expected Toffolis per factoring
(not per shot)"* (`:1125`) — `cif` bodies charged ½.
Repo total per prime: **34396 expected vs paper 34321 = 1.0022×**.
**N.** `#guard` negative controls exist and are attributable: stale-helper computes 6/24 (`:2534`);
pass-2-as-ADD zeroes the helper only sometimes (`:2708`); wrapping index leaves `Q_dlog ≠ 0` (`:2864`).
**Paper.** ✓ `:93` — *"The qubit count reduction comes mainly from using approximate residue arithmetic
(Chevignard+Fouque+Schrottenloher 2024)"*; ✓ `:95` — *"I reduce the Toffoli count by over 100x compared
to"* CFS.

### D1–D5. THE FIVE STAGES  (`:2927`–`:2935`)
`H` layer over `m` (EH input) ⨾ `gApproxModexp` (`:1410`) ⨾ `mzDescending` (accumulator) ⨾
`gGradientPrep` ⨾ `gQftMeasure` on `x` then `y`.
D1 is exactly **B1**. D5's `R` is ✓ pinned: **`mx + my = m` wires, none recycled** (`:3083`).

### D6. `gOnePrime i` — the six limbs ✓ VERIFIED (`:1393`)
`gLoop1 ⨾ gLoop2 ⨾ gLoop3 ⨾ gLoop4 ⨾ gUnloop3 ⨾ gUnloop2`, all `GadgetEnv` entries in `directGadgets`
(`:788`). Per-limb `W`/`S`/`A`/`R` are written out in `Gidney2025Backbone.lean:337-452`; the cost rows
reconcile to the paper within 1.0022×, with two attributed discrepancies (loop2 under by 110 because the
reference *shrinks* the register while the table charges uniform width; loop3 over by `2×35` because the
keystone runs on `ell+1`).
`gUnloop2` is **not** `gLoop2` reversed — `n` ASCENDS and the two ops are inverses in the opposite
order (`:896`).

### THE SINGLE BLOCKER (`Gidney2025Backbone.lean:659-665`)
**Four of the six limbs acquire superposition, and the bit-value semantics is blind to it — so their
`S` obligation "cannot even be STATED".** That is this program's instance of the layer confusion: the
spec needs the canonical path's Layer 2, not a `Circ → bits` rail.
Also recorded: *"the arithmetic instance record has 39 fields and NOT ONE names a circuit"* (`:670`).

### THE TWO RECORDED DEFECTS — current status ✓ CHECKED
**(a) `unloop3` drops the pass-2 XOR guard.** ✓ Paper has two distinct guards: `py:290`
`if not_phase_wrap:` (pass 1) vs `py:316` `if phase_wrap ^ not_phase_wrap:` (pass 2). **STILL TRUE AT
HEAD** (`b3f66286` has no `rslot`/`xslot`/`recBase`); **REPAIRED in the working tree** (`:1113-1121`).
**The "unrepresentable / layout change" claim is RETRACTED in-tree** (`:3465-3472`): `St.q` and `St.c`
are **disjoint arrays**, so the record band costs **ZERO qubits**. What made it look like a layout change
is that **`Circ.wires` returns BOTH indices of `.measure q c`** — i.e. the same `wires`/`qubitWires`
conflation that makes `exponent_arm_footprints` read as a qubit claim. One defect, two victims.
New cost: the repair's `H ⨾ measure q rslot ⨾ cif rslot (X q)` with `rslot ≠ q` is **refused by
`dFrag`**, because `toBaseCom` discards the measure slot and lowers `cif c` to a measurement of the
*quantum wire* `c`. **This is `SPECS.md` C1's "classical register is a fiction" gap, biting a real repair.**
**(b) `eq:max-infidelity` is FALSE.** ✓ `main.tex:504-505` states `1 − |⟨ψ₁|ψ̃₁⟩|² ≤ ε/S`, but `:500`
derives the **unsquared** deficit and then squares while keeping the constant. Repo is correct and honest:
`CFS/MaskedAmplitude.lean:129` proves `≤ 2·(ε/S)` and its docstring names the discrepancy.

### KEEP MARKED VERIFY
`|P| = 20806` is **not** a paper number (repo's own count at the shipped instance is 21640); `maskBits`
exists only in the reference code; `gradBits = 24` is justified nowhere (the paper gives only shot
failure `≲ nπ/2^g`, `:1613-1615`); **`cb` is VESTIGIAL** — threaded through every call with no reachable
consumer; whether `P_deviant` inherits the squaring slip is UNRESOLVED.

---

## HOW THE THREE COMPARE — the reason to spec them together
| | exponent register | transform | post-processing |
|---|---|---|---|
| Vanilla | not recycled | `IQFT_{n_e}` | continued fractions → `r` |
| GE2021 | **not recycled** (coherent) vs **recycled** (costed) — *the two are different circuits* | `IQFT_{e₁} ⊗ IQFT_{e₂}` | EH lattice → `d = p+q`, **never `r`** |
| G2025 | VERIFY | VERIFY | VERIFY |

The GE2021 row is the whole thesis: the paper **costs** the recycled circuit and **analyses** the
coherent one, and the reported space figure excludes a register the analysed circuit must hold.
