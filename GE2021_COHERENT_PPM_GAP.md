# GE2021 with a coherent QFT, compiled to PPM and to a surface code — and the gap to the paper

**Date** 2026-08-04 · **Source paper** Gidney–Ekerå, *How to factor 2048 bit RSA integers in 8 hours
using 20 million noisy qubits*, arXiv:1905.09749 (`Library/1905.09749/source/main.tex`).

Everything below is produced by code in this repository. Regenerate with:

```
LEAN_NUM_THREADS=1 lake env lean --tstack=80000 --run scripts/DumpGE2021Coherent.lean
python -m ftq_vm.backend.crosscheck_ge2021_ppm
python .recycle_design/validate_ge2021_coherent_ppm.py
```

---

## 1. What was built

The repo already had a full vanilla-Shor pipeline (`Circ → PPM → surgery schedule → FTQ VM`). It
could not be pointed at GE2021, for one concrete reason: **`Circ.toPPMSym` refuses `H`, `Rz`,
`ctrl`, `measure` and `cif`** (`Descent/Parametric.lean:56`) — which is every constructor a QFT is
made of. That is why every shipped `.sysprog` is a schedule of `shorArith`, the modular multiplier
*with the QPE wrapper removed*.

New in this pass:

| module | what it is |
|---|---|
| [FormalRV/Descent/CoherentPPM.lean](FormalRV/Descent/CoherentPPM.lean) | `Circ.toPPMSymN` — the parametric `Circ → PPM` compiler for the **coherent** fragment, plus its elaborator and a monotone/pooled ancilla allocator |
| [FormalRV/System/SurfacePPMListing.lean](FormalRV/System/SurfacePPMListing.lean) | the **surface-code** provenance header for a PPM surgery schedule (`PPMListing` printed an LP one only) |
| [scripts/DumpGE2021Coherent.lean](scripts/DumpGE2021Coherent.lean) | the emitter |
| [ftq_vm/backend/crosscheck_ge2021_ppm.py](ftq_vm/backend/crosscheck_ge2021_ppm.py) + [tests](ftq_vm/backend/tests/test_ge2021_coherent_ppm.py) | VM registration and 5 regressions |
| [.recycle_design/validate_ge2021_coherent_ppm.py](.recycle_design/validate_ge2021_coherent_ppm.py) | the validated cost model and the RSA-2048 projection |

Nothing invents a rotation recipe. Each leaf delegates to an object that was already validated:

| `Circ` leaf | rotations | source |
|---|---|---|
| `X` / `CX` / `CCX` | `gateRots` | `PauliRotation/Compiler/GateBridge.lean:52` |
| `H q` | 3 × π/4 | `ExactQFTInPPM.hRots` |
| `Rz q k` | one `Z[q]` at depth `k+1`, sign − | derived; `#guard`ed against `Float` with adjacent-depth negative controls |
| `ctrl a (Rz b k)` = `cphase` | 3 × depth `k+2` | `ExactQFTInPPM.cpRungRots`, whose denotation is proved (`denoteSeq_cpRungRots`) |
| `measure` / `cif` | `measure` / `measureSel` + `correctQ` | `PPM/Syntax/Program.lean` |

**The pipeline, end to end:**

```
GE2021IdealQFT.ge2021IdealQFTFullShor        (Circ, coherent QFT — main.tex:533's "ideal QFT")
  → Circ.instantiate                          calls resolved, 3 256 gates
  → Circ.toPPMSymN                            parametric PPM (loops stay loops)
  → PPMSymN.events ∘ allocPool                52 069 PPMStmt, PPMProg.wf = true
  → PPMListing.greedySchedule (width 2)       34 046 layers, layeringOK-checked
  → SysProg + provenance header               .sysprog
  → FTQ VM                                    ACCEPTED on surface d=27 AND qLDPC lp_20^{3,5}
```

## 2. Measured, at the environment where Lean elaborates the whole program

`GE2021Paper.fullEnvG` — `bits = 6`, `N = 15`, `numMults = 3`, `wExp = 2`, `n_e = 6`. Both programs
are read at the *same* environment so the comparison is like-for-like.

| | **coherent (ideal QFT)** | semi-classical (recycled) |
|---|---|---|
| PPM statements | 52 069 | 51 949 |
| `|T⟩` states | 4 221 | 4 200 |
| depth-≥4 rotations | 9 | 1 |
| non-`|T⟩` magic states | 12 | 1 |
| logical footprint (pooled) | 910 | 910 |
| greedy width-2 layers | 34 046 | 33 960 |
| surface `ge2021-d27`, cycles | **1 838 484** | 1 833 840 |
| qLDPC `cainxu-lp-d20`, cycles | **953 288** | — |

Greedy vs serial on the surface machine: **1 838 484 vs 2 811 726 cycles = 1.529×**, same 52 069
syscalls. The upper bound 2× is a theorem (`greedySchedule_cannot_beat_halving`), so a figure above
it would mean the emitter dropped work.

## 3. RSA-2048 projection

The ground program is ~10¹⁰ statements, so the projection uses a **linear model over the gate
census**, and the model is checked against Lean's own elaboration first, **exactly**:

```
COHERENT       stmts model 52069 = Lean 52069 ✓     |T⟩ model 4221 = Lean 4221 ✓
SEMICLASSICAL  stmts model 51980 − 31 dead = 51949 = Lean ✓   |T⟩ 4203 − 3 = 4200 = Lean ✓
```

GE2021's own `anc/estimate_costs.py`, run live at `eh_rsa(2048, 1e-3)`:
`n_e = 3029`, `g_exp = g_mul = 5`, `g_sep = 1024`, `d = 27` → **2 698 295 530 Toffolis,
19 248 768 physical qubits, 5.046 hours**.

| column | this pipeline | the paper |
|---|---|---|
| arithmetic, PPM statements | 124 121 594 334 | — |
| arithmetic, magic | **18 888 068 703 `|T⟩`** | **2 698 295 530 CCZ** |
| exact coherent QFT, rungs | 2 574 688 | — |
| exact coherent QFT, PPM statements | 14 279 729 916 | "negligible" |
| exact coherent QFT, non-`|T⟩` magic | **4 749 602 133** | "negligible" |
| wall clock | 1 358 hours | 5.046 hours |

---

## 4. The gaps

### G1 — `crzCost` under-counts every coherent QFT rung by one rotation ⚠ live defect

`GateLang.crzCost` (`GateLang.lean:1081`) costs a singly-controlled `Rz` as
`rzCost(k+1) + rzCost(k+1) + {cliff := 2}`, citing "the standard identity
`CRz(θ) = Rz(θ/2)·CX·Rz(−θ/2)·CX`". That identity realises **controlled-`Rz`**; `Circ.cphase` is
**controlled-phase**. The two differ by an `Rz` on the *control*.

Measured (numpy, `k = 1,2,3`): the two-rotation product **does not equal `cphase`, not even up to
global phase**; the three-rotation product equals it on the nose. So `cost?` under-counts every
`cphase` with `k ≥ 1` by one `rzCost(k+1)` — one `|T⟩` at `k = 1`, one unsynthesised rotation at
`k ≥ 2`. `k = 0` (`CZ`) is special-cased and correct, which is why no reversible program exposed it.

Pinned in `CoherentPPM.lean` §8, both numbers, with `CZ` as the discriminating control.

### G2 — the exact coherent QFT is **not** negligible; the banded one is

`main.tex:531` — *"the cost of implementing the QFT is negligible"*. `main.tex:533` — *"we assume the
use of an ideal QFT even though the implemented QFT is technically an approximation"*. **Those are
two different circuits, and this repo's object is the analysed one.**

Compiled exactly, the ladder over `n_e = 3029` is **2 574 688 rungs → 4 749 602 133 magic states that
are not `|T⟩`** — 25% of the arithmetic's entire `|T⟩` budget. Nothing prices them: `lowerRotN` emits
the cascade, `LowerRotN.deepMagicDepths` names their depths, and `DepthPrice.SynthesisPrice` has
**zero instances**.

And the paper is right about *its* circuit. Banding the ladder (dropping rungs of gap > b, which is
what synthesising to fixed precision does):

| band b | rungs kept | PPM statements | non-`|T⟩` magic | vs arithmetic |
|---|---|---|---|---|
| 8 | 24 160 | 1 050 204 | 253 428 | 0.00001× |
| 16 | 48 192 | 3 825 144 | 1 082 280 | 0.00003× |
| 32 | 95 872 | 14 475 504 | 4 441 680 | 0.00012× |
| ∞ (exact) | 2 574 688 | 14 279 729 916 | 4 749 602 133 | 0.115× |

**The gap is the word "negligible" applied across a circuit substitution the paper makes explicitly
and this repo's semantics layer does not.**

### G3 — 7× on magic states, and it is one lowering choice

`18 888 068 703 / 2 698 295 530 = 7.0000` exactly. `gateRots` lowers every `CCX` to
`hGate ++ cczGate ++ hGate` and `cczGate` is **seven π/8 rotations**. GE2021's factory distils **CCZ
states directly** (`use_t_t_distillation = False`) and charges **one per Toffoli**.

The PPM IR already has the right constructor — `PPMStmt.useCCZ` / `QecStmtS.magicCCZ`, *"three joint
merges against three magic patches"* — and `gateRots` does not emit it. This is a lowering choice,
not a disagreement about physics, and it is the **single largest resource gap** here and the clearest
thing to fix next.

### G4 — 269× on wall clock, and it decomposes into exactly two named causes

1 358 h against 5.046 h. Both causes are scheduling, not counting:

* **46 sequential PPM statements per Toffoli**, where the paper spends one reaction-limited CCZ
  injection (~10 µs). Fixing G3 removes most of this by construction.
* **Width 2.** The paper's board runs 28 factories in parallel; the greedy PPM scheduler pairs at
  most two merges, and `greedySchedule_cannot_beat_halving` proves no scheduler *of that shape* can
  exceed 2×. Wider layers need site-disjointness analysed over the whole program, not over adjacent
  pairs.

Neither is a claim that GE2021 is wrong. Both are places where this pipeline is more conservative
than the architecture it prices.

### G5 — the PPM lowering never recycled an ancilla patch, and the board refused it ✅ fixed

`lowerFlat` / `lowerFlatN` allocate a fresh ancilla wire per rotation and never reuse one. On the
toy program that is **14 557 ancillas over 901 data wires → 14 643 program patches**, and with
GE2021's own factory and routing tiles **20 385 logical = 31 963 680 physical against the
19 248 768 the paper reports — 1.66× over**. The FTQ VM refuses it: `BoardOverflow`. At `N = 15`.

`allocPool` draws ancillas round-robin from a fixed window. Measured at pool = 4, 8, 16, 32, 64, 128,
256: **the greedy schedule is 34 046 layers at every one of them**, identical to the monotone
lowering's. So the bound costs nothing — the width-2 pairing is blocked by data-patch contention,
never by an ancilla.

⚠ Stated limit: a reused patch is not a fresh `|0⟩`, and the emitted listing carries no
`request_ancilla` syscall for the re-preparation. The pooled listing prices the **space** honestly
and omits that **time**.

### G6 — the semi-classical sibling's QFT feedback is unreachable ⚠ live defect

`GE2021Paper.ge2021FullShor` — the paper-faithful **resource** object — conditions its 7
semi-classical phase rungs on classical bits `recBase + t` = 500, 501, 502, 504. **No `measure` in
that program ever writes them.** `Circ.mzRecord q rec` binds its outcome to classical bit `q` and
copies the value onto the **quantum wire** `rec`; the feedback then reads the *classical* bit of the
same index.

Under `runAt`'s own semantics (`.cif c b => if rd s.c (c.eval env aenv)`) those bodies cannot run for
any input. Confirmed three independent ways: statically (no `measure` targets those bits),
executably (`runAt` from `|0…0⟩` leaves them `false`), and by the compiler (exactly 7 blocks dropped
= exactly the 31-statement discrepancy between model and Lean).

**Consequence:** the coherent-vs-semi-classical delta reported in §2 (+120 syscalls, +0.253% cycles)
is really *coherent vs no-QFT-feedback-at-all*.

### G7 — scope limits, stated

* `QecStmtS.LogicalOp` carries **one** `axis` and a wire list, so a mixed-axis Pauli product
  (`Z[c] X[t] Z[a]`) is inexpressible on the `QecProgS` rail. The listings go through
  `PPMListing.emit`, which hard-codes `basis=0`; the VM has no Pauli axis at all.
* Listings are **flat** — O(program) text, 4.7 MB each. `PPMListing` §9's segmented emitter rolls
  loops only where the program has trip-uniform bodies; GE2021's windowed arithmetic is a better
  candidate than the constant-specialised vanilla multiplier, and applying §9's walker to `PPMSymN`
  is not done.
* There is **no encoding map** from GE2021's logical wires to `(code block, index)` and no semantic
  bridge from a PPM denotation to an encoded execution. A listing is a **schedule**, not evidence
  that the encoded program computes anything.
* `Circ.toPPMSymN` refuses general `ctrl` over a non-`Rz` body; GE2021 has none, measured.

---

## 5. What is checked, and by what

| claim | checked by |
|---|---|
| `Rz q k` sits at rotation depth `k+1` | `Float` guards + adjacent-depth negative controls, `CoherentPPM` §7a |
| `cpRungSym` instantiates to `cpRungRots` | constructor-for-constructor `#guard` over `d,x,y`, §7b |
| the new compiler agrees with the old one on the reversible fragment | `#guard` at 4 parameter tuples on `shorArith`, §7c |
| the axis sort is load-bearing | discriminating `#guard` at `x > y`, §7b |
| pooling bounds the footprint without dropping work | `#guard` on statement count, magic count and max wire, §7g |
| `crzCost` under-counts | numpy + both models pinned, §8 |
| the compiled PPM program is well-formed | `PPMProg.wf = true`, emitter refuses otherwise |
| the schedule is admissible | `layeringOK ppmCompat` as a structure **field** — a `LayeredPPM` cannot exist without it |
| the listings run | FTQ VM expander, 4 listings, 2 machines, 5 pytest regressions |
| provenance discriminates | both directions, `ScheduleMismatch` |
| the RSA-2048 model | exact match against Lean on both programs before anything is projected |

Root build green. No `sorry`, no `axiom`, no `native_decide` in the new modules.
