# GE2021 (Gidney–Ekerå, arXiv:1905.09749) — the parametric program, for review

Source of truth: [GidneyPrograms.lean](GidneyPrograms.lean), definition `ge2021Program`.
All listings printed by `Circ.prettyG` from the Lean definitions. Full dump:
[dump_ge2021.txt](dump_ge2021.txt).

## DECISION — which program is "GE2021"

Two `Circ` programs answer to that name. This resolves it.

**`ge2021Program` (this document, per exponent BIT) is DEMOTED.** It is not the paper's circuit
and is welded to nothing. It is retained only as the record of a defect, and no downstream work
should build on it.

**`GE2021Composed.lean` (per WINDOW) is the GE2021 artefact.** It welds by `rfl` to
`interleavedPerWindowRecycledFF`.

The repo had already ruled on this and I did not notice I was contradicting it.
[GE2021StageWeld.lean](GE2021StageWeld.lean) says in its own header: *"this file's target is NOT
GE2021's circuit … GE2021 Fig-2 is PER-WINDOW … The repo's object for that is
`interleavedPerWindowRecycledFF`. Treat THAT as the GE2021 weld."* `ehRecycledRegister` — what
`ge2021Program` folds — is exactly the per-bit shape that header disowns. I wrote that warning
and then spent a round planning repairs to the shape it warns against.

### My earlier repair plan was wrong, and here is the correction

I proposed swapping in the `expWindowInPlace` / `windowedExpInPlace` family and said it "closes
D1, D2, D3 and D5 together". It does not:

1. **It keeps the per-bit fold.** The swap replaces the multiplier inside
   `ehRecycledRegister`; the granularity defect is in the fold around it, which is the actual
   Fig-2 divergence.
2. **Neither `expWindowInPlace` nor `windowedExpInPlace` takes a `tBase`.** GE2021 has TWO
   exponent registers; with no table base they would read the same rows of `T` — reintroducing
   D2 one level up, which is precisely the bug this whole round was about. Threading a table
   base is a **signature change to a welded gadget**, so it forces a re-weld against
   `windowedExpInPlaceQ`.

So it is not a drop-in. The real work is: adopt the per-window fold, thread a table base through
the multiply family, and re-weld. Scoped, but not small — and it should follow the chain landing
in CI, not precede it.

---

## Status of the defects (updated 2026-07-25)

| # | defect | status |
|---|---|---|
| D1 | `ge2021InterleavedCircuit` = `Com.cskip` | **open** — root cause is D5, not the lowering |
| D2 | multiplier reads one table (`tOff=0`) for every window and bit | **open** — fixed by the D5 swap |
| D3 | `ge2021Program` is not the welded circuit | **open** — fixed by the D5 swap |
| D4 | `scRecycledStage` ends in a bare `measure`, no reset | **FIXED** — now `Circ.mz` |
| D5 | per-exponent-**bit** with a *quantum-controlled* multiply | **open** — the disease (see below) |
| D6 | `w = [2,2,3]` but indexed at `off[0]-1 = 3` ⇒ silent width 0 | **FIXED** + build-failing guard |
| D7 | `Cf` declared, indexed nowhere | **FIXED** — removed from `arrs` |

**D5 is the one that matters, and it reframes D1.** `main.tex:590` says the controlled
multiplications "become $\ell_{exp}/g_{exp}$ **uncontrolled** multiplications" and `:1015` says
the exponent qubits are "used as **address** qubits". This program quantum-controls a
multiplication the paper never controls. So `toBaseCom` returning `none` (→ D1) is the lowering
correctly refusing a circuit that should not exist; enriching the lowering would faithfully
preserve the wrong circuit. D2 and D3 fall out of the same choice.

The fix is a swap, not new code: the `expWindowStep` / `expWindowPass` / `expWindowInPlace` /
`windowedExpInPlace` family already in [GidneyPrograms.lean](GidneyPrograms.lean) is
per-exponent-**window**, takes the exponent from `eBase` as **address** qubits via
`copyWindowAt` (no `ctrl`), threads `tOff = tBase + j·tSize`, and gives its forward and
uncompute passes *different* table offsets (`2k·numWin·tSize` vs `(2k+1)·numWin·tSize`). It is
welded gate-for-gate to `windowedExpInPlaceQ cuccaroAdder` at 3704 gates. Adopting it closes
D1, D2, D3 and D5 together. **Not yet done** — it is a rewrite of `ge2021Program`, not an edit.

---

## ⚠ The three defects as originally found

Preparing this document required dumping what `ge2021Program` actually expands to. Three
things came out of that, and the first is serious.

### D1. `ge2021InterleavedCircuit` is the EMPTY circuit — proved

[GE2021Circuit.lean](GE2021Circuit.lean) defines
`ge2021InterleavedCircuit := Circ.toBaseCom! aenv dim env (ge2021Source aenv env)` and its
header claims to supply "the object the repo did not have". It does not. It is `Com.cskip`:

```lean
theorem ge2021_is_empty :
    ge2021InterleavedCircuit arrs ge2021Env 128 = Com.cskip := by rfl
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Why.** The top level applies `ctrl eWireY (ehWindowRound …)`. `ehWindowRound` contains
measurements (`unaryQROM` and `gidneyAddMeasured` both measure). `Circ.toGate?` returns `none`
on `measure` ([GateLang.lean](GateLang.lean), the `.H _ | .Rz _ _ | .measure _ _ | .cif _ _`
case), so the `ctrl` case of `toBaseCom` returns `none`, `seq` propagates it, and
`toBaseCom!`'s `.getD Com.cskip` turns the whole program into nothing.

**Why the file's own checks did not catch it.** They check `noCall`, `comReady`, a gate-count
profile, and — line 71 — that the source is *refused* by `toGate?`, which the file frames as
"the whole point". Every one of those is about the **source** `Circ`. Not one of them looks at
the lowered `BaseCom`. The file even says lowered statements "must be PROVED"; none were.

This is a genuine cheat in my earlier work: a definition presented as the missing paper-faithful
object, which is definitionally empty.

### D2. The multiplier reads ONE table for every window and every exponent bit

```
gadget ehWindowStepAdHoc(wM, W, yBase, addrBase, ancBase, q, j, cb)
  copyWindowTo(w=wM, yBase=yBase, j=j, addrBase=addrBase)
  lookupAdd(w=wM, W=W, addrBase=addrBase, ancBase=ancBase, q=q, posStride=1, cb=cb)
  copyWindowTo(w=wM, yBase=yBase, j=j, addrBase=addrBase)

gadget lookupAdd(w, W, addrBase, ancBase, q, posStride, cb)
  unaryQROM(…, base=0, tOff=0, cb=cb)
  gidneyAddMeasured(n=W, cb=cb)
  unaryQROM(…, base=0, tOff=0, cb=cb)
```

`lookupAdd` takes **no table parameter** and passes `tOff=0`. Compare Gidney 2025's
`contigWindowAddStep`, which passes `tOff = tBase + j·2^w`. So every window `j` and every
exponent bit `k` reads the same table rows. A windowed modular multiplier must read
window-`j`-of-`g^(2^k)`; this reads row 0's family throughout. The gate *pattern* is
plausible; the *arithmetic* is not the paper's.

The name `AdHoc` was mine and is accurate: these three gadgets are my construction, not the
repo's object and not a transcription of the paper.

### D3. This is not the program I welded

Last turn I reported `ge2021_whole_circuit_weld` — our circuit **is**
`interleavedPerWindowRecycledFF`. That weld does not use `ge2021Program`. It uses a separate
gadget set `recGadgets` defined in [GE2021Composed.lean](GE2021Composed.lean)
(`windowPrepFF`, `crossWindowFFBit`, `crossWindowFF`, `windowRecyclePerBit`, plus
`scGadgets`). The two programs differ structurally:

| | `ge2021Program` (this file) | the welded circuit |
|---|---|---|
| granularity | per exponent **bit** | per **window** (paper Fig-2) |
| multiply | `ehWindowRound` (ad-hoc, D2) | repo's `ehWindowInPlaceReducedAtMul` |
| read | `scRecycledStage` (per-bit) | `scIQFTAt` + cross-window feed-forward |
| records | none — outcome discarded | `windowRecyclePerBit`, one wire per bit |
| welded? | **no** | yes, `rfl`, kernel-clean |

Per-bit is also the shape my own notes flag as the *wrong* circuit for GE2021 (the paper is
per-window). So `ge2021Program` is superseded. It should either be rebuilt on `recGadgets` or
deleted; I have not done either, because deleting a program the user asked to review is not my
call, and rebuilding it is a substantive change rather than a documentation fix.

**Net:** for GE2021, the reviewable, welded artefact is `GE2021Composed.lean`, not
`ge2021Program`. Everything below documents `ge2021Program` as it actually is.

---

## 1. The syntax — BNF

Identical language to the other program; see
[PROGRAM_GIDNEY2025.md §1](PROGRAM_GIDNEY2025.md#1-the-syntax--bnf) for the full BNF, the
lowering table, and the notes on `ite` being compile-time, truncated `sub`, and why `inv` must
be a constructor. The one clause that matters here:

```
<circ> ::= … | "controlled by qubit" <gexpr> ":" <circ>   ; ctrl — QUANTUM control
```

lowers as `toGate? body` → `Gate.ctrlBy q` → `embedU`, **or `none`**. `Gate.ctrlBy` also
cannot control a `CCX` (a 3-control gate needs an ancilla and `Gate` has none). So `ctrl` over
any body containing a Toffoli or a measurement is outside the lowering — which is D1.

---

## 2. The top-level program

```
cosetPrepFromZero(bits=bits, cm=cm, N=N, Ninv=Ninv, k=k,
                  regBase=regBase, accBase=accBase, addBase=addBase)
for t in 0 ..< off[0] do
  H(eWireY)
  controlled by qubit eWireY:
    ehWindowRound(wM=w[off[0]-1-t], W=bits, yBase=yBase, addrBase=addrBase,
                  ancBase=ancBase, q=accBase, numWin=numWin, cb=cb)
  scRecycledStage(eWire=eWireY, i=off[0]-1-t, Le=off[0], cb=cbY)
for t in 0 ..< off[1] do
  H(eWireX)
  controlled by qubit eWireX:
    ehWindowRound(wM=w[off[1]-1-t], W=bits, yBase=yBase, addrBase=addrBase,
                  ancBase=ancBase, q=accBase, numWin=numWin, cb=cb)
  scRecycledStage(eWire=eWireX, i=off[1]-1-t, Le=off[1], cb=cbX)
```

| parameter | meaning |
|---|---|
| `off[0]`, `off[1]` | widths of the two Ekerå–Håstad exponent registers (paper: `2m` and `m`) — **array parameters**, no closed form |
| `w[·]` | per-window exponent widths — array parameter |
| `eWireY`, `eWireX` | the **single recycled exponent wire** per register (this is the ~20M-qubit claim) |
| `cbY`, `cbX` | classical record bases, one slot per measured bit |
| `bits`, `cm` | multiplicand width; coset ("runway") padding width |
| `N`, `Ninv`, `k` | modulus, its inverse mod `2^bits`, and the coset offset |
| `regBase, accBase, addBase, yBase, addrBase, ancBase` | wire bases |
| `numWin` | multiplicand window count |

Bits are processed MSB-first (`off[r]-1-t`), so each stage is phased only by already-measured
higher bits. That part is right, and matches `main.tex:1013`.

---

## 3. The prep from |0…0⟩ — the one part worth keeping

You asked that nothing start from an assumed state. It does not:

```
gadget cosetPrepFromZero(bits, cm, N, Ninv, k, regBase, accBase, addBase)
  -- |0..0> -> (1/sqrt 2^cm) sum_{j<2^cm} |k + j*N>
  hadamards(base=regBase, n=cm)
  mulInPlaceConst(bits=bits, c=N, cinv=Ninv, regBase=regBase, accBase=accBase, addBase=addBase)
  addConstInto(bits=bits, c=k, accBase=regBase, addBase=addBase)

gadget mulInPlaceConst(bits, c, cinv, regBase, accBase, addBase)
  -- reg := c * reg mod 2^bits, in place (needs c odd): compute ; swap ; uncompute
  mulAccConst(bits=bits, c=c, srcBase=regBase, …)
  accYSwapG(bits=bits, aBase=regBase, aStride=1, yBase=accBase, yStride=1)
  mulAccConst(bits=bits, c=(2^(bits)-cinv) mod 2^(bits), srcBase=regBase, …)

gadget mulAccConst(bits, c, srcBase, accBase, addBase)   -- shift-and-add over the source bits
  for i in 0 ..< bits do
    ctrlAddConst(bits=bits, c=(c·2^(i)) mod 2^(bits), ctrlIdx=srcBase+i, …)
```

`H^⊗cm`, then multiply by `N`, then add `k` — an explicit **O(bits²)** circuit. The repo's
alternative, `cosetStatePrep`, uses `permGate` = a generic `Equiv.Perm.swapFactors`
decomposition of up to `2^(cm+rest) − 1` transpositions with no cost theorem anywhere. So this
gadget is a real improvement and is independent of D1–D3.

Caveat: correctness needs `N` odd (invertible mod `2^bits`) and `Ninv = N⁻¹ mod 2^bits`. That
is a precondition on the parameters, checked nowhere in the program.

---

## 4. The remaining gadgets (35 reached)

Full text in [dump_ge2021.txt](dump_ge2021.txt). Grouped by weld status, which is the
useful axis here.

### 4.1 Welded gate-for-gate against repo objects

These are shared with the Gidney 2025 program and are checked by `#guard` in
[GidneyWeld.lean](GidneyWeld.lean):

| gadget | repo object | sizes checked |
|---|---|---|
| `relocAdder` | `relocatedAdderCircuit` | n=5, n=12 |
| `cuccaroMAJ`, `cuccaroUMA` | inside `cuccaro_n_bit_adder_full` | n=6, n=13 |
| `unaryQROM` | `unaryQROMAt` | d=3, d=4 (stride 2), d=5 |
| `gidneyAddMeasured` | `gidneyAdderMeasured` | n=6, 16, 32 |
| `gidneyForward` | `gidney_adder_forward_faithful_full` | n=5, 12, 24 |
| `finalCxCascade` | `gidney_final_cx_cascade` | n=9 |
| `copyWindowTo` | repo `copyWindowTo` | w=3, w=6 |
| `cxCascade`, `accYSwapG` | `accYSwap cuccaroAdder` | n=5, bits=4 |

`gidneyForwardProp/Interior/First/Last` and `gidneyMeas*Rev` are welded transitively as parts
of `gidneyForward` / `gidneyAddMeasured`.

### 4.2 NOT welded to anything

`cosetPrepFromZero`, `hadamards`, `mulInPlaceConst`, `mulAccConst`, `ctrlAddConst`,
`cPrepMasked`, `cPrepConst`, `addConstInto`, `accYSwap`, `lookupAdd`,
`ehWindowRound`, `ehWindowPassAdHoc`, `ehWindowStepAdHoc`, `scRecycledStage`,
`scPhaseFromPrior`.

Three groups, with different reasons:

- **The prep chain** (`cosetPrepFromZero` and friends) — no repo counterpart to weld to, by
  construction; it replaces `permGate`. Unverified, but not pretending otherwise.
- **The ad-hoc multiplier** (`ehWindowRound`, `ehWindowPassAdHoc`, `ehWindowStepAdHoc`,
  `lookupAdd`) — D2. Not the paper's circuit.
- **The semi-classical read** (`scRecycledStage`, `scPhaseFromPrior`) — per-bit, superseded by
  the welded per-window `scIQFTAt` path (D3):

```
gadget scRecycledStage(eWire, i, Le, cb)
  scPhaseFromPrior(eWire=eWire, i=i, Le=Le, cb=cb)
  H(eWire)
  measure(eWire) → c[cb+i]

gadget scPhaseFromPrior(eWire, i, Le, cb)
  -- classically-controlled Rz into eWire from every ALREADY-measured higher bit
  for t in 0 ..< Le-1-i do
    if c[cb+Le-1-t]:
      Rz(eWire, -π/2^Le-1-t-i)
```

The Griffiths–Niu shape is right (bit `i` phased by every measured higher bit, gap
`(Le-1-t) - i`). What is missing versus the welded object is the per-bit **record**: the
outcome lands in `c[cb+i]` and the wire is never copied out or reset, so nothing reuses it.

---

## 5. What to attack

1. **D1 first.** `ge2021InterleavedCircuit = Com.cskip` is proved above. Any downstream claim
   phrased over that definition is vacuous. I know of none, because nothing imports it, but
   that is worth checking independently: `grep -rn "ge2021InterleavedCircuit" --include=*.lean`.
2. **D2.** Confirm `tOff=0` in `lookupAdd` by reading the dump, and decide whether the fix is
   to thread a table base through (mechanical) or to abandon `ehWindowRound` for the repo's
   multiplier (the honest fix, since D3 supersedes it anyway).
3. **`toBaseCom!`'s `.getD Com.cskip`.** This is the single silent-failure point in the whole
   pipeline, and it fired. A partial `toBaseCom?` with an explicit non-`none` obligation, or a
   `#guard`ed `isSome` check, would have made D1 a build error. It should be added.
4. **The welded artefact.** [GE2021Composed.lean](GE2021Composed.lean) is what actually holds
   up: 7 component `rfl` welds plus `ge2021_whole_circuit_weld`, falsification-tested (reusing
   window 0's body makes `rfl` fail). Its own honest limit is that two leaves —
   `windowMulUFF` and `scIQFTAt`'s bit-reversal cascade — are taken verbatim from the repo
   because our per-gate lowering emits one `Com.embedU` per gate and those are single `embedU`s
   of composite terms.
5. **No `prim` escape hatch *in this program*.** The merged `Circ` does have a `prim`
   constructor (the frozen vanilla-Shor program's three declared QPE stages need it), but
   `grep -n "prim" GidneyPrograms.lean` returns nothing: every GE2021 gadget expands to gates.
   And `prim` cannot hide anywhere silently — `basisDefined`, `reverseOk`, `cost?`, `toGate?`
   and `comReady` all REFUSE it. That claim is cheap to verify and worth verifying.
