# COMPILING AN ARBITRARY PPM TO MERGE / SPLIT — the pipeline, and what is actually implemented

The reference abstraction:

```
PPM(P) ↦ route ancilla → merge for d_m rounds → decode parity → split → update frame
```

with the invariant that **the product of the designated merged-code checks, modulo stabilizers and
the known ancilla eigenvalue, is exactly the requested signed logical Pauli `P`.**

This file maps that onto `QParamQEC/Lower.lean` stage by stage and says, per stage, whether it is
IMPLEMENTED, MODELLED (present but approximated) or ABSENT. Every claim here is measured; the
measurement is named beside it.

---

## 0. What the compiler emits for one PPM

`Lower.measBlock` — the whole of it:

```
alloc anc[lo,hi)                                        -- the routing/ancilla region
merged3 T0 = merge Z[Q[0][0]] X[Q[1][0]] Z[Q[a][0]] with anc[lo,hi)
extract T0[0][0] rounds=3 -> c[base, base+3*checks)     -- d_m rounds of merged syndrome
decode rounds=3 c[base, base+3*checks)                  -- the space-time decode
Z[Q[0][0]] X[Q[1][0]] Z[Q[a][0]] = split T0             -- restore the boundaries
```

Five of the six boxed stages appear as syntax. The sixth — **update frame** — does not; see §5.

---

## 1. Stage-by-stage status

| stage | status | evidence |
|---|---|---|
| route ancilla | **ABSENT BY RULING** | `request`/`release` deleted 2026-08-24; the router is the system VM's problem. ⚠ `ResourceKernel.canMerge` demands `grant.isSome`, so an emitted program is one the reference monitor REFUSES at the merge. Recorded, not hidden. |
| ancilla region | **IMPLEMENTED** | `alloc anc[lo,hi)`, addresses assigned by `AncBand`; the corpus convention (`12_loop_seam.qec`) is never-reuse, so trip `i` gets its own band. |
| merge | **IMPLEMENTED for `I/X/Z`** | one `mergeOp` per PPM, mixed axes allowed — §3 of the spec says ordinary weight-4 checks suffice. **246 mixed-axis merges** in the emitted corpus. |
| merge with `Y` | **REFUSED** | see §3. |
| `d_m` rounds | **MODELLED** | `extract … rounds=d` with `d` the code distance — the spec's `d_m ≈ d`. Not independently tunable. |
| decode | **NODE ONLY** | `decode rounds=d c[lo,hi)` names the syndrome band. No decoder, no correctness claim — deliberately: `Kernel/DecodeColumn.lean` models the decoder as a RESOURCE with bandwidth and latency, not as an algorithm. |
| split | **IMPLEMENTED, SYMMETRIC** | `Z[…] X[…] = split T0` names the block and what it yields, and `SurfaceFill` takes the yielded operators from the very `LTarget` the merge was built from — so "a split yields what was merged" is a fact about the walk. |
| update frame | **ABSENT, COUNTED** | §5. |

---

## 2. The check-product invariant is NOT verified

The spec's key invariant is `∏ g_ℓ ≡ P̄ · Q̄_A (mod S)`. What the reader actually checks at a merge:

* `obMergedN` — the merged block's declared `n` equals `Σ CSSCode.n` over the operands (*a merge
  preserves data*);
* `obExtract` — the syndrome band is exactly `rounds × Σ checkCount` wide;
* `obCovered` — the `with anc[…)` band is covered by a live `alloc`;
* `obAddr` — every operand is a declared register, in range.

★ **AND AS OF 2026-08-25 THE OPERAND CODES ARE WRITTEN DOWN.**  `File.lean` §0c gives a `.qec` a
`stab` / `logX[j]` / `logZ[j]` block, and `resolveRegs` REQUIRES one of every register-backing type.
So the merge's *inputs* now state their stabilizer group and logical basis in the artifact, checked
against the construction by `declMatchesCode`.

⚠⚠ **THE MERGED TYPE STILL DOES NOT.**  `mergedSurface`, `bridged`, `merged2/3/4`, `mergedLP39` are
named by a `merge` and never back a register, and NOTHING in this repository constructs their group
— so they are EXEMPT from the requirement, deliberately.  Writing one down would be invention.
That exemption is exactly the size of the gap below: the seam stabilizers `g_ℓ` are the missing
construction, and once §7.1 wires `MixedMergeCSS` in, the merged type gets a group like any other
and the exemption should be REMOVED.

**None of these is the check-product identity.** They are arithmetic well-formedness. Nothing in
the `.qec` rail constructs the seam stabilizers `g_ℓ` or multiplies them.

★ The repo DOES have that machinery, on a different rail:

| module | what it establishes |
|---|---|
| `QEC/LatticeSurgery/MixedMergeCSS.lean` | a code-generic mixed-axis merge by per-block CSS duality |
| `QEC/LatticeSurgery/FaithfulMixedMerge.lean` | `H₁ ; Z-merge ; H₁` welds into ONE diagram measuring `X̄₁Z̄₂`, color-faithful, **no twist** |
| `QEC/Gidney21/YByEdgeTracking.lean` | a single logical `Y` with **no twist and no `|Y⟩`**, by tracking a Clifford (Litinski–von Oppen edge tracking) |

⚠⚠ **`QParamQEC/Lower.lean` CONNECTS TO NONE OF THEM.** That is the single largest gap between this
pipeline and the spec, and it is a wiring gap rather than a missing idea.

---

## 3. `Y` — refused, and why that is the honest answer

`Y = iXZ`, so a `Y_j` needs simultaneous access to patch `j`'s logical `X` and logical `Z`
representatives. The spec gives two routes:

* **twist** (§4) — the `X`- and `Z`-seam sections meet at a twist defect; costs a weight-5
  stabilizer and a twist-aware schedule and decoder;
* **twist-free** (§5) — `P = s·i^k X[u] Z[v]`; measure `X[u]X_A` then `Z[v]X_A` against a `|0⟩`
  ancilla, then `Z_A`; report `m = m_x ⊕ m_z ⊕ c ⊕ s_bit` with `c` fixed by `k mod 4`; for odd `k`
  enlarge by a reusable `|Y⟩` ancilla `B`, since `Y_B ⊗ P` has an even `Y`-count and
  `Y_B|Y⟩_B = |Y⟩_B`.

`QParamQEC` implements **neither**, so `lowerMeasP` now REFUSES a target containing `Y`.

★ **MEASURED: the corpus contains ZERO `Y` factors**, so this refuses nothing that compiled before —
it closes a hole rather than reporting one. Pinned both directions: a `Z⊗Y` product is refused, and
a mixed `X⊗Z` product is still accepted.

⚠ Before the refusal, a `Y` factor would have been emitted as an ordinary one-interval merge whose
seam product is **not** the requested operator, with nothing downstream to say so.

---

## 4. The SIGN `s` is inexpressible

`P = s ⊗ P_j` with `s ∈ {±1}`, and the spec's phase rule makes `s_bit` a term of the reported
parity. `LFactor` is `⟨patch, logical, kind⟩` — **there is no sign field anywhere in `LTarget`.**

So `−P` cannot be written, and the `±` correction the twist convention and Clifford frame
determine has nowhere to live. Every merge this compiler emits is implicitly `s = +1`.

---

## 5. The frame update is dropped, and counted

The spec requires the decoder to output **both** the parity bit and a Pauli-frame update. The
lowering erases `frameP`/`frameC` to `.skip` and counts them in `Drops` — 949 frame updates in the
first half of the corpus, 2,184 in the second. Counted is not the same as carried: a consumer of
these artifacts gets the parity structure and no frame.

⚠ Related: `outcomes` — a merge's parity bit has no destination in `QECStmt`. `Drops.outcomeSlot`
counts one per measurement.

---

## 6. Fault-tolerance requirements, against what is modelled

| requirement | status |
|---|---|
| ancilla region wide enough that no short logical error crosses | **NOT MODELLED** — `alloc` states a band width; nothing relates it to `d`. |
| merged checks repeated `d_m ≈ d` rounds | **MODELLED** — `rounds = d`. |
| decoder processes the whole merge–split history | **NOT MODELLED** — `decode` is a resource node. |
| decoder outputs parity **and** frame update | **parity has no slot; frame is dropped** (§5). |
| two commuting PPMs may still conflict geometrically | **UNCHECKABLE HERE** — routing was removed (§1), so there are no regions left to conflict. |

---

## 7. What to do next, in order

1. **Wire `MixedMergeCSS` / `FaithfulMixedMerge` into `Lower.measBlock`** so a merge carries its
   seam checks and the check-product invariant becomes statable. This is the gap in §2 and
   everything else is downstream of it.
2. **Give `LTarget` a sign** (§4) — without it no phase rule can be written, so the twist-free
   `Y` route cannot be implemented even in principle.
3. **`Y` via `YByEdgeTracking`** (§3), replacing the refusal.
4. **A destination for the parity bit**, then the frame update (§5).

⚠ `ancPatch0` — the ancilla's logical operator appears in every emitted merge target as
`Z[Q[ancPatch0][0]]`, which is the spec's `Q̄_A` and belongs there. But `ancPatch0` is a FREE
IDENTIFIER with no real index, so two operands ground to the same patch and `obMergedN` reports
*"declared n = 18 but its operands hold 9"*. That is the one defect currently keeping emitted
artifacts from parsing, and it is an ancilla-indexing bug, not a printer bug.
