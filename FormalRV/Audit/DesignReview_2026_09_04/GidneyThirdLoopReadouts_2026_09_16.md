# The third loop's two readouts (2026-09-16)

**Parent refinement, 2026-09-17:** the enclosing loop also defers its post-swap X-readout
masks. Its conditional contract must retain those masks in addition to the step wrap
records. See [the complete record-set note](GidneyThirdLoopConditionalRecordSet_2026_09_17.md).
The user's conditional-ensures route remains authorized.

Scope: `gLoop3Step` in `FormalRV/Audit/Gidney2025/Gidney2025.prog`, the first unit above the second
loop that option A needs as a coherent, spectator-scoped row (its callers `gLoop3` and `gOnePrime`
are `∀α` rows).  This note records what stops that row today, which part is a transcription defect
with a zero-cost repair, and which part is a paper-faithful pattern the assertion language cannot
state. The user has since authorized conditional ensures, as recorded below.

## The body and its two readouts

```
cxCascade(w3, 3, dlogBase+3*(j*w3)+1, 1, addrBase+w3)      -- x_j into the address, high half
cxCascade(w3, 3, resBase+3*(k*w3)+1, 1, addrBase)          -- y_k into the address, low half
lookupPP(2*w3, ell+1, addrBase, ppBase, helpBase, 3, tOff, cb)   -- rail 0 ^= T(addr')
gidneyModAddSub(ell, cb + 2^(2*w3) - 2*w3 - 1) @ shift(helpBase) -- rail 1 += rail 0
mxDescending(ell+1, helpBase, 3, cb + 2^(2*w3) - 2*w3 - 1 + ell)   -- readout (a): rail 0
gidneyModAddBackRec(ell, modulus, rslot - …, cb + …) @ shift(helpBase) -- readout (b): the flag
cxCascade(… resBase …) ; cxCascade(… dlogBase …)            -- the address uncomputed
```

* **Readout (a).**  Rail 0 holds the looked-up word `T = lookupVal(2*w3, ell+1, tOff, addr')`,
  `addr' = bitXor(2*w3, addr, y + 2^w3*x)`.  The X-basis readout leaves the sign
  `(-1)^popcount(mr ∧ T(addr'))` on the branch and the outcome `mr` in a record band that NOTHING
  reads again (`gUnloop3`'s vents key on their own readouts, `ventCorrectAt` on the swap
  readouts).  Over a superposition of `x, y` the sign is relative, and it is a function of the
  exponent, so it reaches the QFT.
* **Readout (b).**  `gidneyModAddBackRec` copies bit `ell` of rail 1 (the sign of `b + T`, i.e.
  whether the modular subtraction wrapped) into the flag, adds `modulus` back under it, then
  H-measures the flag into `rslot = recBase + (j-2)*W3b + k`.  The branch gets
  `(-1)^(m · flag(data))`; the mirrored reverse step READS that slot (`when c[cb + rOff]: X(flag)`),
  XORs it into its own flag readout and vents the combination with its comparison block — the
  paper's `phase_wrap` (`detailed_example_code.py:305`).

## (a) is the first loop's defect again — a transcription omission

The paper's `loop3` pushes the lookups' uncompute info (`py:194/202`); `unloop3` pops it
(`py:305`) and vents it (`py:326`).  The transcriber dropped that contributor deliberately, twice
(the notes above `gadget gUnloop3HalfB` and at `define cliffU3`): clause (1b) of the language
lets a `when c[k]` read only a slot its own unit measured, so a vent keyed by `gLoop3Step`'s band
is unstatable inside `gUnloop3`.  As transcribed the sign is never corrected — the same class of
defect repair A fixed in `gLoop1` on 2026-09-15 (vent inside the unit that owns the record).

**Repair A2 (zero Toffolis, no new table, no extent change).**  Inline `lookupPP`'s three parts in
`gLoop3Step` and keep the product tree alive across the readout:

```
powerProduct(2*w3, addrBase, ppBase) @ id()
for 0 ≤ S < 2^(2*w3): for 0 ≤ jOut < ell+1:
  if (Tanf[tOff + S] >> jOut) % 2 = 1: CX(ppBase+S, helpBase + 3*jOut)
gidneyModAddSub(ell, cb) @ shift(helpBase)
mxDescending(ell+1, helpBase, 3, cb + ell) @ id()
for 0 ≤ b < ell+1:
  when c[cb + ell + b]:
    for 0 ≤ S < 2^(2*w3):
      if (Tanf[tOff + S] >> b) % 2 = 1: Z(ppBase+S)
powerProductRelease(2*w3, addrBase, ppBase, cb + 2*ell + 1) @ id()
```

Wire `ppBase + S` holds the product of the address bits selected by `S`, as defined by
`ppSpec` and proved by `Semantic.PowerProduct.ppUpto`. Several product wires can be set.
The parity of the selected `Tanf` coefficients is the ANF lookup bit, so the `Z`s apply
`(-1)^popcount(mr ∧ T(addr'))` and cancel the readout's sign branch by branch — `gLoop1`'s vent,
proved there
(`HoareLoop1Contract`). The local record bands must follow the new measurement order:
subtraction at `cb`, readout at `cb+ell`, release at `cb+2*ell+1`. Their total extent,
the add-back base and persistent `rslot` stay unchanged. Toffolis: identical;
`cliffL3Step` gains the `Z` count, priced as `cliffL1` prices its
`Z`s.  ⚠ NOT APPLIED YET: `HoareLoop3Step.source_shape` pins the eight-call body and
`Resource/Loop3` prices it; applying the repair together with the coherent row avoids proving the
basis row twice.  It is recorded in the gap map as an open transcription defect.

**Checker preflight, 2026-09-17:** the original recipe retained the old local band positions
after moving the release. The actual `parseChecked` rejects that candidate: its first origin
is `cb+2^(2*w3)-2*w3-1`, rather than `cb`. The retimed recipe above passes both the checked
program parser and the spec parser. This corrects the design plan, not a paper bug. It is
still a text-only candidate: no A2 circuit edit, new resource proof or coherent step proof
has been installed. Evidence and exact band boundaries are in
[the A2 record-order note](GidneyThirdLoopA2RecordOrder_2026_09_17.md).

## (b) is paper-faithful and UNSTATABLE in the assertion language

After readout (b) the post-state is `½ Σ_m ρ_m ⊗ |m⟩⟨m|_rslot` with
`ρ_m = |Σ α(…) (-1)^(m·flag(data)) |…⟩⟩⟨·|`: a MIXTURE keyed by a record that stays live until the
reverse step reads it.  `postHolds` routes a non-writer `ensures` to `satisfiesKetStab`, which
compares the post-state, after forgetting the unnamed wires, to ONE pure projector; `Block` does
not look at the `outcomes` clause at all.  No assertion of the language denotes a mixture, so no
`∀α` row for `gLoop3Step` — or for `gLoop3`, whose band `recBase, recBase+(W3a-2)*W3b)` holds one
such bit per step — can be true, whatever repair (a) receives.  `gLoop1` escaped this because its
readouts are vented inside the unit; `gLoop4Step` and `gUnloop3Step` vent their own flag readouts
with a comparison block (contributor (b), the comparison-operand cube exists at their step);
`gLoop3Step` does not, because the paper defers that vent to the reverse step and the forward
table region has one cube per step (the subtract operand only).

⚠ The reverse step's XOR vent assumes the forward flag and the reverse comparison agree branch by
branch.  The reverse rows are basis rows (phase-blind), so that has never been checked by proof.

## The options

**User decision, 2026-09-16:** option 2 is authorized: extend QParamSpec with conditional
`ensures`, preserving the paper's circuit. Implement after the fourth-loop coherent step.
This removes the decision blocker; it does not prove the forward or reverse rows. Repair A2
remains unapplied, and `.qppm` remains the other agent's responsibility.

1. **Circuit repair.**  Uncompute the flag inside `gLoop3Step`: after the add-back, add the constant
   `2^(ell+1) - modulus` to rail 1, compare it against rail 0 (still `T` if readout (a) is moved
   after the add-back), subtract the constant back, then read rail 0 out and vent as in A2.  About
   `3*ell` Toffolis more per step (2–20 % of `toffLk(2*w3) + 2*ell`), new record slots, so every `c:`
   extent above the step and `gUnloop3Round`'s `ventCorrectAt` arithmetic move; the reverse step
   drops `when c[cb + rOff]` and `rOff`; `toffL3Step`, `Resource/Loop3`, `OnePrime`, `Program` and
   the witness cliffs move.  Everything becomes statable, but the audited circuit and its counts
   are no longer the paper's.
2. **Language extension: a conditional `ensures`.**  A row `∀ m < 2^k . ∀α .` with a clause
   `given c[lo, hi) = m` is read as: `Pr[c[lo, hi) = m] = p_m` (the `outcomes` clause) AND the
   post-state CONDITIONED on `c[lo, hi) = m`, after forgetting the unnamed wires, is the `ensures`
   ket — i.e. `ρ' = Σ_m p_m |ket_m⟩⟨ket_m|` exactly, the ket naming the band with value `m`.
   Meaning: a new `RowAt` that is `BlockAt` when the clause is absent (`Block` and every existing
   theorem untouched; no existing coherent-lane row has a live `outcomes` clause — the seven that
   do are basis rows).  Parser: one clause.  Consumers: a coherent parent applies a callee's `∀α`
   rows to each branch (the branch's sign is part of its amplitude), and a `given` parent's own
   conditioning selects a branch of the mixture (projector algebra).  The forward rows become
   `given` rows over their record bands; the reverse rows are `∀ m` rows with the forward record
   NAMED in `assumes` (`|m⟩_q[slot]`, like `ventCorrectAt`'s `mr`) and a pure `ensures` after the
   XOR vent; `gOnePrime` composes by linearity and forgets the bands.  Paper-faithful; the
   `.qppm` compiler (another agent's) must tolerate the clause.  Cost: one framework increment,
   then the third loop's rows.
3. **Leave the third loop's coherent rows unwritten.**  `gOnePrime`, `gPrimes`, `gApproxModexp`
   stay open; the second loop's chain and the leaves stand.

**Authorized route: 2.** The spec language will state the paper's deferred-fixup technique.
Meanwhile the
callee rows every option needs go ahead: `cxCascade`, `lookupPP`, `accYSwapG`, `gidneyCompare`,
`maskedPhaseFlips`, `ventCorrectAt` as spectator-scoped `∀α` rows (a full-register `|z⟩_q[0, dim)`
factor followed by the named bands — the writer fold `writeBits` lets later factors override, so
strided bands need no slice arithmetic), and `gidneyAddNoCarry`/`gidneyModAddSub` as coherent
leaves at their placement.

## Design-note correction (2026-09-16)

The earlier A2 explanation incorrectly called the product register one-hot. The actual
`ppUpto`/`ppSpec` state stores every selected-bit monomial, including the constant monomial.
The written A2 gate sequence already applies the ANF coefficient-controlled Z gates over
all `S`, which is the correct parity calculation (`HoareLoop1Coherent.prod_sign`). Only this
explanation was corrected; no A2 source repair has been applied. This was a design-note error,
not a newly established paper or circuit defect.


## Canonical A2 repair installed and freshly rebound, 2026-09-18

The checked A2 transcription repair is now installed with its source resource,
lowering, conditional step and basis-parent consumption proofs. The installer
preserved all 39 replaced dirty files and installed
111 checked source paths without touching `.qppm`.
The maintained source-refresh build then passed 4877 jobs with
6337 clean, 696 dependency and
138 use gates, zero missing gates and unchanged hashes for
all 1467 aggregate inputs and all three build metadata files.

The fresh implementation census ran immediately before installation against
these exact repaired-source inputs. Their complete identity was rechecked after
installation and refresh; this does not claim a second census run. Evidence:
`tmp/a2-install/canonical-installation/validation.json` and its linked census.

The coherent third-loop parent, canonical coherent readout migration, complete
recursive callee use and final paper outcomes remain open. The exact totally
closed spec count is still uncertified; zero of the three full paper proofs are
complete. This records an installed repair, not a new full-paper checkpoint.
