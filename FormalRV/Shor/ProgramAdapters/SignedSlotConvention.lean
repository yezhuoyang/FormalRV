import FormalRV.Shor.ProgramAdapters.SignedCircFold

/-!
# ⚠⚠★★★★★★ THREE RAILS DISAGREE ABOUT WHETHER `.embed` SHIFTS A CLASSICAL SLOT

`Circ.embed o b` shifts qubit indices by `o`.  Whether it also shifts the CLASSICAL address — the slot
a `measure` writes and a `cif` reads — is answered three different ways in this repo:

| rail | `.cif c` address under `embed o` | source |
|---|---|---|
| `Circ.runAt` | `c` — **NOT shifted** | `GateLang.lean:885` |
| `Circ.toBaseCom` | `off + c` — **SHIFTED** | `GateLangLower.lean:82` |
| `GidneyWeld.flatC` | `d + c` — **SHIFTED** | `GidneyWeld.lean:167` |

`runAt`'s `.embed` arm changes only `off`, and `off` never reaches the classical index: `.measure q c`
writes `wr s.c (c.eval env aenv)` and `.cif c b` reads `rd s.c (c.eval env aenv)`, both offset-free,
while the QUBIT side uses `off + q.eval env aenv`.  `toBaseCom` and `flatC` shift both.

**Two of the three must be wrong about the same program** — or, more precisely, they address different
things and no theorem may silently carry a fact from one to another.

## ⚠ WHY THIS IS NOT AUTOMATICALLY A BUG

Each rail is INTERNALLY consistent.  `Circ.mz q = measure q q ⨾ cif q (X q)` uses the same expression
for wire and slot, so:

* under `runAt`, both the write and the read use the unshifted `q` — consistent;
* under `toBaseCom`, both use `off + q` — consistent.

They agree on WHICH measurement feeds which conditional; they disagree only on the NUMBER used to name
it.  So a program whose slots always equal its wires — which the frozen program is, measured 0 of 19
separating them — behaves the same on either rail internally.

**The hazard is CROSS-RAIL.**  A theorem proved on `runAt` about "slot 2" and a theorem proved on
`toBaseCom` about "wire 7" can be about the same conditional, and combining them by matching the
numbers is unsound.  §3 exhibits exactly that pair.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct

set_option autoImplicit false

/-! ## §1. `runAt` — the classical address is EMBED-INVARIANT -/

/-- **⚠★★★★★★ `runAt` READS THE UNSHIFTED SLOT.**

Under `embed 5`, the qubit frame moves to `off = 5` but the `cif` still reads slot `2`.  The equation
is `rfl`, so this is the definition, not an interpretation. -/
theorem runAt_cif_slot_is_not_shifted (env : VarEnv) (aenv : ArrEnv) (b : Circ) (s : St) :
    (Circ.embed (.lit 5) (Circ.cif (.lit 2) b)).runAt env aenv 0 s
      = (if rd s.c 2 then b.runAt env aenv 5 s else s) := rfl

/-- **⚠★★★★★ AND `runAt` WRITES THE UNSHIFTED SLOT** — the qubit read is shifted to `5 + 0`, the slot
written is `0`.  Both halves of the classical layer are embed-invariant. -/
theorem runAt_measure_slot_is_not_shifted (env : VarEnv) (aenv : ArrEnv) (s : St) :
    (Circ.embed (.lit 5) (Circ.measure (.lit 0) (.lit 0))).runAt env aenv 0 s
      = { s with c := wr s.c 0 (rd s.q 5) } := rfl

/-! ## §2. `toBaseCom` — the classical address IS SHIFTED -/

/-- **⚠★★★★★★ `toBaseCom` SHIFTS THE `cif` ADDRESS TO `off + c`.**

The same program §1 evaluates at slot `2` is lowered to a `Com.meas` at address `7`. -/
theorem toBaseCom_cif_address_is_shifted {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    (Circ.embed (.lit 5) (Circ.cif (.lit 2) Circ.skip)).toBaseCom aenv dim env 0
      = some (Com.meas 7 Com.cskip Com.cskip) := rfl

/-- **⚠★ AND WITHOUT THE EMBED IT IS `2`** — so the shift is caused by the embed, confirming the two
rails differ on this program and not for some unrelated reason. -/
theorem toBaseCom_without_embed_uses_two {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    (Circ.cif (.lit 2) Circ.skip).toBaseCom aenv dim env 0
      = some (Com.meas 2 Com.cskip Com.cskip) := rfl

/-! ## §3. ⚠★★★★★★ THE DISCRIMINATING PAIR -/

/-- **⚠★★★★★★ ONE PROGRAM, TWO CLASSICAL ADDRESSES: 2 AND 7.**

`runAt` conditions on slot `2`; `toBaseCom` emits a `Com.meas` at address `7`.  Same `Circ`, same
`env`, same `aenv`, same offset.

⇒ **numbers are NOT transferable between these rails.**  A fact about "the conditional on slot 2"
proved via `runAt` and a fact about "the measurement at wire 7" proved via `toBaseCom` can concern the
SAME conditional; matching them by index is unsound, and so is assuming a disjointness proved on one
rail holds on the other. -/
theorem the_two_rails_name_the_same_conditional_differently
    {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (s : St) :
    (Circ.embed (.lit 5) (Circ.cif (.lit 2) Circ.skip)).runAt env aenv 0 s
        = (if rd s.c 2 then s else s)
      ∧ (Circ.embed (.lit 5) (Circ.cif (.lit 2) Circ.skip)).toBaseCom aenv dim env 0
        = some (Com.meas 7 Com.cskip Com.cskip) := ⟨rfl, rfl⟩

/-- **★ THE ADDRESSES REALLY DIFFER** — 2 ≠ 7, so §3 is a disagreement and not two spellings of one
number. -/
theorem the_addresses_differ : (2 : Nat) ≠ 7 := by omega

/-! ## §4. ★ WHERE THE RAILS DO AGREE -/

/-- **★★★★★ AT OFFSET ZERO THEY COINCIDE.**

Every rail names the conditional `2` when there is no embed above it.  So the disagreement is confined
to classical operations under a NON-ZERO embed — which is the property to check before combining
results from two rails. -/
theorem the_rails_agree_without_an_embed {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (s : St) :
    (Circ.cif (.lit 2) Circ.skip).runAt env aenv 0 s = (if rd s.c 2 then s else s)
      ∧ (Circ.cif (.lit 2) Circ.skip).toBaseCom aenv dim env 0
        = some (Com.meas 2 Com.cskip Com.cskip) := ⟨rfl, rfl⟩

/-- **⚠★★★★★ AND THE FROZEN PROGRAM HAS NON-ZERO EMBEDS**, so the confinement condition is NOT
satisfied there — four of them, measured in `SignedFeedForwardOrder`.

⇒ any result about the frozen program's classical layer must state WHICH rail it is on.  This is not a
claim that an existing theorem is wrong; it is the precondition under which combining two would be. -/
theorem the_frozen_program_is_in_the_hazard_zone :
    ((embedOffsets unrolledGOnePrime).filter (fun o => eL o != 0)).length = 4 := rfl

/-! ## §5. ⚠ WHAT THIS DOES AND DOES NOT SETTLE -/

/-- **⚠★★★★★★ NOT A BUG REPORT — A TRANSFER BARRIER.**

Each rail is internally consistent: `Circ.mz` writes and reads the same expression, so on either
convention the right conditional sees the right measurement.  The frozen program never separates slot
from wire (0 of 19), so nothing inside a single rail is broken by this.

What is NOT sound is carrying a numeric classical address from one rail to another, and that is
exactly what a cross-rail weld would do.  I have NOT audited which existing theorems do so.

⇒ recorded as a hazard with a discriminating pair, not as a refutation. -/
theorem this_is_a_transfer_barrier_not_a_refutation {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    (Circ.embed (.lit 5) (Circ.cif (.lit 2) Circ.skip)).toBaseCom aenv dim env 0
        = some (Com.meas 7 Com.cskip Com.cskip)
      ∧ (Circ.cif (.lit 2) Circ.skip).toBaseCom aenv dim env 0
        = some (Com.meas 2 Com.cskip Com.cskip) := ⟨rfl, rfl⟩

#verify_clean runAt_cif_slot_is_not_shifted
#verify_clean runAt_measure_slot_is_not_shifted
#verify_clean toBaseCom_cif_address_is_shifted
#verify_clean toBaseCom_without_embed_uses_two
#verify_clean the_two_rails_name_the_same_conditional_differently
#verify_clean the_addresses_differ
#verify_clean the_rails_agree_without_an_embed
#verify_clean the_frozen_program_is_in_the_hazard_zone
#verify_clean this_is_a_transfer_barrier_not_a_refutation

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
