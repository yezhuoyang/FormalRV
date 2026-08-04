import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Verifier.ProofGate

/-!
# THE JOIN — `powerProduct`'s value meets the measured release's channel

This module exists to close a specific, named gap, and it is worth stating why that gap mattered
more than any remaining gadget proof.

## The two halves

`Unlookup/Value.lean` proves what the frozen `powerProduct` COMPUTES, at ∀ width:

    ppBody_and_step :  pp[S + 2^i] = pp[S] ∧ addr[i]

`GE2021/PhaseLayerSemantics.lean` proves what the shipped `powerProductRelease` cell DOES to a
density operator — with `hP`/`hφ` discharged for the `CZ` correction, leaving exactly one
hypothesis:

    ppRelease_cell_perfect …  (hbit : ∀ j ∈ s, g j q = (g j lo && g j hi))

Those are the same statement.  `hbit` at `q := ppBase+S+2^i`, `lo := ppBase+S`, `hi := addrBase+i`
IS `ppBody_and_step`.  Until this module they were two theorems in two files with nothing between
them, and the connection existed only in prose that I had written myself.

## Why this join and not another loop theorem

An audit of this development found that the Gidney-2025 semantic results are a collection of
gadget-level theorems with no composition above them, and — decisively — that **no theorem anywhere
in the repository relates `Circ.denote` to `Circ.toBaseCom`.**  The arithmetic column lives on
`denote`; any top-level statement must live on `c_eval`/`toBaseCom`.  The one syntax→density bridge
runs through `Circ.toGate?`, which is `none` on `H`, `Rz`, `measure`, `cif` and `call` — so every
MEASURED gadget is permanently outside it.

⇒ A value theorem for another loop would have had nowhere to go.  This join is on the density rail,
and the column above it is already built: `ppRelease_cell_channel_unconditional` → `..._layer_..` →
`..._sweep_..` → `..._full_channel`, all closed on LAYOUT hypotheses only.  This is the one place in
the tree where a value theorem and a finished channel column are one lemma apart.

⚠ **What this does NOT buy.**  One cell of one gadget.  Composing cells is a separate problem,
because each `measBitUncompute` rewrites the very family the next cell's `hbit` is about.  And the
levels above `gLoop*` remain empty.  See §3.
-/

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue
open FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics (ppRelease_cell_perfect)

set_option autoImplicit false

/-! ## §1. `hbit`, DISCHARGED ON THE SHIPPED GADGET

The release's state hypothesis, proved rather than assumed, for every family of basis states
obtained by running the frozen `powerProduct` on a clean register.

★ The type mismatch that kept the two halves apart is here: `ppBody_and_step`'s right-hand factor is
`f j (addrBase + i)` — the PRE-state address bit — while `hbit` needs `g j (addrBase + i)`, the
POST-state one.  `ppBody_preserves_address` is exactly the bridge, and it is why the frame half of
the value theorem was worth proving separately. -/

theorem ppBody_hbit {ι : Type} (env : VarEnv) (k addrBase ppBase i S : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase) (hi : i < k) (hSlt : S < 2 ^ i)
    (s : Finset ι) (f : ι → Nat → Bool)
    (hclean : ∀ j ∈ s, ∀ T, T < 2 ^ k → f j (ppBase + T) = false)
    (g : ι → Nat → Bool)
    (hg : ∀ j, g j = Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) (f j)) :
    ∀ j ∈ s, g j (ppBase + S + 2 ^ i)
      = (g j (ppBase + S) && g j (addrBase + i)) := by
  intro j hj
  have hstep := ppBody_and_step env k addrBase ppBase hk hdisj (f j) (hclean j hj) i S hi hSlt
  have hframe := ppBody_preserves_address env k addrBase ppBase (f j) hdisj i hi
  rw [hg j, show ppBase + S + 2 ^ i = ppBase + (S + 2 ^ i) by omega, hstep, hframe]

/-! ## §2. ★★★★★ THE JOIN

Every hypothesis of the coherence theorem is now discharged except pure layout: the three wires must
lie on the register, and the register must start clean. -/

open Matrix in
/-- **★★★★★ A SHIPPED `powerProductRelease` CELL IS A PERFECT COHERENT UNCOMPUTE.**

Over an ARBITRARY superposition of basis states produced by the frozen `powerProduct`, the release
cell clears its wire and preserves every coefficient — no state hypothesis remains, only layout.

★ Every input to this proof is a theorem about the SHIPPED objects: `ppBody` is `rfl`-anchored to
`gidneyGadgets.find "powerProduct"` by `ppBody_is_library` (`Unlookup/Bodies.lean:87`), and the
release cell is anchored by `ppRelease_is_a_measStep_sweep`. -/
theorem ppRelease_cell_perfect_at_lookup {ι : Type}
    (env : VarEnv) (dim k addrBase ppBase i S : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase) (hi : i < k) (hSlt : S < 2 ^ i)
    (hqd : ppBase + S + 2 ^ i < dim) (hlod : ppBase + S < dim) (hhid : addrBase + i < dim)
    (s : Finset ι) (α : ι → ℂ) (f : ι → Nat → Bool)
    (hclean : ∀ j ∈ s, ∀ T, T < 2 ^ k → f j (ppBase + T) = false)
    (g : ι → Nat → Bool)
    (hg : ∀ j, g j = Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) (f j)) :
    c_eval (measBitUncompute dim (ppBase + S + 2 ^ i)
        (BaseUCom.CZ (ppBase + S) (addrBase + i)))
        ((∑ j ∈ s, α j • f_to_vec dim (g j))
          * (∑ j ∈ s, α j • f_to_vec dim (g j))ᴴ)
      = (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))
          * (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))ᴴ := by
  have hpow : (0 : Nat) < 2 ^ i := pow_pos (by omega) i
  exact ppRelease_cell_perfect dim (ppBase + S + 2 ^ i) (ppBase + S) (addrBase + i)
    hqd hlod hhid (by omega) (by omega) (by omega) s α g
    (ppBody_hbit env k addrBase ppBase i S hk hdisj hi hSlt s f hclean g hg)

/-! ## §3. ⚠ NOT VACUOUS — AND THE CONTROL THAT MATTERS

`#verify_clean` cannot see vacuity, and for a `Finset`-indexed statement the cheapest way to be
vacuous is an EMPTY index set: at `s = ∅` both sides of §2 collapse to `0` and the theorem says
nothing at all.  This file has to rule that out, so the witness below uses a NONEMPTY `s` and is
produced by APPLYING §2 rather than by asserting it. -/

open Matrix in
/-- ⚠★★ THE CONTROL.  At `s = ∅` the statement is content-free — both sides are `0`.  This is what
the witness below has to avoid, and what a careless instantiation would have shipped. -/
theorem empty_index_is_content_free (dim : Nat) :
    ((∑ _j ∈ (∅ : Finset Unit), (1 : ℂ) • f_to_vec dim (fun _ => false))
      * (∑ _j ∈ (∅ : Finset Unit), (1 : ℂ) • f_to_vec dim (fun _ => false))ᴴ) = 0 := by
  simp

/-- The witness family: one basis state, the `Unlookup/Value.lean` harness layout at `k = 3`,
address `5 = {bit0, bit2}`. -/
noncomputable def wG : Unit → Nat → Bool :=
  fun _ => Circ.applyNat [] (ppBody (.lit 3) (.lit 0) (.lit 16)) (probeIn 5)

open Matrix in
/-- ⚠★★★ **NOT VACUOUS.**  §2 applied at a NONEMPTY index set — so its ten hypotheses are proved
jointly satisfiable, not asserted to be. -/
theorem ppRelease_join_witness :
    c_eval (measBitUncompute 32 (16 + 1 + 2 ^ 1) (BaseUCom.CZ (16 + 1) (0 + 1)))
        ((∑ j ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 32 (wG j))
          * (∑ j ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 32 (wG j))ᴴ)
      = (∑ j ∈ ({()} : Finset Unit), (1 : ℂ) • f_to_vec 32 (update (wG j) (16 + 1 + 2 ^ 1) false))
          * (∑ j ∈ ({()} : Finset Unit),
              (1 : ℂ) • f_to_vec 32 (update (wG j) (16 + 1 + 2 ^ 1) false))ᴴ :=
  ppRelease_cell_perfect_at_lookup [] 32 3 0 16 1 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) {()} (fun _ => 1) (fun _ => probeIn 5)
    (fun _ _ T => by simp [probeIn]) wG (fun _ => rfl)

-- ⚠★★ …and at that witness `hbit` is a GENUINE constraint, not `true = true`: the released wire
-- holds `false`, the low wire holds `true`, the address bit holds `false` — so the AND really fires
-- and the equation would break if either operand were misread.
#guard probeOut 3 5 (16 + 1 + 2) == false
#guard probeOut 3 5 (16 + 1) == true
#guard probeIn 5 1 == false

/-! ## §4. WHAT REMAINS ABOVE THIS

Stated plainly, because the surrounding development has a documented history of reading a closed
lemma as a closed column.

* **One cell only.**  §2 is a single release cell.  Composing the sweep is a genuinely different
  problem: each `measBitUncompute` REWRITES the family that the next cell's `hbit` is about, so the
  induction carries a moving target.  `ppRelease_sweep_channel` and the deferral capstones are
  structured for it, but nobody has attempted it.
* **The `denote`/`toBaseCom` split is untouched.**  No theorem relates the two rails.  This module
  lives on the density rail; the loop arithmetic lives on `denote`; nothing bridges them.
* **Levels above the stage loops are empty.**  No theorem states what `gShor`, `gApproxModexp` or
  `gOnePrime` computes.  This join does not change that. -/

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin.ppBody_hbit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin.ppRelease_cell_perfect_at_lookup
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin.empty_index_is_content_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupReleaseJoin.ppRelease_join_witness
