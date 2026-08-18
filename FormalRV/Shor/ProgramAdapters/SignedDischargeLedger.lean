import FormalRV.Shor.ProgramAdapters.SignedPhaseOnlyEntry

/-!
# ★★★★★★ THE DISCHARGE LEDGER — which gadgets are closed, against which FIXED spec, on which rail

## What makes this a ledger and not a list

Each entry below is a THEOREM whose statement names the gadget's fixed specification and whose proof
is the existing discharge, applied.  An entry cannot be added without the reference typechecking, so
the ledger cannot drift from the proofs the way a table of names would.

The specifications are the repo's, unchanged.  Nothing here restates or adjusts one; every `spec`
mentioned is used exactly as its owning module fixes it.

## ⚠ THE RAIL IS PART OF THE OBLIGATION

A specification is only as strong as the semantics it is stated on, and this layer has four:

* `Gate.applyNat`  — reversible basis action.  Sound for SIGN-FREE gadgets only.
* `Circ.denote`    — the frozen program's own rail, value component.
* `EGate.applyNat` — Boolean semantics with `mz` an unconditional reset; the density justification is
  CONDITIONAL (`handn₁`/`handn₂`, `Shor/MeasuredAdderCarryPhys.lean:190`).
* `c_eval`         — the density channel.  The only one that sees phase.

⚠ `Circ.applyNat` sends `.measure`/`.cif` to the IDENTITY (`GateLang.lean:243-244`), so a spec stated
on it for a MEASURED gadget is vacuous.  Every entry below records its rail for exactly this reason,
and §3 states the trap as a theorem so it cannot be forgotten.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics
open Matrix

set_option autoImplicit false

/-! ## §1. THE SIGN-FREE CLASS — `Gate.applyNat`, sound here because there is no measurement -/

/-- **`gidneyFirst`** — discharged against the verified ripple-carry first cell. -/
theorem discharge_gidneyFirst (f : Nat → Bool) :
    (envD.find "gidneyFirst").map (·.body) = some gidneyFirstL
      ∧ Gate.applyNat gidneyFirstGate f = gidney_first_bit_post_state f :=
  ⟨(gidneyFirst_frozen_to_spec f).1, (gidneyFirst_frozen_to_spec f).2.2.2⟩

/-- **`gidneyInterior`** — discharged against the verified interior cell. -/
theorem discharge_gidneyInterior (i : Nat) (f : Nat → Bool) :
    (envD.find "gidneyInterior").map (·.body) = some gidneyInteriorL
      ∧ Gate.applyNat (gidneyInteriorGate i) f = gidney_bit_step_faithful_post_state i f :=
  ⟨(gidneyInterior_frozen_to_spec i f).1, (gidneyInterior_frozen_to_spec i f).2.2.2⟩

/-- **`gidneyLast`** — discharged against the verified last cell.  ⚠ Its ARITHMETIC reading needs
`1 ≤ i`; see §3. -/
theorem discharge_gidneyLast (i : Nat) (f : Nat → Bool) :
    (envD.find "gidneyLast").map (·.body) = some gidneyLastL
      ∧ Gate.applyNat (gidneyLastGate i) f = gidney_last_bit_post_state i f :=
  ⟨(gidneyLast_frozen_to_spec i f).1, (gidneyLast_frozen_to_spec i f).2.2.2⟩

/-- **`cxCascade`** — discharged against its closed-form spec, and CIRCUIT-LINKED (the certificate
carries `realizes`, so the map is the frozen body's own action). -/
theorem discharge_cxCascade (n cStride cBase tStride tBase : Nat) (f g : Nat → Bool) :
    (cxCascadeCert n cStride cBase tStride tBase).Rel f g
      ↔ g = cxCascadeSpec n cStride cBase tStride tBase f :=
  cxCascadeCert_rel n cStride cBase tStride tBase f g

/-! ## §2. THE MEASURED CLASS — `c_eval`, the only rail that sees the phase -/

/-- **`powerProductRelease`** (cell) — discharged on the DENSITY rail, on a superposition, with the
vent obligation supplied by the power-product recurrence.

⚠ SCOPE: one cell at fixed `(i, S)`; the fold over `forRangeDown i, forRange S` is
`SweepDeferral.shipped_sweep_defers`'s job and is not re-done here. -/
theorem discharge_powerProductRelease_cell
    {ι : Type*} (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hq : ppBase + S + 2 ^ i < dim)
    (hab : ppBase + S ≠ addrBase + i) (hbc : addrBase + i ≠ ppBase + S + 2 ^ i)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hg : ∀ j ∈ s, ppReached k ppBase addrBase (g j)) :
    BaseCom.c_eval (FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute dim
        (ppBase + S + 2 ^ i) (BaseUCom.CZ (ppBase + S) (addrBase + i)))
        ((∑ j ∈ s, α j • f_to_vec dim (g j)) * (∑ j ∈ s, α j • f_to_vec dim (g j))ᴴ)
      = (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))
          * (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))ᴴ :=
  ppReleaseCell_perfect_via_library dim k ppBase addrBase S i hi hS hSk ha hb hq hab hbc s α g hg

/-- **`mxDescending`** — realized on every outcome branch, operator derived from its own lowering.
⚠ VALUE rail only: it is `releaseOnly`, so it is provably NOT phase-clean and its vent belongs to its
caller (`mxDescending_sign_fires_on_a_set_wire`). -/
theorem discharge_mxDescending (dim W base stride : Nat)
    (hj : ∀ k, mxWire W base stride k < dim) (bs : Nat → Bool) :
    RealizedBranch dim (mxEnv W base stride)
      (Circ.forRange "k" (.lit 0) (.var "W") (releaseCellE mxExpr))
      ((List.range (W - 0)).foldl
        (fun a k => releaseOp dim (mxWire W base stride k) (bs k) * a) (1 : Square dim))
      ((List.range (W - 0)).foldl (fun t _ => t * relAmp) 1)
      ((List.range (W - 0)).foldl
        (fun a k => a.comp (releaseMap (mxWire W base stride k) (bs k))) SMap.id) :=
  mxDescending_realized dim W base stride hj bs

/-! ## §3. THE PHASE CLASS — a ROLE, not a certificate -/

/-- **`maskedPhaseFlips`** — discharged as the CORRECTION slot of a measured uncompute, which is the
only role its sign permits. -/
theorem discharge_maskedPhaseFlips (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    ∀ f, uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
      = (if (f a && f b) then (-1 : ℂ) else 1) • f_to_vec dim f :=
  phaseOnly_entry_point dim a b ha hb hab

/-! ## §4. ⚠ THE TWO TRAPS, AS THEOREMS -/

/-- **⚠★★★★★ A SPEC ON `Circ.applyNat` IS VACUOUS FOR A MEASURED GADGET.**

`Circ.applyNat` sends `.measure` to the identity, so "the gadget acts as `f`" is trivially true of a
bare measurement and says nothing.  Every §2 entry is therefore on `c_eval` or `RealizedBranch`, never
on `Circ.applyNat` — and this theorem is why. -/
theorem applyNat_is_blind_to_measurement (env : VarEnv) (q : GExpr) (f : Nat → Bool) :
    Circ.applyNat env (Circ.measure q q) f = f := rfl

/-- **⚠★★★★★ AND `gidneyLast`'s ARITHMETIC READING NEEDS `1 ≤ i`.**

At `i = 0`, `3*(i-1)+2` truncates to `3i+2` and the incoming-carry `CX` self-collides, destroying the
carry.  §1's entry is the POST-STATE identity, which is true at every `i` because the post-state
carries the same truncation; the arithmetic claim is the one that needs the guard. -/
theorem gidneyLast_arithmetic_needs_the_guard :
    Gate.applyNat (gidneyLastGate 0) (fun q => decide (q = 0 ∨ q = 1)) 2 = false :=
  gidneyLast_zero_destroys_the_carry

/-! ## §5. THE RESIDUAL, STATED — what this ledger does NOT cover -/

/-- **⚠ THE LEDGER IS PARTIAL, AND THIS RECORDS THE BOUNDARY.**

Covered above: the three adder cells, `cxCascade`, `powerProductRelease`'s cell, `mxDescending`,
`maskedPhaseFlips`.  `gidneyForwardProp`/`gidneyForward` are discharged in `Inline.lean`
(`*_call_action`) and are not restated here.

NOT covered: the loop gadgets (`gLoop1`–`gLoop4`, `gUnloop2`/`gUnloop3` and their steps), the modular
adder family, and the compare family — for which the prior sweep found counterparts but the welds were
not verified end to end.

This is stated as a `#guard` over the frozen name list so the covered set cannot silently be
overstated. -/
def ledgerCovered : List String :=
  ["gidneyFirst", "gidneyInterior", "gidneyLast", "cxCascade", "powerProductRelease",
   "mxDescending", "maskedPhaseFlips"]

-- ★ every covered name IS a frozen gadget — no entry names something outside the program.
#guard ledgerCovered.all (fun n => g25Reach.contains n)

-- ★ and the ledger covers 7 of the 41; the rest are NOT claimed.
#guard ledgerCovered.length == 7
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set.  The `ledgerCovered*` lists are
--   UNCHANGED (no new discharge was written), so every residual below moves by exactly +1.
#guard g25Reach.length == 42

#verify_clean discharge_gidneyFirst
#verify_clean discharge_gidneyInterior
#verify_clean discharge_gidneyLast
#verify_clean discharge_cxCascade
#verify_clean discharge_powerProductRelease_cell
#verify_clean discharge_mxDescending
#verify_clean discharge_maskedPhaseFlips
#verify_clean applyNat_is_blind_to_measurement
#verify_clean gidneyLast_arithmetic_needs_the_guard

end FormalRV.Shor.ProgramAdapters.SignedBasis
