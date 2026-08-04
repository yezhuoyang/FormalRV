import FormalRV.Shor.ProgramAdapters.SignedGadgetContract

/-!
# ★★★★★★ CLOSED GADGETS — `hval` and `hclean` discharged, per gadget, against a CLOSED-FORM SPEC

`SignedGadgetContract` says a gadget is closed when its `SignedGadget` instance is proved with an
`SMap` whose `sg` is `fun _ => false` (that is `hclean`) and whose `pm` is a SPEC (that is `hval`).
This module does it, starting with `cxCascade` — the prefix of every windowed lookup in the paper.

## Everything here is REUSE; the new content is one spec identification

The `cxCascade` value theorem already existed and is a genuine closed form:

* `Inline.lean:1392` `cxCascadeSpec n cStride cBase tStride tBase f` — an EXECUTABLE spec function,
  independent of any circuit: wire `p` is `xor (f p) (f (cBase + cStride*i))` if `p` is the `i`-th
  target, and `f p` otherwise;
* `Inline.lean:1403` `cxCascadeBody_correct` — `Circ.applyNat … cxCascadeBody f = cxCascadeSpec … f`,
  pointwise at EVERY wire, under exactly two bounded well-formedness hypotheses (targets pairwise
  distinct; no control is a target);
* `Inline.lean:795` `cxCascadeBody_is_library` — `(envD.find "cxCascade").map (·.body) = some
  cxCascadeBody := rfl`, so the above is about the FROZEN gadget and not a look-alike;
* `Inline.lean:1431/:1438` — the spec is proved NOT the identity, so the correctness theorem has
  content.

What was missing was the rail shift: those are `Circ.applyNat` statements, and a signed action's `π`
is `Gate.applyNat`.  `CircTwoRailBridge.toGate?_applyNat` (`:273`) is exactly that bridge on the
forward straight-line fragment, and `cxCascade_gate_is_spec` composes the two.  One theorem.

## ⚠ What the closure still carries, and why each is legitimate

`cxCascade_signed_contract` takes `hwt` (the gate is well-typed at `dim`) and `hlow` (the lowering
agrees with `Gate.toUCom` as a term).  Both are DECIDABLE side conditions about a layout, not
assumptions about behaviour: at any concrete configuration they are `rfl`/`decide`-able, and they are
the same wire-bound obligations every other column in this repo carries (see
`DensityValue.lean:230`, which records that its own `Gate.WellTyped` hypotheses are undischarged).
They are stated, not hidden.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

set_option autoImplicit false

/-! ## §1. `cxCascade` -/

/-- The frozen `cxCascade` body is in the forward straight-line fragment. -/
theorem cxCascadeBody_slFwd : slFwd cxCascadeBody = true := rfl

/-- …hence in the fragment `straightLine_signed` needs. -/
theorem cxCascadeBody_straightLine : straightLine cxCascadeBody = true :=
  slFwd_straightLine cxCascadeBody cxCascadeBody_slFwd

/-- The environment the frozen gadget is invoked at. -/
def cxEnv (n cStride cBase tStride tBase : Nat) : VarEnv :=
  [("n", n), ("cStride", cStride), ("cBase", cBase), ("tStride", tStride), ("tBase", tBase)]

/-- **★★★★★★ `hval` FOR `cxCascade`, AS A CLOSED FORM.**

The `Gate` that the frozen `cxCascade` body translates to acts exactly as `cxCascadeSpec` — an
executable function of the input state, mentioning no circuit.

This is the rail shift that was missing: `cxCascadeBody_correct` is about `Circ.applyNat`, a signed
action's `π` is `Gate.applyNat`, and `toGate?_applyNat` joins them. -/
theorem cxCascade_gate_is_spec (n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    Gate.applyNat g = cxCascadeSpec n cStride cBase tStride tBase := by
  funext f
  rw [← toGate?_applyNat cxCascadeBody cxCascadeBody_slFwd
        (cxEnv n cStride cBase tStride tBase) g hg f]
  exact cxCascadeBody_correct n cStride cBase tStride tBase f hinj hdisj

/-- **★★★★★★ `cxCascade` CLOSED — `hclean` DISCHARGED, `hval` AGAINST THE CLOSED-FORM SPEC.**

The contract's sign is `fun _ => false`, so every `PhaseCleanOn` obligation for this gadget is
immediate; and its permutation is `cxCascadeSpec`, so `hval` is a statement about an executable
function rather than about another circuit.

⚠ `hwt` and `hlow` remain: they are decidable layout side conditions (see the header), not
behavioural assumptions. -/
theorem cxCascade_signed_contract (dim : Nat) (n cStride cBase tStride tBase : Nat) (g : Gate)
    (hg : cxCascadeBody.toGate? (cxEnv n cStride cBase tStride tBase) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim cxCascadeBody (cxEnv n cStride cBase tStride tBase) 0
      (Gate.toUCom dim (gateShift 0 g)))
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    SignedGadget dim [] (cxEnv n cStride cBase tStride tBase) 0 cxCascadeBody
      ⟨fun _ => false, cxCascadeSpec n cStride cBase tStride tBase⟩ := by
  have hpi : Gate.applyNat (gateShift 0 g) = cxCascadeSpec n cStride cBase tStride tBase := by
    -- `gateShift_zero` already exists (CircTwoRailBridge.lean:114); do not re-derive it.
    rw [gateShift_zero g]
    exact cxCascade_gate_is_spec n cStride cBase tStride tBase g hg hinj hdisj
  have h := signedGadget_of_straightLine (dim := dim) [] cxCascadeBody
    cxCascadeBody_straightLine (cxEnv n cStride cBase tStride tBase) 0 g hg hwt hlow
  rwa [hpi] at h

/-- The `hclean` half, standalone: `cxCascade` contributes NO phase, on any support whatsoever. -/
theorem cxCascade_phaseClean {ι : Type} (n cStride cBase tStride tBase : Nat)
    (S : Finset ι) (x : ι → (Nat → Bool)) :
    PhaseCleanOn
      (SMap.sg ⟨fun _ => false, cxCascadeSpec n cStride cBase tStride tBase⟩) S x :=
  fun _ _ => rfl

/-! ## §2. NON-VACUITY — the closure is about the FROZEN gadget, and its spec has content -/

/-- The contract is about the frozen `envD` entry, not a look-alike: this is `Inline`'s own anchor,
restated here so the closure above cannot drift from the program. -/
theorem cxCascade_closure_is_about_the_frozen_gadget :
    (FormalRV.Shor.Program.Gidney2025Direct.envD.find "cxCascade").map (·.body)
      = some cxCascadeBody :=
  cxCascadeBody_is_library

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the spec is not the identity**, so `hval` above is content
rather than a tautology.  At `n = 2`, controls at 10,11 and targets at 0,1, target `0` flips. -/
theorem cxCascade_spec_is_not_identity :
    cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 0 = true
      ∧ cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 7 = false :=
  cxCascadeSpec_nontrivial

#verify_clean cxCascadeBody_slFwd
#verify_clean cxCascadeBody_straightLine
#verify_clean cxCascade_gate_is_spec
#verify_clean cxCascade_signed_contract
#verify_clean cxCascade_phaseClean
#verify_clean cxCascade_closure_is_about_the_frozen_gadget
#verify_clean cxCascade_spec_is_not_identity

end FormalRV.Shor.ProgramAdapters.SignedBasis
