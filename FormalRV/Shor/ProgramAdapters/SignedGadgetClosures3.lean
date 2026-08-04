import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures2

/-!
# ★★★★★ `loadConst` AND `prepMaskedP` CLOSED — the `_at` + `_frame` → total-spec pattern

`cxCascade` had a ready-made total spec (`cxCascadeBody_correct`).  These two do not: the repo has
their POINTWISE value (`_at`, on band wires) and their FRAME (`_frame`, off the band) as separate
theorems.  Stitching those two into one `funext` statement is exactly what `cxCascadeBody_correct`
(`Inline.lean:1403`) does for `cxCascade`, so §1 reuses that proof SHAPE verbatim — case-split on
`(List.range W).find? (· == 3*i)`, `_at` on the hit, `_frame` on the miss.

Then §2/§3 are the same three steps as the previous two closure modules, unchanged.

Reused, not re-proved:
* `loadConstBody_at` (`:1973`) / `loadConstBody_frame` (`:1984`);
* `prepMaskedPBody_at` (`:1549`) / `prepMaskedPBody_frame` (`:1562`);
* `loadConstBody_is_library` (`:1963`), `prepMaskedPBody_is_library` (`:1538`) — frozen anchors;
* `toGate?_applyNat`, `gateShift_zero`, `signedGadget_of_straightLine`.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

set_option autoImplicit false

/-! ## §1. THE TOTAL SPECS — `_at` + `_frame`, stitched by the `cxCascadeBody_correct` shape -/

/-- `loadConst`'s spec: wire `3*i` picks up bit `i` of `d`; everything else is untouched. -/
def loadConstSpec (W d : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun p =>
    match (List.range W).find? (fun i => p == 3 * i) with
    | some i => xor (f p) (d.testBit i)
    | none   => f p

/-- `prepMaskedP`'s spec: wire `3*i` picks up bit `i` of `p` GATED ON THE FLAG. -/
def prepMaskedPSpec (W pc flag : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun p =>
    match (List.range W).find? (fun i => p == 3 * i) with
    | some i => xor (f p) (pc.testBit i && f flag)
    | none   => f p

theorem loadConstBody_correct (W d : Nat) (f : Nat → Bool) :
    Circ.applyNat [("W", W), ("d", d)] loadConstBody f = loadConstSpec W d f := by
  funext p
  show _ = (match (List.range W).find? (fun i => p == 3 * i) with
            | some i => xor (f p) (d.testBit i)
            | none   => f p)
  cases hfind : (List.range W).find? (fun i => p == 3 * i) with
  | some i =>
      have hlt : i < W := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hp : p = 3 * i := by have := List.find?_some hfind; simpa using this
      subst hp
      exact loadConstBody_at W d f i hlt
  | none =>
      have hno : ∀ i, i < W → p ≠ 3 * i := by
        intro i hi hpi
        have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
        simp [hpi] at this
      exact loadConstBody_frame W d f p hno

theorem prepMaskedPBody_correct (W pc flag : Nat) (f : Nat → Bool)
    (hflag : ∀ b, flag ≠ 3 * b) :
    Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f
      = prepMaskedPSpec W pc flag f := by
  funext p
  show _ = (match (List.range W).find? (fun i => p == 3 * i) with
            | some i => xor (f p) (pc.testBit i && f flag)
            | none   => f p)
  cases hfind : (List.range W).find? (fun i => p == 3 * i) with
  | some i =>
      have hlt : i < W := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hp : p = 3 * i := by have := List.find?_some hfind; simpa using this
      subst hp
      exact prepMaskedPBody_at W pc flag f hflag i hlt
  | none =>
      have hno : ∀ i, i < W → p ≠ 3 * i := by
        intro i hi hpi
        have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
        simp [hpi] at this
      exact prepMaskedPBody_frame W pc flag f p hno

/-! ## §2. THE RAIL SHIFT AND THE CONTRACTS — the same three steps -/

theorem loadConstBody_slFwd : slFwd loadConstBody = true := rfl
theorem prepMaskedPBody_slFwd : slFwd prepMaskedPBody = true := rfl

theorem loadConst_gate_is_spec (W d : Nat) (g : Gate) (f : Nat → Bool)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g) :
    Gate.applyNat g f = loadConstSpec W d f := by
  rw [← toGate?_applyNat loadConstBody loadConstBody_slFwd [("W", W), ("d", d)] g hg f]
  exact loadConstBody_correct W d f

/-- **`loadConst` CLOSED** — `hclean` discharged, `hval` against the closed-form `loadConstSpec`. -/
theorem loadConst_signed_contract (dim : Nat) (W d : Nat) (g : Gate)
    (hg : loadConstBody.toGate? [("W", W), ("d", d)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim loadConstBody [("W", W), ("d", d)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    SignedGadget dim [] [("W", W), ("d", d)] 0 loadConstBody
      ⟨fun _ => false, loadConstSpec W d⟩ := by
  have hpi : Gate.applyNat (gateShift 0 g) = loadConstSpec W d := by
    funext f; rw [gateShift_zero g]; exact loadConst_gate_is_spec W d g f hg
  have h := signedGadget_of_straightLine (dim := dim) [] loadConstBody
    (slFwd_straightLine loadConstBody loadConstBody_slFwd)
    [("W", W), ("d", d)] 0 g hg hwt hlow
  rwa [hpi] at h

theorem prepMaskedP_gate_is_spec (W pc flag : Nat) (g : Gate) (f : Nat → Bool)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hg : prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g) :
    Gate.applyNat g f = prepMaskedPSpec W pc flag f := by
  rw [← toGate?_applyNat prepMaskedPBody prepMaskedPBody_slFwd
        [("W", W), ("p", pc), ("flag", flag)] g hg f]
  exact prepMaskedPBody_correct W pc flag f hflag

/-- **`prepMaskedP` CLOSED** — `hclean` discharged, `hval` against `prepMaskedPSpec`. -/
theorem prepMaskedP_signed_contract (dim : Nat) (W pc flag : Nat) (g : Gate)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hg : prepMaskedPBody.toGate? [("W", W), ("p", pc), ("flag", flag)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim prepMaskedPBody [("W", W), ("p", pc), ("flag", flag)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    SignedGadget dim [] [("W", W), ("p", pc), ("flag", flag)] 0 prepMaskedPBody
      ⟨fun _ => false, prepMaskedPSpec W pc flag⟩ := by
  have hpi : Gate.applyNat (gateShift 0 g) = prepMaskedPSpec W pc flag := by
    funext f; rw [gateShift_zero g]; exact prepMaskedP_gate_is_spec W pc flag g f hflag hg
  have h := signedGadget_of_straightLine (dim := dim) [] prepMaskedPBody
    (slFwd_straightLine prepMaskedPBody prepMaskedPBody_slFwd)
    [("W", W), ("p", pc), ("flag", flag)] 0 g hg hwt hlow
  rwa [hpi] at h

/-! ## §3. FROZEN ANCHORS AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

theorem loadConst_closure_is_frozen :
    (envD.find "loadConst").map (·.body) = some loadConstBody := loadConstBody_is_library

theorem prepMaskedP_closure_is_frozen :
    (envD.find "prepMaskedP").map (·.body) = some prepMaskedPBody := prepMaskedPBody_is_library

/-- **★ The specs are not the identity**, so both `hval`s have content.  At `W = 3, d = 5 = 0b101`
from a clean band: wire `0` is set (bit 0 of 5), wire `3` is clear (bit 1 of 5). -/
theorem loadConstSpec_is_not_identity :
    loadConstSpec 3 5 (fun _ => false) 0 = true ∧ loadConstSpec 3 5 (fun _ => false) 3 = false := by
  constructor <;> rfl

/-- …and `prepMaskedP`'s spec is GATED: with the flag clear it IS the identity, with the flag set it
is not.  Same wires, same gadget, opposite answers according to the flag alone. -/
theorem prepMaskedPSpec_is_gated_by_the_flag :
    prepMaskedPSpec 3 5 100 (fun q => decide (q = 100)) 0 = true
      ∧ prepMaskedPSpec 3 5 100 (fun _ => false) 0 = false := by
  constructor <;> rfl

#verify_clean loadConstBody_correct
#verify_clean prepMaskedPBody_correct
#verify_clean loadConst_gate_is_spec
#verify_clean loadConst_signed_contract
#verify_clean prepMaskedP_gate_is_spec
#verify_clean prepMaskedP_signed_contract
#verify_clean loadConst_closure_is_frozen
#verify_clean prepMaskedP_closure_is_frozen
#verify_clean loadConstSpec_is_not_identity
#verify_clean prepMaskedPSpec_is_gated_by_the_flag

end FormalRV.Shor.ProgramAdapters.SignedBasis
