import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RetainedAddress

/-!
# Spectator preservation of the A2 step's output

This module proves pointwise spectator preservation of the corrected third-step output: `core_eq` and
`output_eq` express the output label through the middle label `middleLabel`, and `middle_off` and
`output_off` show that both leave every wire outside the changed work bands unchanged. The source writer
identification uses these facts outside the changed work bands.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2OutputFrame

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (values backBase)
open HoareLoop3CoherentCopies (copied uncopied copied_off uncopied_off)
open HoareLoop3A2Channel (output)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (result)
open HoareLoop3RetainedAddress (retained)

theorem core_eq (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) :
    HoareAnfAddBackConsume.core (values v) (HoareAnfMiddleConsume.load (values v) 0 aenv f) =
      retained (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase") (v "ppBase")
        (v "tOff") (arrAt aenv "Tanf") f := by
  unfold HoareAnfAddBackConsume.core HoareAnfMiddleConsume.load
    HoareAnfReadoutRelease.cleared retained
  simp only [values, HoareLoop3A2VentLowering.values, Nat.zero_mul, Nat.add_zero]
  congr 3

noncomputable def middleLabel (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool)
    (ad b m : Nat) : Nat → Bool :=
  label (v "helpBase") (v "ell") (backBase v) (v "rslot" - backBase v)
    (bitWord (HoareAnfAddBackConsume.core (values v)
      (HoareAnfMiddleConsume.load (values v) 0 aenv (copied v f))) (v "dim"))
    (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv ad b)) m

theorem output_eq (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) (ad b m : Nat) :
    output v aenv f ad b m = uncopied v (middleLabel v aenv f ad b m) := rfl

theorem middle_off (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (ad b m q : Nat) (hfit : q < v "dim")
    (hq : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ q)
    (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hr : q < backBase v ∨ backBase v + v "ell" ≤ q) (hs : q ≠ v "rslot") :
    middleLabel v aenv f ad b m q = copied v f q := by
  have hh := h.helper_address
  unfold middleLabel
  rw [core_eq]
  apply HoareLoop3RetainedAddress.final_off
    (v "dim") (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase") (v "ppBase")
    (v "tOff") (backBase v) (v "rslot" - backBase v) _ m (arrAt aenv "Tanf")
    (copied v f) (by have := h.window_pos; omega)
    (by have := h.arithmetic.pair.width; omega) hh h.address_product
    (by
      intro i hi
      rw [copied_off v f _ (by left; omega)]
      exact hc i hi)
    q hfit hq hp hr
  rwa [HoareLoop3A2Parameters.persistent v h]

theorem output_off (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (ad b m q : Nat) (hfit : q < v "dim")
    (hq : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ q)
    (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hr : q < backBase v ∨ backBase v + v "ell" ≤ q) (hs : q ≠ v "rslot")
    (ha : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    output v aenv f ad b m q = f q := by
  rw [output_eq, uncopied_off v _ q ha,
    middle_off v aenv h f hc ad b m q hfit hq hp hr hs, copied_off v f q ha]

#verify_clean core_eq
#verify_clean output_eq
#verify_clean middle_off
#verify_clean output_off

end FormalRV.Audit.Gidney2025.HoareLoop3A2OutputFrame
