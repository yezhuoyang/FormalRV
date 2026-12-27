import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2OutputFrame

/-!
# Tight spectator frame of the A2 step

This module shows that tight spectator framing also preserves the two unused helper padding wires; only
the arithmetic rails and the distinct flag are excluded from the frame. `retained_off` and `final_off`
read the retained and final labels off the changed bands, and `output_off` gives the step's output there.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ExactFrame

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW_off)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (values backBase)
open HoareLoop3A2Channel (output)
open HoareLoop3CoherentCopies (copied copied_off uncopied_off)
open HoareLoop3RetainedAddress (retained)
open HoareLoop3A2OutputFrame (core_eq)
open HoareLoop3A2LoadedHandoff (loaded_carry loaded_frame)
open HoareAddNoCarryLabels (final_rest)

theorem retained_off (k bits off ab pp tOff : Nat) (tanf : Nat → Nat) (f : Nat → Bool)
    (hk : 0 < k) (hw : 1 ≤ bits) (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (q : Nat) (hq : q < off ∨ off + 3 * (bits + 1) ≤ q)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) :
    retained k bits off ab pp tOff tanf f q = f q := by
  unfold retained
  rw [GidneyEkera2021.SemanticProof.relAct_off k ab pp ha _ q (by
    rintro ⟨i, hi, he⟩; omega)]
  rw [bandOverW_off _ _ _ _ q (fun i hi ↦ by omega)]
  rw [final_rest off (bits - 1) _ (by
    intro i hi
    simpa only [Nat.add_assoc] using!
      loaded_carry k bits off ab pp tOff tanf f hk hd ha hc i (by omega))
    q (fun i hi ↦ by omega)]
  exact loaded_frame k bits off ab pp tOff tanf f hk hd ha q (fun i hi ↦ by omega) hp

theorem final_off (dim k bits off ab pp tOff cb rOff b m : Nat)
    (tanf : Nat → Nat) (f : Nat → Bool)
    (hk : 0 < k) (hw : 1 ≤ bits) (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (q : Nat) (hfit : q < dim) (hq : q < off ∨ off + 3 * (bits + 1) ≤ q)
    (hflag : q ≠ off + ModAddBackRow.flagW bits)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) (hr : q < cb ∨ cb + bits ≤ q)
    (hs : q ≠ cb + rOff) :
    HoareModAddBackFamily.label off bits cb rOff
      (bitWord (retained k bits off ab pp tOff tanf f) dim) b m q = f q := by
  have hrail : ¬(off ≤ q ∧ q < off + 3 * (bits + 1)) := by omega
  have hrec : ¬(cb ≤ q ∧ q < cb + bits) := by omega
  simp only [HoareModAddBackFamily.label, ite_eq_right hs, HoareConstAddCoherent.labIn,
    ite_eq_right hrail, true_and, ite_eq_right hflag, Nat.add_sub_cancel, ite_eq_right hrec]
  rw [testBit_bitWord _ _ _ hfit]
  exact retained_off k bits off ab pp tOff tanf f hk hw hd ha hc q hq hp


theorem output_off (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (ad b m q : Nat) (hfit : q < v "dim")
    (hq : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q)
    (hflag : q ≠ v "helpBase" + ModAddBackRow.flagW (v "ell"))
    (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hr : q < backBase v ∨ backBase v + v "ell" ≤ q) (hs : q ≠ v "rslot")
    (ha : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    output v aenv f ad b m q = f q := by
  have hh := h.helper_address
  unfold output
  rw [uncopied_off v _ q ha, core_eq]
  have he := final_off (v "dim") (2 * v "w3") (v "ell") (v "helpBase")
    (v "addrBase") (v "ppBase") (v "tOff") (backBase v) (v "rslot" - backBase v)
    (HoareModAddBackChain.result (v "ell") (v "modulus")
      (HoareAnfMiddleConsume.word (values v) 0 aenv ad b))
    m (arrAt aenv "Tanf") (copied v f) (by have := h.window_pos; omega)
    (by have := h.arithmetic.pair.width; omega) hh h.address_product
    (by
      intro i hi
      rw [copied_off v f _ (by left; omega)]
      exact hc i hi)
    q hfit hq hflag hp hr (by rwa [HoareLoop3A2Parameters.persistent v h])
  exact he.trans (copied_off v f q ha)

#verify_clean retained_off
#verify_clean final_off
#verify_clean output_off

end FormalRV.Audit.Gidney2025.HoareLoop3A2ExactFrame
