import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPValue
import FormalRV.QParamSpec.Hoare.PairRange

/-!
# Coherent ANF lookup action

This module shows that the actual ANF lookup preserves coherent address/output correlations. The two
power-product stages reuse the existing shared proofs (`whole_pair`, `release_pair`), and the table
uses the canonical loop rule: `table_pair` gives the table loop's action on a pair of basis labels,
and `lookup_action_off` shows that the lookup's action leaves every wire off its bands unchanged.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLookupCoherent

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Audit.Gidney2025.LookupPP FormalRV.Audit.SharedGadgets.LookupPP
  FormalRV.Audit.Gidney2025.TableLoop FormalRV.Audit.Shared.PPRelease
  FormalRV.Audit.SharedGadgets.PPRelease
open FormalRV.Audit.SharedGadgets.HoarePowerProductCoh (whole_pair)
open FormalRV.Audit.SharedGadgets.HoarePPReleaseCoh (release_pair)

theorem table_pair (dim : Nat) (tanf : Nat → Nat) (tOff pp pb st W A : Nat)
    (hst : 0 < st) (hsep : pb + st * W ≤ pp) (hfit : pp + A ≤ dim)
    (f g : Nat → Bool) :
    c_eval (tblAllCom dim tanf tOff pp pb st W A) (outerOf dim f g) =
      outerOf dim (tblAll tanf tOff pp pb st W A f)
        (tblAll tanf tOff pp pb st W A g) := by
  apply range_pair dim _ _ A ?_ f g
  intro S hS u v
  apply range_pair dim _ _ W ?_ u v
  intro j hj u v
  have ht : st * j < st * W := Nat.mul_lt_mul_of_pos_left hj hst
  unfold tblInnerCom tblInner
  split
  · simpa only [one_smul] using
      embedU_CNOT_pair dim (pp + S) (pb + st * j) (by omega) (by omega) (by omega) u v
  · rfl


theorem lookup_action_off (a W ab pp pb st tOff q : Nat) (tanf : Nat → Nat)
    (ha : 0 < a) (hst : 0 < st) (hpa : pb + st * W ≤ ab) (hap : ab + a ≤ pp)
    (hp : q < pp ∨ pp + 2 ^ a ≤ q) (ht : ∀ j < W, q ≠ pb + st * j)
    (f : Nat → Bool) : lookupPPAct a W ab pp pb st tOff tanf f q = f q := by
  have hrel (g : Nat → Bool) : relAct a ab pp g q = g q := by
    rcases hp with hq | hq
    · exact FixesOn_relAct a ab pp g q hq
    · change relUndoAll a ab pp (actFold (relInnerAct pp a) a g) q = _
      rw [Frames_fixes (Frames_relUndoAll a ab pp hap) _ _ hq]
      apply relFold_miss pp a a q le_rfl g
      intro i w hi _ hw
      have hpow : 2 ^ (a - i) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  change relAct a ab pp (tblAll tanf tOff pp pb st W (2 ^ a) (ppAct a ab pp f)) q = _
  rw [hrel, (tbl_outer_fold tanf tOff pp pb st W hst (by omega)
    (ppAct a ab pp f) (2 ^ a)).1 q ht]
  rcases hp with hq | hq
  · exact FixesOn_ppAct a ab pp f q hq
  · exact Frames_fixes (Frames_ppAct a ab pp ha hap) f q hq

#verify_clean lookup_action_off
#verify_clean table_pair

end FormalRV.Audit.Gidney2025.HoareLookupCoherent
