import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# First readout of the fourth step on its caller family

The fourth step's first readout consumes the candidate row on its actual caller family. `values` are the
readout's call values (placed by `geometry`), `address` and `beta` the retained address and rail word,
`retained_address` and `measured_word` read them off the caller's labels, and `first_readout` is the readout's
result.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025

namespace Loop4FirstReadoutGraph

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepLowering (mx1Cmd)
open HoareReadoutContracts (Geometry)
open HoareXReadoutInstrument (branch phase branch_off)
open HoareXReadoutBranches (familyState)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphCaller (canonical)

def values (v : String → Nat) : String → Nat
  | "W" => v "f" + 1
  | "base" => v "accBase"
  | "stride" => 3
  | "cb" => mx1Base v
  | "top" => 0
  | s => v s

theorem geometry (v : String → Nat) (h : Layout v) : Geometry (values v) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  refine ⟨by change 0 < 3; decide, ?_, ?_, mx1_sep v h⟩
  · intro k hk
    change k < v "f" + 1 at hk
    change v "accBase" + 3 * k < v "dim"
    omega
  · change mx1Base v + (v "f" + 1) ≤ v "dim"
    omega

noncomputable def address (v : String → Nat) (z : Nat) : Nat :=
  bitWord (fun k ↦ z.testBit (v "addrBase" + k)) (v "w4")

noncomputable def beta (v : String → Nat) (tanf : Nat → Nat) (z : Nat) : Nat :=
  AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff")
    (address v z) (2 ^ v "w4")

theorem retained_address (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r : Nat) :
    address v (canonical (values v) (g3 v tanf sp a r)) = addr v r := by
  apply (bitWord_eq_iff _ _ _ (addr_lt v r)).mpr
  intro k hk
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  change (bitWord (branch (v "accBase") 3 (mx1Base v) (v "f" + 1) 0
    (g3 v tanf sp a r)) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega), branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by omega)]
  exact g3_addr v tanf sp a r h k hk

theorem measured_word (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r k : Nat) (hk : k < v "f" + 1) :
    g3 v tanf sp a r (v "accBase" + 3 * k) =
      (beta v tanf (canonical (values v) (g3 v tanf sp a r))).testBit k := by
  rw [g3_rail0 v tanf sp a r h k hk]
  unfold beta
  rw [retained_address v h tanf sp a r]
  rfl

theorem first_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : Values c (values v)) (hr : c.recBase = 0)
    (rows : SourceRow row defs (F + 2) c (v "dim") (mx1Cmd v))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (acc res : ι → Nat)
    (tanf : Nat → Nat) :
    c_eval (mx1Cmd v) (superOf (v "dim") S a (fun i ↦ g3 v tanf (sp i) (acc i) (res i))) =
      (1 / 2 : ℂ) ^ (v "f" + 1) • ∑ m ∈ Finset.range (2 ^ (v "f" + 1)),
        superOf (v "dim") S
          (fun i ↦ a i * phase (v "accBase") 3 (v "f" + 1) m
            (g3 v tanf (sp i) (acc i) (res i)))
          (fun i ↦ g4 v tanf (sp i) (acc i) (res i) m) := by
  have he := ReadoutGraphCaller.row_on_graph F c (values v) hc hr (geometry v h)
    (Nat.zero_le _) (mx1Cmd v) rows S a (fun i ↦ g3 v tanf (sp i) (acc i) (res i))
    (beta v tanf)
    (fun i _ k hk ↦ g3_rec v tanf (sp i) (acc i) (res i) h _ (mx1_in_band v h k hk))
    (fun i _ k hk ↦ measured_word v h tanf (sp i) (acc i) (res i) k hk)
  change c_eval (mx1Cmd v)
    (superOf (v "dim") S a (fun i ↦ g3 v tanf (sp i) (acc i) (res i))) =
      ∑ m : Fin (2 ^ (v "f" + 1)), (1 / 2 : ℂ) ^ (v "f" + 1) •
        familyState (v "dim") (v "accBase") 3 (mx1Base v) (v "f" + 1) S a
          (fun i ↦ g3 v tanf (sp i) (acc i) (res i)) m at he
  rw [he]
  simp only [values, familyState, g4, Finset.smul_sum]
  exact Fin.sum_univ_eq_sum_range (fun m : Nat ↦ (1 / 2 : ℂ) ^ (v "f" + 1) •
    superOf (v "dim") S (fun i ↦ a i * phase (v "accBase") 3 (v "f" + 1) m
      (g3 v tanf (sp i) (acc i) (res i)))
      (fun i ↦ g4 v tanf (sp i) (acc i) (res i) m)) _

#verify_clean geometry
#verify_clean retained_address
#verify_clean measured_word
#verify_clean first_readout

end Loop4FirstReadoutGraph

end FormalRV.Audit.Gidney2025
