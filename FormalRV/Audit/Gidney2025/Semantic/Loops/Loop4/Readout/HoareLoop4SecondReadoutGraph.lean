import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4FirstReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Comparison readout of the fourth step with its retained address

The fourth step's comparison readout consumes the row with its retained address. `values` are the readout's
call values (placed by `geometry`), `Loop4FirstReadoutGraph.address` and `beta` the retained address and rail word,
`retained_address` and `measured_word` read them off the caller's labels, and `second_readout` is the
readout's result.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025

namespace Loop4SecondReadoutGraph

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepLowering (mx2Cmd mx2Base)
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
  | "cb" => mx2Base v
  | "top" => 0
  | s => v s

theorem geometry (v : String → Nat) (h : Layout v) : Geometry (values v) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  refine ⟨by change 0 < 3; decide, ?_, ?_, mx2_sep v h⟩
  · intro k hk
    change k < v "f" + 1 at hk
    change v "accBase" + 3 * k < v "dim"
    omega
  · change mx2Base v + (v "f" + 1) ≤ v "dim"
    omega

noncomputable def beta (v : String → Nat) (tanf : Nat → Nat) (z : Nat) : Nat :=
  AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff" + 2 ^ v "w4")
    (Loop4FirstReadoutGraph.address v z) (2 ^ v "w4")

theorem retained_address (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r m1 : Nat) :
    Loop4FirstReadoutGraph.address v (canonical (values v) (g8 v tanf sp a r m1)) = addr v r := by
  apply (bitWord_eq_iff _ _ _ (addr_lt v r)).mpr
  intro k hk
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  change (bitWord (branch (v "accBase") 3 (mx2Base v) (v "f" + 1) 0
    (g8 v tanf sp a r m1)) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega), branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by omega),
    g8_off v tanf sp a r h m1 _ (fun j hj ↦ by omega)]
  exact g7_addr v tanf sp a r h m1 1 k hk

theorem measured_word (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r m1 k : Nat) (hk : k < v "f" + 1) :
    g8 v tanf sp a r m1 (v "accBase" + 3 * k) =
      (beta v tanf (canonical (values v) (g8 v tanf sp a r m1))).testBit k := by
  rw [g8_rail0 v tanf sp a r h m1 k hk]
  unfold beta
  rw [retained_address v h tanf sp a r m1]
  rfl

theorem second_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : Values c (values v)) (hr : c.recBase = 0)
    (rows : SourceRow row defs (F + 2) c (v "dim") (mx2Cmd v))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (acc res : ι → Nat)
    (tanf : Nat → Nat) (m1 : Nat) :
    c_eval (mx2Cmd v)
        (superOf (v "dim") S a (fun i ↦ g8 v tanf (sp i) (acc i) (res i) m1)) =
      (1 / 2 : ℂ) ^ (v "f" + 1) • ∑ m ∈ Finset.range (2 ^ (v "f" + 1)),
        superOf (v "dim") S
          (fun i ↦ a i * phase (v "accBase") 3 (v "f" + 1) m
            (g8 v tanf (sp i) (acc i) (res i) m1))
          (fun i ↦ g10 v tanf (sp i) (acc i) (res i) m1 m) := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have he := ReadoutGraphCaller.row_on_graph F c (values v) hc hr (geometry v h)
    (Nat.zero_le _) (mx2Cmd v) rows S a (fun i ↦ g8 v tanf (sp i) (acc i) (res i) m1)
    (beta v tanf)
    (fun i _ k hk ↦ g8_rec v tanf (sp i) (acc i) (res i) h m1 _ (by
      change k < v "f" + 1 at hk
      change _ ≤ mx2Base v + k ∧ mx2Base v + k < _
      omega))
    (fun i _ k hk ↦ measured_word v h tanf (sp i) (acc i) (res i) m1 k hk)
  change c_eval (mx2Cmd v)
    (superOf (v "dim") S a (fun i ↦ g8 v tanf (sp i) (acc i) (res i) m1)) =
      ∑ m : Fin (2 ^ (v "f" + 1)), (1 / 2 : ℂ) ^ (v "f" + 1) •
        familyState (v "dim") (v "accBase") 3 (mx2Base v) (v "f" + 1) S a
          (fun i ↦ g8 v tanf (sp i) (acc i) (res i) m1) m at he
  rw [he]
  simp only [values, familyState, g10, Finset.smul_sum]
  exact Fin.sum_univ_eq_sum_range (fun m : Nat ↦ (1 / 2 : ℂ) ^ (v "f" + 1) •
    superOf (v "dim") S (fun i ↦ a i * phase (v "accBase") 3 (v "f" + 1) m
      (g8 v tanf (sp i) (acc i) (res i) m1))
      (fun i ↦ g10 v tanf (sp i) (acc i) (res i) m1 m)) _

#verify_clean geometry
#verify_clean retained_address
#verify_clean measured_word
#verify_clean second_readout

end Loop4SecondReadoutGraph

end FormalRV.Audit.Gidney2025
