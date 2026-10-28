import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4FramedConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopLowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LoopFamily

/-!
# Fourth-loop trip labels

This module gives the fourth loop's trip labels: the loop-4 label read by the framed step row
(`lab0_meets_cells`), the step's exit on it (`outLab_canon`), and the lowered loop as a fold of its trips
(`tripsCmd`, `command_trips`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gL4Req)
open HoareLoop4Admission (stepSize stepValues stepCtx step_values LoopGuard)
open HoareLoop4StepCoherent (lab0 onRail Outside)
open HoareLoop4StepContract (contribution)
open HoareLoop4LoopLabels (accumulator label)
open HoareLoop1Contract (ampCtx ampCtx_values)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets supported_of_satCells satCells_of_marginal meets_invariant
  marginal_stage evalLin)
open HoareLoop1CopyCells (wordCells)
open scoped BigOperators ComplexOrder

theorem superOf_pairs {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    superOf dim S α F = ∑ p ∈ S ×ˢ S, (α p.1 * star (α p.2)) • outerOf dim (F p.1) (F p.2) := by
  unfold superOf
  rw [Finset.sum_product]

/-- The loop-4 label reads its spectator word only off every band it names. -/
theorem lab0_sp_eq (w : String → Nat) (sp sp' : Nat → Bool) (a r q : Nat)
    (hq : Outside w q → sp q = sp' q) : lab0 w sp a r q = lab0 w sp' a r q := by
  unfold lab0
  split_ifs with h0 h1 h2 h3 h4 h5 h6 <;> first | rfl | exact hq ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- A loop-4 label with a residue below `2^(ell+1)` meets the step's cells. -/
theorem lab0_meets_cells (w : String → Nat) (h : Layout w) (sp : Nat → Bool) (a r : Nat)
    (hr : r < 2 ^ (w "ell" + 1)) : Meets (stepCellsL w) (lab0 w sp a r) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps w h
  intro p hp
  simp only [stepCellsL, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
    List.mem_map, List.mem_range] at hp
  rcases hp with (((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨t, ht, rfl⟩)
  · simpa using HoareLoop4StepCoherent.lab0_rail0 w sp a r k hk
  · rw [show w "accBase" + 2 + 3 * k = w "accBase" + (3 * k + 2) by omega]
    simpa using HoareLoop4StepCoherent.lab0_rail2 w sp a r k hk
  · exact HoareLoop4StepCoherent.lab0_addr w sp a r h k hk
  · exact HoareLoop4StepCoherent.lab0_pp w sp a r h k hk
  · exact HoareLoop4StepCoherent.lab0_rec w sp a r h _ ⟨by omega, by omega⟩
  · dsimp only
    rw [HoareLoop4StepCoherent.lab0_res w sp a r h _ (by omega)]
    exact Nat.testBit_eq_false_of_lt (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem accW_lab0 (w : String → Nat) (sp : Nat → Bool) (a r : Nat) (ha : a < 2 ^ (w "f" + 1)) :
    accW w (lab0 w sp a r) = a := by
  apply (bitWord_eq_iff _ _ _ ha).mpr
  intro k hk
  exact HoareLoop4StepCoherent.lab0_rail1 w sp a r k hk

theorem canonOf_lab0 (w : String → Nat) (h : Layout w) (sp : Nat → Bool) (a r : Nat)
    (ha : a < 2 ^ (w "f" + 1)) (hr : r < 2 ^ (w "ell" + 1)) :
    canonOf w (lab0 w sp a r) = (bitWord (lab0 w sp a r) (w "dim"), r, a) := by
  have hell := h.ell_lt
  unfold canonOf
  rw [accW_lab0 w sp a r ha]
  congr 2
  apply (bitWord_eq_iff _ _ _ hr).mpr
  intro k hk
  exact HoareLoop4StepCoherent.lab0_res w sp a r h k (by omega)

/-- The framed step's exit on a loop-4 label is the label at the next accumulator. -/
theorem outLab_canon (T : Tables) (w : String → Nat) (h : Layout w) (z a r : Nat)
    (hz : z < 2 ^ w "dim") (ha : a < 2 ^ (w "f" + 1)) (hr : r < 2 ^ (w "ell" + 1)) :
    outLab T w (canonOf w (lab0 w (fun q ↦ z.testBit q) a r)) =
      lab0 w (fun q ↦ z.testBit q) ((a + contribution T w r) % w "trunc") r := by
  rw [canonOf_lab0 w h _ a r ha hr]
  unfold outLab
  funext q
  apply lab0_sp_eq
  intro hq
  dsimp only
  by_cases hd : q < w "dim"
  · rw [testBit_bitWord _ _ _ hd, HoareLoop4StepCoherent.lab0_out w _ a r q hq]
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    exact (Nat.testBit_eq_false_of_lt
      (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The first `k` trips of the lowered loop. -/
noncomputable def tripsCmd (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    BaseCom (v "dim") :=
  (List.range k).foldl
    (fun acc j ↦ Com.useq acc (HoareLoop4LoopLowering.stepCmd v aenv tb j 0)) Com.cskip

theorem tripsCmd_succ (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    tripsCmd v aenv tb (k + 1) =
      Com.useq (tripsCmd v aenv tb k) (HoareLoop4LoopLowering.stepCmd v aenv tb k 0) := by
  simp [tripsCmd, List.range_succ, List.foldl_append]

theorem command_trips (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    HoareLoop4LoopLowering.command v aenv tb = tripsCmd v aenv tb (v "W4") := rfl

/-- The parent label at a step's values is the parent label. -/
theorem label_step (v : String → Nat) (p : HoareLoop4Family.Index) (k a : Nat)
    (hz : p.1 < 2 ^ v "cb") :
    lab0 (stepValues v k 0) (fun q ↦ p.1.testBit q) a p.2.1 = label v p a :=
  HoareLoop4LoopLabels.lab0_stepValues v p.1 a p.2.1 k 0 hz


#verify_clean superOf_pairs
#verify_clean lab0_sp_eq
#verify_clean lab0_meets_cells
#verify_clean accW_lab0
#verify_clean canonOf_lab0
#verify_clean outLab_canon
#verify_clean tripsCmd_succ
#verify_clean label_step

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
