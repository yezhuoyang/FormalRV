import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPlacement
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-!
# Physical validity of the placed add-back command

This module proves the physical validity of the actual placed add-back command, including both
measurements: the cells and gates are valid commands (`cRz_wellTyped`, `relCom_comOK`,
`fpCell_comOK`, `ncCell_comOK`, `addNoCarry_comOK`, `gate_comOK`), and so is the whole command
(`command_comOK`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackPhysical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Examples.MeasAdder (fpCell relCom)
open FormalRV.Examples.MeasAdder (ncCell)
open ConstAdders (addNoCarryComAt)
open HoareModAddBackPlacement (Layout command)
open ModAddBackRow (flagW releaseCell)

theorem cRz_wellTyped (dim q t : Nat) (lam : ℝ) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    UCom.WellTyped dim (BaseUCom.controlled_Rz q t lam : BaseUCom dim) :=
  .seq (.app1 hq) (.seq (.app2 hq ht hqt) (.seq (.app1 ht) (.seq (.app2 hq ht hqt) (.app1 ht))))

theorem relCom_comOK (dim Q0 Q1 A CB : Nat) (lam : ℝ) (h0 : Q0 < dim) (h1 : Q1 < dim)
    (hA : A < dim) (hC : CB < dim) (h01 : Q0 ≠ Q1) :
    ComOK (relCom dim Q0 Q1 A CB lam) :=
  .useq (.embedU (.app1 hA)) (.useq (.meas hA (.embedU (.app1 hC)) .cskip)
    (.meas hC (.useq (.embedU (.app1 h1)) (.useq (.embedU (cRz_wellTyped dim Q0 Q1 lam h0 h1 h01))
      (.useq (.embedU (.app1 h1)) (.embedU (.app1 hA))))) .cskip))

theorem fpCell_comOK (dim off k : Nat) (hd : off + 3 * (k + 1) + 2 < dim) :
    ComOK (fpCell dim off k) := by
  cases k with
  | zero =>
    exact .useq (.embedU (BaseUCom.CCX_well_typed _ _ _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.embedU (.app2 (by omega) (by omega) (by omega))))
  | succ J =>
    have h1 : off + (3 * J + 2) < dim := by omega
    have h2 : off + (3 * (J + 1) + 2) < dim := by omega
    have h3 : off + 3 * (J + 1 + 1) < dim := by omega
    have h4 : off + (3 * (J + 1 + 1) + 1) < dim := by omega
    exact .useq (.embedU (BaseUCom.CCX_well_typed _ _ _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 h1 h2 (by omega)))
        (.useq (.embedU (.app2 h2 h3 (by omega)))
          (.embedU (.app2 h2 h4 (by omega)))))

theorem ncCell_comOK (dim off N CB k : Nat) (hk : k < N - 1) (hd : off + 3 * N ≤ dim)
    (hc : CB + k < dim) : ComOK (ncCell dim off N CB k) := by
  unfold ncCell
  split
  · exact .useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.useq (.embedU (.app1 (by omega)))
          (.useq (.meas (by omega) (.embedU (.app1 hc)) .cskip)
            (.meas hc (.useq (.embedU (.app1 (by omega)))
              (.useq (.embedU (cRz_wellTyped dim _ _ _ (by omega) (by omega) (by omega)))
                (.useq (.embedU (.app1 (by omega))) (.embedU (.app1 (by omega)))))) .cskip))))
  · rename_i hne
    have hm : 1 ≤ N - 2 - k := by omega
    exact .useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
          (relCom_comOK dim _ _ _ _ _ (by omega) (by omega) (by omega) hc (by omega))))

theorem addNoCarry_comOK (dim off W CB : Nat) (hd : off + 3 * W ≤ dim)
    (hc : CB + (W - 1) ≤ dim) : ComOK (addNoCarryComAt dim off W CB) := by
  unfold addNoCarryComAt
  refine .useq (comOK_foldl _ _ _ .cskip ?_) (.useq (comOK_foldl _ _ _ .cskip ?_)
    (comOK_foldl _ _ _ .cskip ?_))
  · intro k hk
    rw [List.mem_range] at hk
    exact fpCell_comOK dim off k (by omega)
  · intro k hk
    rw [List.mem_range] at hk
    exact .embedU (.app2 (by omega) (by omega) (by omega))
  · intro k hk
    rw [List.mem_range] at hk
    exact ncCell_comOK dim off W CB k hk hd (by omega)

theorem gate_comOK (dim : Nat) (g : Gate)
    (h : FormalRV.Arithmetic.Gate.WellTyped dim g) : ComOK (gateCom dim g) := by
  induction g with
  | I => exact .cskip
  | X q => exact .embedU (.app1 h)
  | CX a b => exact .embedU (.app2 h.1 h.2.1 h.2.2)
  | CCX a b c =>
    exact .embedU (BaseUCom.CCX_well_typed _ _ _ h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  | seq g k ihg ihk => exact .useq (ihg h.1) (ihk h.2)

theorem command_comOK (dim off bits p cb rOff : Nat) (h : Layout dim off bits cb rOff) :
    ComOK (command dim off bits p cb rOff) := by
  have hd := h.records_after
  have hr := h.records_fit
  have hf : off + flagW bits < dim := by unfold flagW; omega
  have hprep := gate_comOK dim _ (HoareConstAddCoherent.prepGate_wt true
    dim off (bits + 1) cb (flagW bits) p
    (HoareConditionalAddSourcePlacement.layoutAt_of_layout _ _ _ _ _ h.child))
  have hadd := addNoCarry_comOK dim off (bits + 1) cb (by omega)
    (by have := h.persistent_after; omega)
  exact .useq (.embedU (.app2 (by omega) hf (by unfold flagW; omega)))
    (.useq (.useq hprep (.useq hadd hprep))
      (.useq (.embedU (.app1 hf))
        (.useq (.meas hf (.embedU (.app1 (by omega))) .cskip)
          (.meas (by omega) (.embedU (.app1 hf)) .cskip))))

#verify_clean gate_comOK
#verify_clean addNoCarry_comOK
#verify_clean command_comOK

end FormalRV.Audit.Gidney2025.HoareModAddBackPhysical
