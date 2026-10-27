import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.Logical.LogicalSubsystemActions
import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation

/-!
# Operator transport by wire observation charts

A wire chart transports local operators as well as partial traces (`transport`). The operator law is derived
from the selected and inactive bit laws, independently of the spectator coordinates. `subsystem` turns a
logical subsystem split into a chart, and `axis` transports a single addressed Pauli axis through any chart.
-/

namespace FormalRV.Compile.WireObservationOperators

open FormalRV.PauliRotation FormalRV.PPM.Prog
open scoped Kronecker

variable {source width : Nat} {ports : Fin source → Fin width}
  {H K : Type*} [DecidableEq H] [DecidableEq K]

theorem transport (a : WireObservationChart.Certificate ports H)
    (b : WireObservationChart.Certificate ports K)
    (A : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (M : Matrix (Fin (2 ^ source)) (Fin (2 ^ source)) ℂ)
    (law : A.submatrix b.index b.index = (1 : Matrix K K ℂ) ⊗ₖ M) :
    A.submatrix a.index a.index = (1 : Matrix H H ℂ) ⊗ₖ M := by
  ext ⟨h, p⟩ ⟨k, q⟩
  change A (a.index (h, p)) (a.index (k, q)) = _
  rw [WireObservationChart.index a b, WireObservationChart.index a b]
  have he := congrFun (congrFun law (WireObservationChart.hidden a b h, p))
    (WireObservationChart.hidden a b k, q)
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at he ⊢
  rw [he]
  have hi : Function.Injective (WireObservationChart.hidden a b) :=
    (WireObservationChart.hiddenEquiv a b).injective
  simp only [hi.eq_iff]

def subsystem {active hidden : Nat} {ports : Fin active → Fin (active + hidden)}
    (c : LogicalSubsystem.Certificate ports) :
    WireObservationChart.Certificate ports (Fin (2 ^ hidden)) where
  index := c.split
  selected := c.bit
  inactive := LogicalSubsystemObservation.inactive_bit c

theorem axis (a : WireObservationChart.Certificate ports H) (bounds : source ≤ width)
    (injective : Function.Injective ports) (i : Fin source) (kind : PKind) :
    (axisMat width [⟨(ports i).val, kind⟩]).submatrix a.index a.index =
      (1 : Matrix H H ℂ) ⊗ₖ axisMat source [⟨i.val, kind⟩] := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bounds
  obtain ⟨σ, placed⟩ := LayoutSearch.extension_exists ports injective
  let c : LogicalSubsystem.Certificate ports := ⟨σ, placed⟩
  exact transport a (subsystem c) _ _ (LogicalSubsystemActions.split_axis c i kind)

#verify_clean transport
#verify_clean subsystem
#verify_clean axis

end FormalRV.Compile.WireObservationOperators
