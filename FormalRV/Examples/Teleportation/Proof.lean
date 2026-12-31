import FormalRV.QParamSpec.Hoare.KetTactic

/-!
# Teleportation, ket by ket

Wire 0 holds `α|0⟩ + β|1⟩`. The circuit makes a Bell pair on the wires 1 and 2, measures the wires
0 and 1 in the Bell basis, and corrects wire 2 by the two outcomes. `teleport` is its triple: for
each of the four pairs of outcomes, wire 2 ends in `α|0⟩ + β|1⟩`.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Teleportation

open FormalRV.Core FormalRV.Core.BaseUCom FormalRV.QParamSpec.Hoare

/-- Two wires in `|00⟩` become the Bell pair `(|00⟩ + |11⟩)/√2`. -/
theorem bell_pair :
    {{ Ensemble [kets 2 0 [(1, bits!"00")]] }}
      H 0 ;; CNOT 0 1
    {{ Ensemble [kets 2 1 [(1, bits!"00"), (1, bits!"11")]] }} := by
  kets

/-- **Teleportation**: whatever the two outcomes are, wire 2 ends in the state that wire 0 had. The
four kets are those of the outcomes 11, 10, 01 and 00 of the wires 0 and 1. -/
theorem teleport (α β : ℂ) :
    {{ Ensemble [kets 3 0 [(α, bits!"000"), (β, bits!"100")]] }}
      H 1 ;; CNOT 1 2 ;; CNOT 0 1 ;; H 0 ;;
      if measure 1 then X 2 else skip end ;;
      if measure 0 then Z 2 else skip end
    {{ Ensemble [
        kets 3 2 [(α, bits!"110"), (β, bits!"111")],
        kets 3 2 [(α, bits!"100"), (β, bits!"101")],
        kets 3 2 [(α, bits!"010"), (β, bits!"011")],
        kets 3 2 [(α, bits!"000"), (β, bits!"001")]] }} := by
  kets

end FormalRV.Examples.Teleportation
