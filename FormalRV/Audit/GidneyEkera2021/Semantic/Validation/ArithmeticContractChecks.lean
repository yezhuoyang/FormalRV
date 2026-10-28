import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

/-!
# Finite checks of the relocated Cuccaro adder's middle state

This module holds finite diagnostics for the arithmetic middle state of the separated Cuccaro adder
(`relocMajGt`, `relocUmaGt` over `encReloc`). `middle_and_sum_small` checks by `decide`, for widths 1 to 4
and all inputs, that after the MAJ ladder the registers hold `x xor y`, the carry-derived middle word and
the low bit of `y`, and that after the UMA ladder they hold `(x + y) mod 2^n`, `y` and a clean ancilla.
These checks are not a general proof of the coherent source rows; they detect a wrong carry orientation or
bit order before binding.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.ArithmeticContractChecks

open FormalRV.QParamSpec.BasisRelocAdder FormalRV.QParamSpec.BasisRail

private def carry (k x y : Nat) : Nat := ((x % 2^k) + (y % 2^k)) / 2^k

private def middle (n x y : Nat) : Nat :=
  ((List.range n).map fun j =>
    (Nat.xor (carry (j+1) x y) (if Nat.testBit y (j+1) then 1 else 0)) * 2^j).sum

private def check (n x y : Nat) : Bool :=
  let initial := encReloc n 0 (n+1) x y
  let afterMaj := FormalRV.Arithmetic.Gate.applyNat (ascGate (relocMajGt n 0 (n+1)) n) initial
  let afterUma := FormalRV.Arithmetic.Gate.applyNat (ascGate (relocUmaGt n 0 (n+1)) n) afterMaj
  (FormalRV.Arithmetic.decodeReg (fun j => j) n afterMaj == Nat.xor x y) &&
    (FormalRV.Arithmetic.decodeReg (fun j => n+1+j) n afterMaj == middle n x y) &&
    (afterMaj (2*n+1) == Nat.testBit y 0) &&
    (FormalRV.Arithmetic.decodeReg (fun j => j) n afterUma == (x+y) % 2^n) &&
    (FormalRV.Arithmetic.decodeReg (fun j => n+1+j) n afterUma == y) &&
    (afterUma (2*n+1) == false)

theorem middle_and_sum_small :
    ∀ n : Fin 4, ∀ x y : Fin (2^(n.val+1)), check (n.val+1) x.val y.val = true := by
  decide

#verify_clean middle_and_sum_small

end FormalRV.Audit.GidneyEkera2021.ArithmeticContractChecks
