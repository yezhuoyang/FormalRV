import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.Audit.CainXu2026.ResourceProof

-- the SPEC side at the admissible point: does the line read the circuit's vector?
#eval cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3
#eval cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1

-- does `decide` cope with `Nat.sqrt` under the kernel?
theorem sqrt_decides : Nat.sqrt (6 * 6 - 4 * 9) = 0 := by decide
theorem sqrt_decides2 :
    ((List.range 64).filter
      (fun d => decide (4 * 3 ≤ d * d) && decide ((d - Nat.sqrt (d * d - 4 * 3)) / 2 * ((d - Nat.sqrt (d * d - 4 * 3)) / 2) + 3 = d * ((d - Nat.sqrt (d * d - 4 * 3)) / 2)) && decide (1 < (d - Nat.sqrt (d * d - 4 * 3)) / 2))) = [] := by decide
