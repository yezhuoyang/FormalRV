import FormalRV.Compile.Register.Block.BlockRegisterOperators

/-!
# Checks of the composed block encoder

The complete tensor certificate's checks are exactly its local block checks lifted at each block port
(`repeated_checks`, `flat_checks`, `flat_check_exists`). This exposes their syntax for connection to the
physical interpreter.
-/

namespace FormalRV.Compile.BlockRegisterChecks

open BlockEncoding BlockRegister
open scoped Kronecker

variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

theorem repeated_checks (c : BlockEncoding.Certificate P L) (count : Nat) :
    (BlockEncoding.repeated c count).checks =
      (List.ofFn fun port : Fin count ↦
        c.checks.map (fun S ↦ BlockEncoding.onPort S count port)).flatten := by
  induction count with
  | zero =>
    simp only [BlockEncoding.repeated, BlockEncoding.identity, List.ofFn_zero, List.flatten_nil]
    rfl
  | succ count ih =>
    simp only [BlockEncoding.repeated, BlockEncoding.pair, ih, List.ofFn_succ,
      List.flatten_cons, List.map_flatten, List.map_ofFn, List.map_map,
      BlockEncoding.onPort, Fin.cases_zero, Fin.cases_succ, Function.comp_def]
    rfl

theorem flat_checks {n k : Nat}
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) (count : Nat) :
    (BlockRegister.certificate c count).checks =
      (List.ofFn fun port : Fin count ↦
        c.checks.map (fun S ↦ BlockRegister.onPort S count port)).flatten := by
  simp [BlockRegister.certificate, BlockEncoding.reindex, repeated_checks, List.map_flatten,
    List.map_ofFn, List.map_map, BlockRegister.onPort, Function.comp_def]

theorem flat_check_exists {n k : Nat}
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) (count : Nat)
    (S : Matrix (Fin (2 ^ (n * count))) (Fin (2 ^ (n * count))) ℂ)
    (h : S ∈ (BlockRegister.certificate c count).checks) :
    ∃ port : Fin count, ∃ check ∈ c.checks, S = BlockRegister.onPort check count port := by
  rw [flat_checks] at h
  obtain ⟨checks, hm, hs⟩ := List.mem_flatten.mp h
  obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hm
  obtain ⟨check, hl, rfl⟩ := List.mem_map.mp hs
  exact ⟨port, check, hl, rfl⟩

#verify_clean repeated_checks
#verify_clean flat_checks
#verify_clean flat_check_exists

end FormalRV.Compile.BlockRegisterChecks
