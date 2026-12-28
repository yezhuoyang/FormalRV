import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem
import FormalRV.Shor.VerifiedShor.ModMul.CircuitImpl
import FormalRV.Arithmetic.MCPBridge
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.VerifiedShor.RelaxedSetting
import FormalRV.Arithmetic.ModExp

/-!
# Success bound and resource count of Shor on one modular-exponentiation term

This module puts the Shor semantics, well-typedness and resource count on one term, the verified
family `f_modmult_circuit_verified_bits` that the headline `Shor_correct_verified_no_modmult_axioms`
consumes. Iterate `i` of that family is, by `rfl`, the `Gate.toUCom` of the gate whose count is
taken (`family_iterate_gate`), so the per-iterate T-count is `112·bits²`
(`tcount_verified_family_iterate`) and the chain over `m` iterates totals `m · 112·bits²`
(`tcount_verified_modexp_chain`). `shor_modexp_welded` and `shor_resource_welded` state the success
bound and the count in one theorem about one circuit, and `shor_resource_welded_one_object` states
them on the single syntactic per-iterate gate `shorModExpGate` (`family_eq_toUCom_shorModExpGate`)
at the relaxed setting with canonical bit width.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- Iterate `i` of the verified family is, by
definition, `Gate.toUCom` of exactly the gate the count below is taken on. -/
theorem family_iterate_gate (a ainv N bits i : Nat) :
    f_modmult_circuit_verified_bits a ainv N bits i
      = Gate.toUCom (bits + sqir_modmult_rev_anc bits)
          (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)) := rfl

/-- **Per-iterate T-count is the constant `112·bits²`**, for every Shor iterate `i`,
whenever `a`, `ainv` are coprime to the odd modulus `N > 1`. -/
theorem tcount_verified_family_iterate (a ainv N bits i : Nat)
    (hcop_a : Nat.Coprime a N) (hcop_ainv : Nat.Coprime ainv N)
    (hodd : Odd N) (h1 : 1 < N) :
    tcount (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N))
      = 112 * bits ^ 2 := by
  apply modmult_tcount
  · exact (ZMod.coprime_mod_iff_coprime (a ^ (2 ^ i)) N).mpr (coprime_pow a N (2 ^ i) hcop_a)
  · exact (ZMod.coprime_mod_iff_coprime (ainv ^ (2 ^ i)) N).mpr
      (coprime_pow ainv N (2 ^ i) hcop_ainv)
  · exact coprime_pow_mod_pos ainv N (2 ^ i) h1 hcop_ainv
  · exact Nat.mod_lt _ (by omega)
  · exact hodd
  · exact h1

/-- **Total T-count of the verified modular-exponentiation over `m` iterates** is `m · 112·bits²`,
counted on the gates of the verified family. -/
theorem tcount_verified_modexp_chain (a ainv N bits m : Nat)
    (hcop_a : Nat.Coprime a N) (hcop_ainv : Nat.Coprime ainv N)
    (hodd : Odd N) (h1 : 1 < N) :
    (∑ i ∈ Finset.range m,
        tcount (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)))
      = m * (112 * bits ^ 2) := by
  have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range m) =>
      tcount_verified_family_iterate a ainv N bits i hcop_a hcop_ainv hodd h1)
  rw [h, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Semantics, well-typedness and T-count of one modular exponentiation.**  One family
(`f_modmult_circuit_verified_bits`, the term the verified Shor success theorem
consumes) simultaneously carries:
  (i)   the modular-multiplication semantics (`ModMulImpl`: iterate `i` is `×a^(2^i) mod N`);
  (ii)  well-typedness at the Shor dimension;
  (iii) the exact total T-count `m · 112·bits²` of its own gates over `m` iterates. -/
theorem shor_modexp_welded (a ainv N m bits : Nat)
    (hbits : 1 ≤ bits) (hN_ge_2 : 2 ≤ N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (hcop_a : Nat.Coprime a N) (hcop_ainv : Nat.Coprime ainv N) (hodd : Odd N) :
    FormalRV.SQIRPort.ModMulImpl a N bits (sqir_modmult_rev_anc bits)
        (f_modmult_circuit_verified_bits a ainv N bits)
    ∧ (∀ i, FormalRV.SQIRPort.uc_well_typed (f_modmult_circuit_verified_bits a ainv N bits i))
    ∧ (∑ i ∈ Finset.range m,
        tcount (modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)))
        = m * (112 * bits ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact f_modmult_circuit_verified_bits_MMI a ainv N bits hbits hN_ge_2 hN hN2 h_inv
  · exact f_modmult_circuit_verified_bits_uc_well_typed a ainv N bits hbits (by omega) hN hN2
  · exact tcount_verified_modexp_chain a ainv N bits m hcop_a hcop_ainv hodd (by omega)

/-- **Success bound and resource count of one circuit.**  At the canonical
register size `bits = log₂(2N)+1`, the same family `f_modmult_circuit_verified_bits`
both (i) drives order-finding to success probability `≥ κ/(log₂N)⁴` and (ii) has the
exact total T-count `m·112·bits²` of the modular multiplications. The T gates of the QFT are not
counted. -/
theorem shor_resource_welded (a r N m ainv : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m (Nat.log2 (2 * N) + 1))
    (h_inv : a * ainv % N = 1)
    (hcop_a : Nat.Coprime a N) (hcop_ainv : Nat.Coprime ainv N)
    (hodd : Odd N) (h1 : 1 < N) :
    FormalRV.SQIRPort.probability_of_success a r N m (Nat.log2 (2 * N) + 1)
        (sqir_modmult_rev_anc (Nat.log2 (2 * N) + 1))
        (f_modmult_circuit_verified_bits a ainv N (Nat.log2 (2 * N) + 1))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∑ i ∈ Finset.range m,
        tcount (modmult_MCP_gate (Nat.log2 (2 * N) + 1) N
          ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)))
        = m * (112 * (Nat.log2 (2 * N) + 1) ^ 2) := by
  refine ⟨?_, ?_⟩
  · exact Shor_correct_verified_no_modmult_axioms a r N m ainv h_basic_r h_inv
  · exact tcount_verified_modexp_chain a ainv N (Nat.log2 (2 * N) + 1) m
      hcop_a hcop_ainv hodd h1

/-! ## Success and count on one syntactic gate

`shor_resource_welded` counts on the `Gate` and states the success bound on the `BaseUCom` family.
Here both are stated about one per-iterate gate, `shorModExpGate`, which `family_iterate_gate` lifts
to the family. -/

/-- **The per-iterate modular-multiplication gate.**  Iterate `i`
    multiplies by `a^(2^i) mod N`.  `Gate.toUCom` of this gate is iterate `i` of
    `f_modmult_circuit_verified_bits`, and `tcount` runs on it. -/
def shorModExpGate (a ainv N bits i : Nat) : Gate :=
  modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)

/-- The verified family is, pointwise, `Gate.toUCom` of `shorModExpGate`. -/
theorem family_eq_toUCom_shorModExpGate (a ainv N bits : Nat) :
    (fun i => Gate.toUCom (bits + sqir_modmult_rev_anc bits) (shorModExpGate a ainv N bits i))
      = f_modmult_circuit_verified_bits a ainv N bits := by
  funext i; exact (family_iterate_gate a ainv N bits i).symm

/-- **Success and resource count on one syntactic gate.**  The order-finding success bound
`≥ κ/(log₂N)⁴` and the exact total T-count `m·112·bits²` of the modular multiplications are both
stated about `shorModExpGate`. -/
theorem shor_resource_welded_one_object (a r N m ainv : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m (Nat.log2 (2 * N) + 1))
    (h_inv : a * ainv % N = 1)
    (hcop_a : Nat.Coprime a N) (hcop_ainv : Nat.Coprime ainv N)
    (hodd : Odd N) (h1 : 1 < N) :
    FormalRV.SQIRPort.probability_of_success a r N m (Nat.log2 (2 * N) + 1)
        (sqir_modmult_rev_anc (Nat.log2 (2 * N) + 1))
        (fun i => Gate.toUCom
          (Nat.log2 (2 * N) + 1 + sqir_modmult_rev_anc (Nat.log2 (2 * N) + 1))
          (shorModExpGate a ainv N (Nat.log2 (2 * N) + 1) i))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∑ i ∈ Finset.range m, tcount (shorModExpGate a ainv N (Nat.log2 (2 * N) + 1) i))
        = m * (112 * (Nat.log2 (2 * N) + 1) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [family_eq_toUCom_shorModExpGate]
    exact Shor_correct_verified_no_modmult_axioms a r N m ainv h_basic_r h_inv
  · simp only [shorModExpGate]
    exact tcount_verified_modexp_chain a ainv N (Nat.log2 (2 * N) + 1) m
      hcop_a hcop_ainv hodd h1

/-! ## Axiom checks: the build fails if these theorems use an extra axiom -/

#verify_clean shor_modexp_welded
#verify_clean tcount_verified_modexp_chain
#verify_clean shor_resource_welded
#verify_clean shor_resource_welded_one_object

end FormalRV.Arithmetic
