/-
  Audit · cain-xu-2026 · THE CX LADDER — the column the T-count ladder is blind to
  ────────────────────────────────────────────────────────────────────────────────
  `Arithmetic/ModMult/Internal/ToffoliCount.lean` derives an EXACT `tcount` ladder for the SQIR
  modular multiplier, ending at `112·bits²`.  `Gate.tcount` is *seven per `CCX`, zero otherwise*,
  so that ladder never sees a `CX` — and its own header says as much: the prepare-read layers are
  *"only X / CX / cond"*.

  `OracleGateCensus` showed why that matters: controlling a gate sends `CX ↦ CCX`, so the oracle's
  Toffoli count is `Σᵢ (#CX(modmultᵢ) + 3·#CCX(modmultᵢ))`.  The `#CCX` half is closed
  (`16·bits²`).  The `#CX` half is this file.

  ## ★★★ THE FINDING: THE CX COLUMN IS DATA-DEPENDENT

  It is **not** a function of `bits`.  The constant-read layers emit one gate per SET BIT of the
  constant:

      #CX (sqir_prepareMaskedConstRead bits q N flag) = bitCountBelow N bits

  so the count depends on the POPCOUNT of `N`, and — through `famBody` — on the popcounts of every
  power `a^(2^j) mod N`.  §7 exhibits two moduli of the same width with different counts.

  That is why there is an exact `112·bits²` for the T column and no analogous constant here: the
  honest statements are an EXACT count in terms of `bitCountBelow`, and a closed UPPER BOUND
  `≤ 22·bits + 3` per controlled modular addition, from `bitCountBelow_le`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.ModMult.ModMultResource
import FormalRV.Resource.GateCount
import FormalRV.QEC.Parametric.GateCensus
import FormalRV.Shor.Resource.PhysLookupDecomp
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.CXLadder

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Resource (countCNOT)
open FormalRV.Shor.Resource (bitCountBelow bitCountBelow_le)

/-! ## §1. ⚠ THREE CX COUNTERS ALREADY EXIST. -/

/-- `Resource.countCNOT` (`Resource/GateCount.lean:42`), `Core.GateQASM.numCX` and
`QEC.Parametric.GateCensus.cxCount` are the same function three times over.  This module uses the
`Resource` one — the shared API — and records the identity so a fourth does not appear. -/
theorem cxCount_eq_countCNOT : ∀ g : Gate,
    FormalRV.QEC.Parametric.GateCensus.cxCount g = countCNOT g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      show FormalRV.QEC.Parametric.GateCensus.cxCount g
             + FormalRV.QEC.Parametric.GateCensus.cxCount h = _
      rw [cxCount_eq_countCNOT g, cxCount_eq_countCNOT h]
      rfl

/-! ## §2. ★ THE LEAVES. -/

theorem cnot_CX (a b : Nat) : countCNOT (Gate.CX a b) = 1 := rfl

theorem cnot_MAJ (a b c : Nat) : countCNOT (cuccaro_MAJ a b c) = 2 := rfl
theorem cnot_MAJ_inv (a b c : Nat) : countCNOT (cuccaro_MAJ_inv a b c) = 2 := rfl
theorem cnot_UMA (a b c : Nat) : countCNOT (cuccaro_UMA a b c) = 2 := rfl

/-- **★ THE SWAPS THE T-LADDER DISCARDS.**  `qubit_swap` has `tcount 0` and three `CX` — exactly
the traffic a Toffoli census cannot see. -/
theorem cnot_qubit_swap (a b : Nat) : countCNOT (qubit_swap a b) = 3 := rfl

/-! ## §3. ★★ THE CHAINS. -/

theorem cnot_maj_chain : ∀ (n q : Nat), countCNOT (cuccaro_maj_chain n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show countCNOT (cuccaro_MAJ q (q + 1) (q + 2)) + countCNOT (cuccaro_maj_chain n (q + 2)) = _
      rw [cnot_MAJ, cnot_maj_chain n (q + 2)]
      omega

theorem cnot_maj_chain_inv : ∀ (n q : Nat), countCNOT (cuccaro_maj_chain_inv n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show countCNOT (cuccaro_maj_chain_inv n (q + 2))
             + countCNOT (cuccaro_MAJ_inv q (q + 1) (q + 2)) = _
      rw [cnot_MAJ_inv, cnot_maj_chain_inv n (q + 2)]
      omega

theorem cnot_uma_chain_reverse : ∀ (n q : Nat), countCNOT (cuccaro_uma_chain_reverse n q) = 2 * n
  | 0, _ => rfl
  | n + 1, q => by
      show countCNOT (cuccaro_uma_chain_reverse n (q + 2))
             + countCNOT (cuccaro_UMA q (q + 1) (q + 2)) = _
      rw [cnot_UMA, cnot_uma_chain_reverse n (q + 2)]
      omega

/-- **★★ THE CUCCARO ADDER**: four `CX` per bit. -/
theorem cnot_adder_full (n q : Nat) : countCNOT (cuccaro_n_bit_adder_full n q) = 4 * n := by
  show countCNOT (cuccaro_maj_chain n q) + countCNOT (cuccaro_uma_chain_reverse n q) = _
  rw [cnot_maj_chain, cnot_uma_chain_reverse]
  omega

/-! ## §4. ★★★ THE DATA-DEPENDENT LEAF. -/

/-- The unmasked constant read emits `X` gates only — no `CX` at all. -/
theorem cnot_prepareConstRead : ∀ (n q c : Nat),
    countCNOT (cuccaro_prepareConstRead n q c) = 0
  | 0, _, _ => rfl
  | n + 1, q, c => by
      show countCNOT (cuccaro_prepareConstRead n q c)
             + countCNOT (cond (c.testBit n) (Gate.X (q + 2 * n + 2)) Gate.I) = _
      rw [cnot_prepareConstRead n q c]
      cases c.testBit n <;> rfl

/-- **★★★ THE MASKED CONSTANT READ IS A POPCOUNT.**  One `CX` per set bit of the constant — so
the CX column reads the DATA, not just the width.  This is the whole reason no `112·bits²`-style
constant exists for `CX`. -/
theorem cnot_prepareMaskedConstRead : ∀ (n q N f : Nat),
    countCNOT (sqir_prepareMaskedConstRead n q N f) = bitCountBelow N n
  | 0, _, _, _ => rfl
  | n + 1, q, N, f => by
      show countCNOT (sqir_prepareMaskedConstRead n q N f)
             + countCNOT (cond (N.testBit n) (Gate.CX f (q + 2 * n + 2)) Gate.I) = _
      rw [cnot_prepareMaskedConstRead n q N f]
      show _ = bitCountBelow N n + (if N.testBit n then 1 else 0)
      cases N.testBit n <;> rfl

/-! ## §5. ★★ THE MIDDLE LAYERS, EXACTLY. -/

theorem cnot_condAdd (bits q N f : Nat) :
    countCNOT (sqir_conditionalAddConstGate bits q N f) = 2 * bitCountBelow N bits + 4 * bits := by
  show countCNOT (sqir_prepareMaskedConstRead bits q N f)
         + (countCNOT (cuccaro_n_bit_adder_full bits q)
            + countCNOT (sqir_prepareMaskedConstRead bits q N f)) = _
  rw [cnot_prepareMaskedConstRead, cnot_adder_full]
  omega

theorem cnot_condSub (bits q N f : Nat) :
    countCNOT (sqir_conditionalSubConstGate bits q N f)
      = 2 * bitCountBelow (2 ^ bits - N) bits + 4 * bits :=
  cnot_condAdd bits q (2 ^ bits - N) f

theorem cnot_compareConst (bits q N f : Nat) :
    countCNOT (sqir_style_compareConst_candidate bits q N f) = 4 * bits + 1 := by
  show countCNOT (cuccaro_prepareConstRead bits q (2 ^ bits - N))
         + (countCNOT (cuccaro_maj_chain bits q)
            + (countCNOT (Gate.CX (q + 2 * bits) f)
               + (countCNOT (cuccaro_maj_chain_inv bits q)
                  + countCNOT (cuccaro_prepareConstRead bits q (2 ^ bits - N))))) = _
  rw [cnot_prepareConstRead, cnot_maj_chain, cnot_maj_chain_inv, cnot_CX]
  omega

theorem cnot_ctrlCompare (bits q c ci f : Nat) :
    countCNOT (sqir_controlledCompareConst bits q c ci f)
      = 2 * bitCountBelow (2 ^ bits - c) bits + 4 * bits + 1 := by
  show countCNOT (sqir_prepareMaskedConstRead bits q (2 ^ bits - c) ci)
         + (countCNOT (cuccaro_maj_chain bits q)
            + (countCNOT (Gate.CX (q + 2 * bits) f)
               + (countCNOT (cuccaro_maj_chain_inv bits q)
                  + countCNOT (sqir_prepareMaskedConstRead bits q (2 ^ bits - c) ci)))) = _
  rw [cnot_prepareMaskedConstRead, cnot_maj_chain, cnot_maj_chain_inv, cnot_CX]
  omega

/-- **★★★ THE CONTROLLED MODULAR ADDITION, EXACTLY.**  Three popcounts and a linear term. -/
theorem cnot_ctrlModAdd_candidate (bits q N c ci f : Nat) :
    countCNOT (sqir_style_controlledModAddConst_candidate bits q N c ci f)
      = 2 * bitCountBelow c bits
        + 2 * bitCountBelow (2 ^ bits - N) bits
        + 2 * bitCountBelow (2 ^ bits - c) bits
        + 16 * bits + 3 := by
  show countCNOT (sqir_conditionalAddConstGate bits q c ci)
         + (countCNOT (sqir_style_compareConst_candidate bits q N f)
            + (countCNOT (sqir_conditionalSubConstGate bits q N f)
               + (countCNOT (sqir_controlledCompareConst bits q c ci f)
                  + countCNOT (Gate.CX ci f)))) = _
  rw [cnot_condAdd, cnot_compareConst, cnot_condSub, cnot_ctrlCompare, cnot_CX]
  omega

/-! ## §6. ★★★ THE CLOSED UPPER BOUND.

Each popcount is at most the width (`bitCountBelow_le`), so the data-dependence is bounded even
though it cannot be eliminated. -/

theorem cnot_ctrlModAdd_le (bits q N c ci f : Nat) :
    countCNOT (sqir_style_controlledModAddConst_candidate bits q N c ci f) ≤ 22 * bits + 3 := by
  rw [cnot_ctrlModAdd_candidate]
  have h1 := bitCountBelow_le c bits
  have h2 := bitCountBelow_le (2 ^ bits - N) bits
  have h3 := bitCountBelow_le (2 ^ bits - c) bits
  omega

/-- ...and the gate wrapper, which is the identity at `c = 0`. -/
theorem cnot_ctrlModAdd_gate_le (bits q N c ci f : Nat) :
    countCNOT (sqir_style_controlledModAddConst_gate bits q N c ci f) ≤ 22 * bits + 3 := by
  unfold sqir_style_controlledModAddConst_gate
  split
  · exact Nat.zero_le _
  · exact cnot_ctrlModAdd_le bits q N c ci f

/-! ## §7. ★★★ THE DATA-DEPENDENCE, EXHIBITED.

If the CX column were a function of the width, these two would be equal.  They are not. -/

/-- **★★★ TWO CONSTANTS OF THE SAME WIDTH, DIFFERENT CX COUNTS.**  All-ones costs four `CX`,
zero costs none — so no `f(bits)` can be the CX count, and the exact statement must carry the
popcount.  This is the structural reason the `T` column has a clean `112·bits²` and this one
cannot. -/
theorem cx_column_is_data_dependent :
    countCNOT (sqir_prepareMaskedConstRead 4 0 15 99) = 4
    ∧ countCNOT (sqir_prepareMaskedConstRead 4 0 0 99) = 0
    ∧ countCNOT (sqir_prepareMaskedConstRead 4 0 5 99) = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ...while the `T` column at the same layer is zero regardless, which is exactly why the
Toffoli ladder never had to mention the data. -/
theorem t_column_is_data_blind :
    Gate.tcount (sqir_prepareMaskedConstRead 4 0 15 99) = 0
    ∧ Gate.tcount (sqir_prepareMaskedConstRead 4 0 0 99) = 0 := by
  refine ⟨by decide, by decide⟩

/-- **★ AND THE BOUND IS TIGHT AT THE ALL-ONES CONSTANT** — `bitCountBelow_le` is not slack that
could be removed. -/
theorem bound_is_attained :
    bitCountBelow 15 4 = 4 ∧ bitCountBelow 0 4 = 0 := by
  refine ⟨by decide, by decide⟩

/-! ## §9. ★★★ THE LADDER UP TO `modmult_MCP_gate`.

The swap layers are EXACT (three `CX` per swapped bit, and the T ladder scored them zero); the
constant layers carry the popcount, so they are bounded.  Together they close the CX column of the
multiplier in `bits`. -/

theorem cnot_Gate_shift (off : Nat) : ∀ g : Gate, countCNOT (Gate.shift off g) = countCNOT g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      show countCNOT (Gate.shift off g) + countCNOT (Gate.shift off h) = _
      rw [cnot_Gate_shift off g, cnot_Gate_shift off h]
      rfl

/-- **★ THE SWAP LAYERS, EXACTLY** — three `CX` per bit, and `tcount` scores them zero. -/
theorem cnot_swap_acc_aux (bits : Nat) : ∀ k, countCNOT (modmult_swap_acc_mult_aux bits k) = 3 * k
  | 0 => rfl
  | k + 1 => by
      show countCNOT (modmult_swap_acc_mult_aux bits k)
             + countCNOT (qubit_swap (modmult_target_idx k) (mult_control_idx bits k)) = _
      rw [cnot_swap_acc_aux bits k, cnot_qubit_swap]
      omega

theorem cnot_swap_acc (bits : Nat) : countCNOT (modmult_swap_acc_mult bits) = 3 * bits :=
  cnot_swap_acc_aux bits bits

theorem cnot_reverse_swap_aux (n oa ob : Nat) :
    ∀ k, countCNOT (reverse_register_swap_aux n oa ob k) = 3 * k
  | 0 => rfl
  | k + 1 => by
      show countCNOT (reverse_register_swap_aux n oa ob k)
             + countCNOT (qubit_swap (oa + k) (ob + (n - 1 - k))) = _
      rw [cnot_reverse_swap_aux n oa ob k, cnot_qubit_swap]
      omega

theorem cnot_encode_adapter (bits : Nat) :
    countCNOT (encode_to_mult_adapter bits) = 3 * bits :=
  cnot_reverse_swap_aux bits 0 (bits + mult_control_idx bits 0) bits

/-! ### The constant layers, bounded. -/

theorem cnot_step_le (bits N a j : Nat) :
    countCNOT (modmult_step_gate bits N a j) ≤ 22 * bits + 3 :=
  cnot_ctrlModAdd_gate_le bits 2 N ((a * 2 ^ j) % N) (mult_control_idx bits j) 1

theorem cnot_prefix_le (bits N a : Nat) : ∀ k,
    countCNOT (modmult_prefix_gate bits N a k) ≤ k * (22 * bits + 3)
  | 0 => by simp [modmult_prefix_gate, countCNOT]
  | k + 1 => by
      have h1 := cnot_prefix_le bits N a k
      have h2 := cnot_step_le bits N a k
      show countCNOT (modmult_prefix_gate bits N a k)
             + countCNOT (modmult_step_gate bits N a k) ≤ _
      rw [Nat.succ_mul]
      omega

theorem cnot_const_le (bits N a : Nat) :
    countCNOT (modmult_const_gate bits N a) ≤ bits * (22 * bits + 3) :=
  cnot_prefix_le bits N a bits

/-- **★★ THE IN-PLACE MULTIPLIER**: two constant multipliers and one exact swap. -/
theorem cnot_inplace_le (bits N a ainv : Nat) :
    countCNOT (modmult_inplace_candidate bits N a ainv)
      ≤ 44 * (bits * bits) + 9 * bits := by
  have h1 := cnot_const_le bits N a
  have h2 := cnot_const_le bits N ((N - ainv) % N)
  have hs := cnot_swap_acc bits
  have hexp : bits * (22 * bits + 3) = 22 * (bits * bits) + 3 * bits := by ring
  show countCNOT (modmult_const_gate bits N a)
         + (countCNOT (modmult_swap_acc_mult bits)
            + countCNOT (modmult_const_gate bits N ((N - ainv) % N))) ≤ _
  omega

/-- **★★★ THE CX COLUMN OF THE MODULAR MULTIPLIER, CLOSED IN `bits`.**  Two adapters at `3·bits`
each, the shifted in-place multiplier in between.  Together with `modmult_ccxCount = 16·bits²`
this is the complete gate census the oracle formula consumes. -/
theorem cnot_MCP_le (bits N a ainv : Nat) :
    countCNOT (modmult_MCP_gate bits N a ainv) ≤ 44 * (bits * bits) + 15 * bits := by
  have hin := cnot_inplace_le bits N a ainv
  have hsh := cnot_Gate_shift bits (modmult_inplace_candidate bits N a ainv)
  have ha := cnot_encode_adapter bits
  show countCNOT (encode_to_mult_adapter bits)
         + (countCNOT (Gate.shift bits (modmult_inplace_candidate bits N a ainv))
            + countCNOT (encode_to_mult_adapter bits)) ≤ _
  omega

/-! ## §10. ★★★ THE CONTROLLED BODY, AND THE ORACLE.

`OracleGateCensus.ccxCount_ctrlAnc` prices a control at `#CX + 3·#CCX`.  With §9's `#CX` bound and
`modmult_ccxCount`'s exact `16·bits²`, one controlled modular multiplication costs at most
`44·bits² + 15·bits + 48·bits²  =  92·bits² + 15·bits` Toffolis. -/

theorem controlled_body_toffoli_le (bits N a ainv : Nat)
    (hccx : FormalRV.QEC.Parametric.GateCensus.ccxCount (modmult_MCP_gate bits N a ainv)
      = 16 * bits ^ 2) :
    FormalRV.QEC.Parametric.GateCensus.cxCount (modmult_MCP_gate bits N a ainv)
        + 3 * FormalRV.QEC.Parametric.GateCensus.ccxCount (modmult_MCP_gate bits N a ainv)
      ≤ 92 * (bits * bits) + 15 * bits := by
  have hcx := cnot_MCP_le bits N a ainv
  have hsq : (16 : Nat) * bits ^ 2 = 16 * (bits * bits) := by ring
  rw [cxCount_eq_countCNOT, hccx, hsq]
  omega

/-! ## §11. THE GATE. -/

#verify_clean cxCount_eq_countCNOT
#verify_clean cnot_CX
#verify_clean cnot_MAJ
#verify_clean cnot_MAJ_inv
#verify_clean cnot_UMA
#verify_clean cnot_qubit_swap
#verify_clean cnot_maj_chain
#verify_clean cnot_maj_chain_inv
#verify_clean cnot_uma_chain_reverse
#verify_clean cnot_adder_full
#verify_clean cnot_prepareConstRead
#verify_clean cnot_prepareMaskedConstRead
#verify_clean cnot_condAdd
#verify_clean cnot_condSub
#verify_clean cnot_compareConst
#verify_clean cnot_ctrlCompare
#verify_clean cnot_ctrlModAdd_candidate
#verify_clean cnot_ctrlModAdd_le
#verify_clean cnot_ctrlModAdd_gate_le
#verify_clean cx_column_is_data_dependent
#verify_clean t_column_is_data_blind
#verify_clean bound_is_attained
#verify_clean cnot_Gate_shift
#verify_clean cnot_swap_acc_aux
#verify_clean cnot_swap_acc
#verify_clean cnot_reverse_swap_aux
#verify_clean cnot_encode_adapter
#verify_clean cnot_step_le
#verify_clean cnot_prefix_le
#verify_clean cnot_const_le
#verify_clean cnot_inplace_le
#verify_clean cnot_MCP_le
#verify_clean controlled_body_toffoli_le

end FormalRV.Audit.CainXu2026.CXLadder
