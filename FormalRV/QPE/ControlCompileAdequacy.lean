import FormalRV.Core.ControlCompile
import FormalRV.QPE.ControlledGates
import FormalRV.Resource.UComCount
import FormalRV.Resource.ControlCount
import FormalRV.Verifier.ProofGate

/-!
# Adequacy of the control compiler on the wire footprint

This module restates the adequacy of the control compiler `BaseUCom.control` in the `q ∉ u.support`
form that `Core/ControlCompile` exports: for a well-typed body `u`,
`uc_eval (control q u) = pad_u dim q proj0 + pad_u dim q proj1 * uc_eval u`
(`control_compile_adequate`), reusing `uc_eval_control_eq_proj_decomp` from `ControlledGates`, with
an instance showing that the hypotheses are satisfiable. It proves that the hand-written
controlled-phase route `BaseUCom.controlled_Rz` has the same semantics as the compiled route
`control q (Rz λ t)` (`controlled_Rz_eq_control_route`), and counts three one-qubit rotations and
two CNOTs in the emitted route (`oneQCountU_framework_controlled_Rz`,
`cnotCountU_framework_controlled_Rz`). Its `#verify_clean` gates cover the compiler surface, this
adequacy result and the costs of `Resource/ControlCount`.

## What is reused

The compiler (`Core/UnitaryOps.lean`: `seq` to the sequence of controls, `R` to the ABC
decomposition `controlled_R` with the control-wire phase, CNOT to the proved CCX) and its adequacy
proof `uc_eval_control_eq_proj_decomp` (hypotheses `q < dim`, `is_fresh q c`, `WellTyped dim c`)
are reused, not re-derived. §1 converts freshness through `not_mem_support_iff_is_fresh`. In §2,
`BaseUCom.controlled_Rz` is definitionally the term `Circ.toBaseCom` emits for `.ctrl q (.Rz t k)`
(`Shor/Program/GateLangLower.lean`), so the special arm is subsumed by the general compiler: one
convention, not two. §3 records the counts of both routes.

## The `crzCost` pricing finding

`crzCost k` (`QParam/GateLang.lean`, the `n = 1` arm of `Circ.costN?`) prices a singly-controlled
`Rz _ k` as two rotations at index `k+1` plus two Cliffords, citing
`CRz(θ) = Rz(θ/2)·CX·Rz(-θ/2)·CX`. That identity holds for the symmetric (det-1) Rz only; the
language's `Rz q k` is the asymmetric phase gate `diag(1, e^{-iπ/2^k})`, and both real routes emit
three phase rotations at index `k+1` plus two CNOTs:

- the emitted arm `Rz(λ/2) q ; CX ; Rz(-λ/2) t ; CX ; Rz(λ/2) t`, whose first rotation is the
  control-wire phase that the symmetric convention does not need
  (`oneQCountU_framework_controlled_Rz`);
- the general compiler `control q (Rz λ t)`, 4 R + 2 CNOT (`oneQCountU_controlled_R`), the fourth
  being the degenerate identity rotation `R 0 0 0` of the ABC scheme.

So `costN?` at `n = 1` undercounts every controlled phase by one rotation at index `k+1`; at
`k = 0` it prices `{cliff := 3}` (the H·CX·H route) while the emitted term is three S-class phase
gates and two CX, five Cliffords. The finding is reported here, not fixed.
-/

namespace FormalRV.SQIRPort

open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1 — Adequacy against the wire footprint -/

/-- **CONTROL-COMPILER ADEQUACY** (support phrasing).  For a well-typed body
    `u` and a control wire `q` outside `u`'s wire footprint,

        uc_eval (control q u) = |0⟩⟨0|_q ⊗ I + |1⟩⟨1|_q ⊗ uc_eval u

    in the repo's projector vocabulary (`pad_u q proj0 + pad_u q proj1 * ·`).
    Consumes the shipped induction `uc_eval_control_eq_proj_decomp`
    (`uc_eval_control_eq_proj_decomp` in `FormalRV/QPE/ControlledGates.lean`) through the bridge
    `not_mem_support_iff_is_fresh`; the `q ∉ u.support` hypothesis is
    load-bearing — `Framework.control_formula_fails_on_support_wire`
    (Core/ControlCompile.lean) exhibits its failure at `q ∈ u.support`. -/
theorem control_compile_adequate {dim : Nat} (q : Nat) (u : BaseUCom dim)
    (hq : q < dim) (hsupp : q ∉ u.support) (hwt : UCom.WellTyped dim u) :
    uc_eval (control q u)
      = pad_u dim q proj0 + pad_u dim q proj1 * uc_eval u :=
  uc_eval_control_eq_proj_decomp q u hq
    ((not_mem_support_iff_is_fresh q u).mp hsupp) hwt

/-- The adequacy hypotheses are SATISFIABLE on a named circuit (the theorem is
    not vacuously true): control wire 2 over `CNOT 0 1` in a 3-qubit system. -/
example :
    uc_eval (control 2 (CNOT 0 1) : BaseUCom 3)
      = pad_u 3 2 proj0 + pad_u 3 2 proj1 * uc_eval (CNOT 0 1 : BaseUCom 3) :=
  control_compile_adequate 2 (CNOT 0 1) (by norm_num)
    (by simp [BaseUCom.CNOT])
    (UCom.WellTyped.app2 (by norm_num) (by norm_num) (by norm_num))

/-! ## §2 — The hand-written controlled-phase arm is subsumed -/

/-- **One convention, not two.**  The hand-written 5-gate controlled-phase
    route (`Framework.BaseUCom.controlled_Rz` — definitionally the term the
    frozen lowering emits for `.ctrl q (.Rz t k)`, `Shor/Program/GateLangLower.lean`)
    has EXACTLY the semantics of the general compiled route
    `control q (Rz λ t)`; both equal `pad_ctrl q t (rotation 0 0 λ)`.
    Syntactically they differ (3 Rz + 2 CNOT vs 4 R + 2 CNOT with a
    degenerate identity rotation, and the `C` rotation ordered before the
    first CNOT); semantically the special arm is an instance of the general
    compiler. -/
theorem controlled_Rz_eq_control_route {dim : Nat} (q t : Nat)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim)
      = uc_eval (control q (BaseUCom.Rz lam t)) := by
  have h1 : uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim)
      = pad_ctrl dim q t (rotation 0 0 lam) := by
    show uc_eval (SQIRPort.controlled_Rz q t lam : BaseUCom dim) = _
    exact uc_eval_controlled_Rz_eq_pad_ctrl q t hq ht hqt lam
  have h2 : uc_eval (control q (BaseUCom.Rz lam t) : BaseUCom dim)
      = pad_ctrl dim q t (rotation 0 0 lam) :=
    uc_eval_control_app1_R_eq_pad_ctrl q t hq ht hqt 0 0 lam
  rw [h1, h2]

/-! ## §3 — Counts of the two routes (the `costN?` finding's Lean-checked
    numbers; the finding itself is stated in the module docstring). -/

/-- The emitted ctrl-phase arm carries THREE one-qubit rotations… -/
@[simp] theorem oneQCountU_framework_controlled_Rz {dim : Nat}
    (q t : Nat) (lam : ℝ) :
    Resource.oneQCountU (BaseUCom.controlled_Rz q t lam : BaseUCom dim) = 3 := rfl

/-- …and two CNOTs (so `crzCost`'s 2-rotation pricing is one rotation short
    of the emitted circuit). -/
@[simp] theorem cnotCountU_framework_controlled_Rz {dim : Nat}
    (q t : Nat) (lam : ℝ) :
    Resource.cnotCountU (BaseUCom.controlled_Rz q t lam : BaseUCom dim) = 2 := rfl

end FormalRV.SQIRPort

/-! ## Verification gates — every deliverable of the control-compiler lane,
    plus the reused keystones it consumes (kernel axiom set inspected;
    `sorry` / custom axioms fail the build). -/

-- §A  the compiler surface (Core/ControlCompile.lean)
#verify_clean FormalRV.Framework.not_mem_support_iff_is_fresh
#verify_clean FormalRV.Framework.control_X_ne_X
#verify_clean FormalRV.Framework.control_CNOT_eq_CCX
#verify_clean FormalRV.Framework.control_formula_fails_on_support_wire
#verify_clean FormalRV.Framework.witness_wire_mem_support

-- §B  adequacy (this file) + the reused keystones it consumes
#verify_clean FormalRV.SQIRPort.control_compile_adequate
#verify_clean FormalRV.SQIRPort.controlled_Rz_eq_control_route
#verify_clean FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp
#verify_clean FormalRV.SQIRPort.uc_eval_controlled_R_eq_pad_ctrl
#verify_clean FormalRV.Framework.f_to_vec_CCX_proved

-- §C  costs (Resource/ControlCount.lean)
#verify_clean FormalRV.Resource.oneQCountU_controlled_R
#verify_clean FormalRV.Resource.cnotCountU_controlled_R
#verify_clean FormalRV.Resource.gateCountU_controlled_R
#verify_clean FormalRV.Resource.oneQCountU_CCX
#verify_clean FormalRV.Resource.cnotCountU_CCX
#verify_clean FormalRV.Resource.gateCountU_CCX
#verify_clean FormalRV.Resource.oneQCountU_control
#verify_clean FormalRV.Resource.cnotCountU_control
#verify_clean FormalRV.Resource.gateCountU_control
#verify_clean FormalRV.Resource.gateCountU_pos
#verify_clean FormalRV.Resource.gateCountU_control_gt
#verify_clean FormalRV.Resource.control_ne_self
#verify_clean FormalRV.Resource.cnotCountU_control_H
#verify_clean FormalRV.Resource.oneQCountU_control_H
#verify_clean FormalRV.Resource.gateCountU_control_CNOT
#verify_clean FormalRV.SQIRPort.oneQCountU_framework_controlled_Rz
#verify_clean FormalRV.SQIRPort.cnotCountU_framework_controlled_Rz
