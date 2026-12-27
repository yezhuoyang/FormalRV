import FormalRV.QParamSpec.Basis.MeasBasis
import FormalRV.Verifier.ProofGate

/-!
# Record reuse under the XOR measurement lowering

This module is a regression check for persistent-record allocation: the lowering of a measurement into a
record slot XORs into the record and does not overwrite a record left by an earlier iteration.
`write_is_existing_lowering` identifies the local record write with that lowering, `repeated_one_cancels`
shows that two measurements with outcome one cancel in a reused record, and `two_writes_lose_the_record`
gives the smallest concrete witness, which starts with data one and record zero and ends unchanged.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareRecordReuse
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisMeasBasis

private noncomputable def write (dim q r : Nat) : BaseCom dim :=
  Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip

/-- This is exactly the existing lowering of a measurement into a record slot. -/
theorem write_is_existing_lowering (aenv : ArrEnv) (env : VarEnv) (dim q r : Nat) :
    (Circ.measure (.lit q) (.lit r)).toBaseCom aenv dim env 0 = some (write dim q r) := by
  simp [Circ.toBaseCom, nexpr_eval, write]

/-- Two measurements with outcome one cancel in a reused record. -/
theorem repeated_one_cancels (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (hqr : q ≠ r) (f : BasisFn) (hf : f q = true) :
    c_eval (Com.useq (write dim q r) (write dim q r)) (pureOf dim f) = pureOf dim f := by
  change c_eval (write dim q r) (c_eval (write dim q r) (pureOf dim f)) = _
  unfold write
  rw [c_eval_meas_pure dim q hq, ite_eq_left hf, c_eval_x_pure dim r hr,
    c_eval_meas_pure dim q hq]
  have hq' : update f r (!f r) q = true := by simpa [update, hqr, Ne.symm hqr] using! hf
  rw [ite_eq_left hq', c_eval_x_pure dim r hr]
  congr 1
  funext n
  by_cases hn : n = r
  · subst n; simp [update]
  · simp [update, hn]

/-- The smallest concrete witness starts with data one and record zero and ends unchanged. -/
theorem two_writes_lose_the_record :
    let f : BasisFn := fun n ↦ n == 0
    f 0 = true ∧ f 1 = false ∧
      c_eval (Com.useq (write 2 0 1) (write 2 0 1)) (pureOf 2 f) = pureOf 2 f := by
  refine ⟨rfl, rfl, ?_⟩
  exact repeated_one_cancels 2 0 1 (by omega) (by omega) (by omega) _ rfl

#verify_clean write_is_existing_lowering
#verify_clean repeated_one_cancels
#verify_clean two_writes_lose_the_record
end FormalRV.Audit.Gidney2025.HoareRecordReuse
