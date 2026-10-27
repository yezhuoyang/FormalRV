import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Address-window table strides

Both lookup programs concatenate the exponent and multiplication windows to address `T`.
The subtable length is therefore `2^(wExp + wMul)`. `W` counts output bits and is independent
of the address width. These pins read the corrected top preconditions from the source files.
The accessed entries must also fit the `W` output bits, as required by the existing QROM leaf.
These constraints do not supply the missing modular or phase-correction contents of the tables.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.TableLayout

open FormalRV.QParamSpec.QParamSpec

qparmspec_def geTop from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "ge2021Ideal"
qparmspec_def cxTop from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cainxu2026"

def strideClause : SProp' :=
  .cmp .eq (.var "tSize") ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))

/-- The contiguous table region contains two passes for every multiplication and source window. -/
def tableWordBound : SProp' :=
  .allLt "a" ((((SExpr.lit 2).mul (.var "numMults")).mul (.var "numWinMul")).mul
    (.var "tSize"))
    (.cmp .lt (.idx "T" (.var "a")) ((SExpr.lit 2).pow (.var "W")))

theorem ge_requires_address_stride (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c geTop.requires) :
    SProp'.holds de fuel c strideClause := by
  unfold geTop at hreq
  simp only [strideClause, SProp'.holds] at hreq ⊢
  tauto

theorem cx_requires_address_stride (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c cxTop.requires) :
    SProp'.holds de fuel c strideClause := by
  unfold cxTop at hreq
  simp only [strideClause, SProp'.holds] at hreq ⊢
  tauto

/-- Any context with the old GE cost witness's window and stride values fails the current top.
This uses the parsed precondition, independently of the historical cost proof. -/
theorem ge_historical_witness_rejected (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hExp : c.lookupVar "wExp" = 2) (hMul : c.lookupVar "wMul" = 2)
    (hSize : c.lookupVar "tSize" = 4) :
    ¬ SProp'.holds de fuel c geTop.requires := by
  intro hreq
  have h := ge_requires_address_stride de fuel c hreq
  norm_num [strideClause, SProp'.holds, CmpOp.rel, SExpr.evalF,
    hExp, hMul, hSize, toI] at h

/-- Any context with the old Cain–Xu cost witness's window and stride values fails the current top.
No other scalar, table, or layout value can repair this stride contradiction. -/
theorem cx_historical_witness_rejected (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hExp : c.lookupVar "wExp" = 1) (hMul : c.lookupVar "wMul" = 2)
    (hSize : c.lookupVar "tSize" = 2) :
    ¬ SProp'.holds de fuel c cxTop.requires := by
  intro hreq
  have h := cx_requires_address_stride de fuel c hreq
  norm_num [strideClause, SProp'.holds, CmpOp.rel, SExpr.evalF,
    hExp, hMul, hSize, toI] at h

theorem ge_requires_table_word_bound (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c geTop.requires) :
    SProp'.holds de fuel c tableWordBound := by
  unfold geTop at hreq
  simp only [tableWordBound, SProp'.holds] at hreq ⊢
  tauto

theorem cx_requires_table_word_bound (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c cxTop.requires) :
    SProp'.holds de fuel c tableWordBound := by
  unfold cxTop at hreq
  simp only [tableWordBound, SProp'.holds] at hreq ⊢
  tauto

/-- Every address in an earlier subtable precedes every address in a later one. -/
theorem separate_subtable_addresses (wExp wMul s t a b : Nat)
    (hst : s < t) (ha : a < 2 ^ (wExp + wMul)) :
    s * 2 ^ (wExp + wMul) + a < t * 2 ^ (wExp + wMul) + b := by
  have hs := Nat.mul_le_mul_right (2 ^ (wExp + wMul)) (Nat.succ_le_of_lt hst)
  simp only [Nat.succ_mul] at hs
  omega

/-- The former output-width stride allowed two different subtable addresses to coincide. -/
theorem output_width_stride_can_overlap :
    (0 : Nat) * 2 ^ 1 + 2 = 1 * 2 ^ 1 + 0 ∧ 2 < 2 ^ (1 + 1) := by decide

#verify_clean FormalRV.Audit.TableLayout.ge_requires_address_stride
#verify_clean FormalRV.Audit.TableLayout.cx_requires_address_stride
#verify_clean FormalRV.Audit.TableLayout.ge_historical_witness_rejected
#verify_clean FormalRV.Audit.TableLayout.cx_historical_witness_rejected
#verify_clean FormalRV.Audit.TableLayout.ge_requires_table_word_bound
#verify_clean FormalRV.Audit.TableLayout.cx_requires_table_word_bound
#verify_clean FormalRV.Audit.TableLayout.separate_subtable_addresses
#verify_clean FormalRV.Audit.TableLayout.output_width_stride_can_overlap

end FormalRV.Audit.TableLayout
