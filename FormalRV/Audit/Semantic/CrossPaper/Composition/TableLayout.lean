import FormalRV.Audit.Semantic.Shared.Composition.TableLayout

/-!
# The address-window stride and table word bound of both lookup programs

GidneyEkera2021's and CainXu2026's parsed top `requires` fix the subtable stride `2^(wExp + wMul)`
(`ge_requires_address_stride`, `cx_requires_address_stride`), reject the earlier witness that used the output
width as the stride (`ge_historical_witness_rejected`, `cx_historical_witness_rejected`), and bound the
accessed table words by `W` output bits (`ge_requires_table_word_bound`, `cx_requires_table_word_bound`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.TableLayout

open FormalRV.QParamSpec.QParamSpec

qparmspec_def geTop from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "ge2021Ideal"
qparmspec_def cxTop from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cainxu2026"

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

#verify_clean FormalRV.Audit.TableLayout.ge_requires_address_stride
#verify_clean FormalRV.Audit.TableLayout.cx_requires_address_stride
#verify_clean FormalRV.Audit.TableLayout.ge_historical_witness_rejected
#verify_clean FormalRV.Audit.TableLayout.cx_historical_witness_rejected
#verify_clean FormalRV.Audit.TableLayout.ge_requires_table_word_bound
#verify_clean FormalRV.Audit.TableLayout.cx_requires_table_word_bound

end FormalRV.Audit.TableLayout
