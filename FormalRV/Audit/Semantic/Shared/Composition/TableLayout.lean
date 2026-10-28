import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Address-window table strides

A lookup that concatenates the exponent and multiplication windows to address `T` has subtables of
length `2^(wExp + wMul)` (`strideClause`); `W` counts output bits, independent of the address width
(`output_width_stride_can_overlap`), and the accessed entries must fit in `W` bits (`tableWordBound`).
`separate_subtable_addresses`: subtables at that stride do not overlap. The two lookup programs' parsed
`requires` are checked against these clauses in `Audit/Semantic/CrossPaper/Composition/TableLayout`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.TableLayout

open FormalRV.QParamSpec.QParamSpec

def strideClause : SProp' :=
  .cmp .eq (.var "tSize") ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))

/-- The contiguous table region contains two passes for every multiplication and source window. -/
def tableWordBound : SProp' :=
  .allLt "a" ((((SExpr.lit 2).mul (.var "numMults")).mul (.var "numWinMul")).mul
    (.var "tSize"))
    (.cmp .lt (.idx "T" (.var "a")) ((SExpr.lit 2).pow (.var "W")))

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

#verify_clean FormalRV.Audit.TableLayout.separate_subtable_addresses
#verify_clean FormalRV.Audit.TableLayout.output_width_stride_can_overlap

end FormalRV.Audit.TableLayout
