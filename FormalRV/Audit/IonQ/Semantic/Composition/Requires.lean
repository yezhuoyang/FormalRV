import FormalRV.Audit.IonQ.Semantic.Composition.Contracts
import FormalRV.QParamSpec.Basis.Rail.NatValues

/-!
# The top `requires` of `ionq`, the clauses the source proof reads

`IqReq`: the windows after the first are no wider than the first (`wWin ≤ w0`, so the `w0`
window wires hold every window), the wires and
records fit the dimension, the readout has at least one bit more than the first scalar's `nb + 1`
and at most twice as many, the group order and the bound's denominator are positive.
`iq_req_of_requires` reads them off the parsed `requires`, clause by clause; `IqReq.layout` puts
them in the layout's terms.  The other clauses of the `requires` constrain the arithmetic's
parameters and record budgets; the callees' contracts will read them.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace FormalRV.Audit.IonQ.Driver

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)

/-- **The clauses of the top `requires` the source proof reads.** -/
structure IqReq (v : String → Nat) : Prop where
  ww : v "wWin" ≤ v "w0"
  fit : 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + 2 ^ v "w0" + v "nWin" * v "bAff" + v "w0" +
    v "nWin" * v "wWin" ≤ v "dim"
  n2 : v "nb" + 2 ≤ v "w0" + v "nWin" * v "wWin"
  n1 : v "w0" + v "nWin" * v "wWin" ≤ 2 * v "nb" + 2
  ord : 1 ≤ v "ordR"
  den : 1 ≤ v "pGoodDen"

/-- **The parsed `requires` gives the clauses.** -/
theorem iq_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds iqDefs F c iqTop.requires) : IqReq v := by
  have h := hreq
  unfold iqTop at h
  simp only [SProp'.holds] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, h35, -, -, -, -, -, h41, h42, h43, h44, h45⟩ := h
  have x (s : String) := valN_var iqDefs F c s (v s) (hv s)
  have hNE : SExpr.evalF iqDefs F c (.add (.var "w0") (.mul (.var "nWin") (.var "wWin"))) =
      ((v "w0" + v "nWin" * v "wWin" : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (x "w0") (evalF_mul_nat _ _ _ _ _ _ _ (x "nWin") (x "wWin"))
  refine ⟨le_of_holds _ _ _ _ _ _ _ (x "wWin") (x "w0") h35, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _
            (evalF_add_nat _ _ _ _ _ _ _
              (evalF_add_nat _ _ _ _ _ _ _
                (evalF_add_nat _ _ _ _ _ _ _
                  (evalF_add_nat _ _ _ _ _ _ _
                    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (x "nb"))
                    (evalF_lit_any _ _ _ 10))
                  (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "gM")))
                (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "w0")))
              (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (x "w0")))
            (evalF_mul_nat _ _ _ _ _ _ _ (x "nWin") (x "bAff")))
          (x "w0"))
        (evalF_mul_nat _ _ _ _ _ _ _ (x "nWin") (x "wWin")))
      (x "dim") h41
  · exact le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x "nb") (evalF_lit_any _ _ _ 2)) hNE h42
  · exact le_of_holds _ _ _ _ _ _ _ hNE
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "nb")) (evalF_lit_any _ _ _ 2))
      h43
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) (x "ordR") h44
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) (x "pGoodDen") h45

/-- The clauses in the layout's terms: the readout's records fit the dimension, and the two
registers are of `nb + 1` and at least one, at most `nb + 1`, bits. -/
theorem IqReq.layout {v : String → Nat} (R : IqReq v) :
    iqR0 v + iqNE v ≤ v "dim" ∧ v "nb" + 2 ≤ iqNE v ∧ iqNE v ≤ 2 * (v "nb" + 1) := by
  have h1 := Nat.one_le_two_pow (n := v "w0")
  refine ⟨?_, R.n2, by have := R.n1; show v "w0" + v "nWin" * v "wWin" ≤ _; omega⟩
  show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + (2 ^ v "w0" - 1 + v "nWin" * v "bAff") +
    (v "w0" + v "nWin" * v "wWin") ≤ v "dim"
  have := R.fit
  omega

#verify_clean iq_req_of_requires
#verify_clean IqReq.layout

end FormalRV.Audit.IonQ.Driver
