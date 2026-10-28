import FormalRV.Descent.Passes.TraceNorm

/-!
# The meaning of `within ||Tr_anc(.)||_1 <= E`

A QParamSpecPPM row compiled through the pass chain reads

    ensures   A  within ||Tr_anc(.)||_1 <= E
    outcomes  Pr[ P ] ≥ q - E

(`FormalRV/QParamSpecPPM/Surface/TraceNormSurface.lean` reads it).  `TraceNormRow` is its meaning for a channel `C`
on a machine whose data wires lie below `D` and whose fresh resources are `pool`.  From every valid
input `ρ` meeting `assumes`, with the fresh resources clean:

* there is a valid `σ` meeting `ensures` with `‖Tr_anc (C(ρ) − σ)‖₁ ≤ E`, where `anc` is the wires
  from `D` on (the ancillas and records the program allocates) and `‖·‖₁` is the trace norm
  (`TraceNorm.lean`);
* `C(ρ)` meets the `outcomes` clause itself, whose bounds are the exact row's relaxed by `E`
  (`widen`): `≥ q` becomes `≥ q - E`, `≤ q` becomes `≤ q + E`, and `= q` becomes both.

`traceNormRow_of` derives the row from the pass chain's approximate contract, with no dimension
factor on either bound.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open scoped ComplexOrder

variable {dim : Nat}

/-- The number a parsed bound denotes: the real part of its value; an absent bound is `0`. -/
noncomputable def boundValue (de : DefEnv) (fuel : Nat) (c : Ctx) : Option SExpr → ℝ
  | none => 0
  | some e => (SExpr.evalF de fuel c e).re

/-- A probability bound relaxed by `E`: lower bounds lowered, upper bounds raised. -/
def widenCmp (E : SExpr) (mk : CmpOp → SExpr → Outcomes) (op : CmpOp) (q : SExpr) : Outcomes :=
  match op with
  | .ge => mk .ge (.sub q E)
  | .gt => mk .gt (.sub q E)
  | .le => mk .le (.add q E)
  | .lt => mk .lt (.add q E)
  | .eq => .and (mk .ge (.sub q E)) (mk .le (.add q E))
  | .ne => mk .ne q

/-- The outcomes an approximate program states: every bound of the exact row relaxed by `E`. -/
def widen (E : SExpr) : Outcomes → Outcomes
  | .none => .none
  | .prCmp band val op q => widenCmp E (.prCmp band val) op q
  | .prPred pr op q => widenCmp E (.prPred pr) op q
  | .and l r => .and (widen E l) (widen E r)

/-- No `≠` bound: a probability known up to `E` refutes no single value. -/
def NoNe : Outcomes → Prop
  | .none => True
  | .prCmp _ _ op _ => op ≠ .ne
  | .prPred _ op _ => op ≠ .ne
  | .and l r => NoNe l ∧ NoNe r

theorem relR_widen {op : CmpOp} (hop : op ≠ .ne) {p x q e ε : ℝ} (hp : CmpOp.relR op p q)
    (hx : |x - p| ≤ ε) (hε : ε ≤ e) :
    match op with
    | .ge => CmpOp.relR .ge x (q - e)
    | .gt => CmpOp.relR .gt x (q - e)
    | .le => CmpOp.relR .le x (q + e)
    | .lt => CmpOp.relR .lt x (q + e)
    | .eq => CmpOp.relR .ge x (q - e) ∧ CmpOp.relR .le x (q + e)
    | .ne => True := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  cases op <;> simp only [CmpOp.relR] at hp ⊢ <;>
    first | exact absurd rfl hop | exact ⟨by linarith, by linarith⟩ | linarith

/-- **A probability within `ε` of the exact bound meets the relaxed bound.** -/
theorem widen_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (E : SExpr) {ε : ℝ}
    (hε : ε ≤ (SExpr.evalF de fuel c E).re) (ρ : DensityMat dim) :
    ∀ o : Outcomes, NoNe o → outcomesWithin de fuel c dim ε ρ o →
      outcomesHolds de fuel c dim ρ (widen E o)
  | .none, _, _ => trivial
  | .prCmp band val op q, hne, ⟨p, hp, hx⟩ => by
      have h := relR_widen hne hp hx hε
      cases op <;> simp only [widen, widenCmp, outcomesHolds, SExpr.evalF, Complex.sub_re,
        Complex.add_re] at h ⊢
      all_goals first | exact h | exact absurd rfl hne
  | .prPred pr op q, hne, ⟨p, hp, hx⟩ => by
      have h := relR_widen hne hp hx hε
      cases op <;> simp only [widen, widenCmp, outcomesHolds, SExpr.evalF, Complex.sub_re,
        Complex.add_re] at h ⊢
      all_goals first | exact h | exact absurd rfl hne
  | .and l r, hne, hw =>
      ⟨widen_holds de fuel c E hε ρ l hne.1 hw.1, widen_holds de fuel c E hε ρ r hne.2 hw.2⟩

theorem TraceNormLe.mono {A : Square dim} {ε ε' : ℝ} (h : TraceNormLe A ε) (hε : ε ≤ ε') :
    TraceNormLe A ε' :=
  ⟨h.1, h.2.trans hε⟩

/-- **`ensures A within ||Tr_anc(.)||_1 <= E`, with the row's `outcomes`**, for the channel `C`
with data below `D` and fresh resources `pool`. -/
def TraceNormRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (E : Option SExpr) (C : BaseCom dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      (∃ σ : DensityMat dim, ValidState σ ∧ StateAssertionHolds de fuel c dim b.ensures σ ∧
        TraceNormLe (forgetRest dim (ancWires D dim) (c_eval C ρ - σ))
          (boundValue de fuel c E)) ∧
      outcomesHolds de fuel c dim (c_eval C ρ) b.outcomes

/-- **The approximate contract states the row.**  `src` is the exact row the pass chain
transports; the printed row has its `assumes` and `ensures`, and its outcomes relaxed by `Eo`.
Both printed bounds must be at least the error, and the outcome records must be data wires. -/
theorem traceNormRow_of {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D : Nat}
    {pool : List Nat} {ε : ℝ} {C : BaseCom dim} {E : Option SExpr} {Eo : SExpr}
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen Eo src.outcomes) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c D src.outcomes)
    (hE : ε ≤ boundValue de fuel c E) (hEo : ε ≤ (SExpr.evalF de fuel c Eo).re) :
    TraceNormRow row de fuel c dim D pool E C := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm hcl
  have hH : (c_eval C ρ - σ).IsHermitian :=
    (c_eval_isHermitian C hv.1.isHermitian).sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, he ▸ hpost.1, ((dClose_iff_traceNormLe hH ε).mp hclose).mono hE⟩, ?_⟩
  rw [ho]
  exact widen_holds de fuel c Eo hEo _ _ hne (h.outcomes hdim hd ρ hv hassm hcl)

#verify_clean widen_holds
#verify_clean traceNormRow_of

end FormalRV.Descent.Passes
