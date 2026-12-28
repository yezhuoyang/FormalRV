import FormalRV.Audit.Beverland2022.Semantic.Bindings.ArithmeticTransport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Coset
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.HoldCtrl
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Prefix

/-!
# Coherent coset preparation in the Beverland source

The actual imported calls satisfy the existing coherent coset contract, including arbitrary
spectator amplitudes. The second preparation therefore preserves the already prepared first
register. Geometry and canonical inverse bounds are explicit inputs, not assumed correctness.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open scoped BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.QParamSpec.GenvCongr
open FormalRV.Audit.SharedGadgets.FullState (cosetBinds CosetGeom prepZeroN)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs newCoset)
open FormalRV.Audit.Shared.FullState (hadS)

qparmspec_def bvCoset from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
  for "cosetPrepFromZero"

/-- The preparation contract is the existing coherent contract, including its spectators. -/
theorem beverland_coset_contract : bvCoset = newCoset := rfl

/-- Surface record zero is embedded after all quantum wires by the existing parser. -/
theorem beverland_main_record_base :
    bvProgram = Circ.call "bvRecycled" [.add (.var "ctrl") (.lit 1)]
      (MapExpr.gen (.var "#i")) := rfl

/-- The complete coherent preparation row holds for the parsed Beverland call. -/
theorem beverland_coset_parsedCall (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block bvCoset bvDefs (F + 5) c dim C := by
  obtain ⟨C, hl, hr⟩ := FormalRV.Audit.GidneyEkera2021.FullState.coset_parsedCall
    F dim bits cm N Ninv k reg acc add c hc aenv env venv
  refine ⟨C, ?_, ?_⟩
  · rw [beverland_arithmetic_elab aenv (F + 20) env _ (by
      simp [callNames, resolved, isRev, revMark, importedArithmeticNames])]
    exact hl
  · simpa only [beverland_coset_contract, beverland_arithmetic_definitions] using! hr

/-- The parsed call's channel prepares every coset branch coherently, with spectators intact. -/
theorem beverland_coset_action (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit k, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ PairAction C (fun z => prepZeroN bits reg acc add z)
        (fun z => hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
          word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) := by
  obtain ⟨C, hl, hr⟩ := beverland_coset_parsedCall
    F dim bits cm N Ninv k reg acc add c hc aenv env venv
  refine ⟨C, hl, ?_⟩
  apply FullState.coset_rowAction F dim bits cm N Ninv k reg acc add c hc G C
  simpa only [beverland_coset_contract, beverland_arithmetic_definitions] using! hr

#verify_clean beverland_main_record_base
#verify_clean beverland_coset_parsedCall
#verify_clean beverland_coset_action

/-- The two actual preparation calls followed by the source's control flip prepare the
joint coset state. In particular the second call preserves the first call's coherence. -/
theorem beverland_preparation_action (F dim bits cm N Ninv pb wb acc add ctrl : Nat)
    (c₁ c₂ : Ctx)
    (hc₁ : Binds c₁ (cosetBinds dim bits cm N Ninv 1 pb acc add))
    (hc₂ : Binds c₂ (cosetBinds dim bits cm N Ninv 0 wb acc add))
    (G₁ : CosetGeom dim bits cm N Ninv 1 pb acc add)
    (G₂ : CosetGeom dim bits cm N Ninv 0 wb acc add)
    (hpw : pb + bits ≤ wb) (hwa : wb + bits ≤ acc)
    (hac : acc + bits ≤ add) (hctrl : add + bits + 1 ≤ ctrl) (hcd : ctrl < dim)
    (hj : ∀ j, j < 2 ^ cm → 1 + j * N < 2 ^ bits)
    (hj' : ∀ j, j < 2 ^ cm → j * N < 2 ^ bits)
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C₁ C₂ : BaseCom dim,
      (elabAt bvGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit 1, GExpr.lit pb, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C₁ ∧
      (elabAt bvGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit 0, GExpr.lit wb, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C₂ ∧
      c_eval (Com.useq C₁ (Com.useq C₂ (gateCom dim (Gate.X ctrl))))
        (word dim 0 * (word dim 0).conjTranspose) =
        FormalRV.Audit.SharedGadgets.FullState.topV4 dim bits cm N pb wb ctrl 0 ctrl *
          (FullState.topV4 dim bits cm N pb wb ctrl 0 ctrl).conjTranspose := by
  obtain ⟨C₁, hl₁, p₁⟩ := beverland_coset_action
    F dim bits cm N Ninv 1 pb acc add c₁ hc₁ G₁ aenv env venv
  obtain ⟨C₂, hl₂, p₂⟩ := beverland_coset_action
    F dim bits cm N Ninv 0 wb acc add c₂ hc₂ G₂ aenv env venv
  refine ⟨C₁, C₂, hl₁, hl₂, ?_⟩
  have p₃ : PairAction (Com.cskip : BaseCom dim) (fun z ↦ setRegN z ctrl 0 0)
      (fun z ↦ hadS 0 • ∑ x ∈ Finset.range (2 ^ 0), word dim (setRegN z ctrl 0 x)) := by
    intro z z' hz hz'
    have clear (a : Nat) : setRegN a ctrl 0 0 = a :=
      setRegN_zero_self (by omega)
    simpa only [hadS, pow_zero, Finset.range_one, Finset.sum_singleton, clear, one_smul]
      using! PairAction.skip dim z z' hz hz'
  have p₄ := gate_pairAction dim (Gate.X ctrl) hcd (fun z ↦ z ^^^ 2 ^ ctrl)
    (fun z q _ ↦ FormalRV.Audit.SharedGadgets.FullState.x_gate_bits ctrl z q)
  exact FormalRV.Audit.SharedGadgets.FullState.top_prefix hpw hwa hac hctrl (by omega) hcd hj hj'
    C₁ C₂ Com.cskip (gateCom dim (Gate.X ctrl)) p₁ p₂ p₃ _ p₄
    (fun z hz ↦ FormalRV.Audit.SharedGadgets.FullState.x_gate_set ctrl z hz)

#verify_clean beverland_preparation_action

end FormalRV.Audit.Beverland2022.Semantic
