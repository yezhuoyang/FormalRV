import FormalRV.Audit.GidneyEkera2021.Semantic.IdealIQFTRead
import FormalRV.QParamSpec.Hoare

/-!
# Hoare certificates for the requested GE2021 draft

The canonical program and the requested draft include `60_GE2021.shared.prog` and each
declare one explicit `gIdealIQFTRead` spec. The checked program parser therefore accepts
the exact draft without implicit overriding. Its state columns coincide with the existing
semantic backbone, while its resource column adds `qubits`. The bindings and equalities
below keep the parsed draft, definitions, and circuit together. They use the repository's
existing elaboration-time parser/reflection boundary; rebuilding checks source freshness.

The loop certificate keeps the complex amplitudes of every intermediate state. It applies
to arbitrary finite coherent superpositions and arbitrary basis backgrounds. It uses the
existing stage semantics, then the shared Hoare loop rule; it assumes no final outcome.

The parsed certificate has an explicitly prepared input. It is not a claim that the older
prepared-row judgment implies a universal local assertion contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open Matrix

prog_env draftGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
qparmspec_def draftRead from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "gIdealIQFTRead"
qparmspec_defs draftDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"

theorem draft_definitions : draftDefs = geDefs := rfl

theorem draft_gadgets : draftGadgets = geGadgets := rfl

theorem draft_state_columns :
    draftRead.binders = geIQRReq.binders ∧ draftRead.requires = geIQRReq.requires ∧
      draftRead.assumes = geIQRReq.assumes ∧ draftRead.ensures = geIQRReq.ensures :=
  by exact ⟨rfl, rfl, rfl, rfl⟩

theorem draft_adds_a_resource_field :
    draftRead.resource.length = geIQRReq.resource.length + 1 := rfl

/-- The exact checked draft call lowers to the circuit used in the loop certificates. -/
theorem draft_read_lower (dim wExp expWire mv nA f : Nat) (venv eenv : VarEnv)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval eenv [] = wExp) (he : expWireE.eval eenv [] = expWire)
    (hmv : mE.eval eenv [] = mv) (hn : nAE.eval eenv [] = nA) :
    Circ.toBaseCom [] dim
      (elabAt draftGadgets [] (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)) venv 0 =
      some (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  rw [draft_gadgets]
  exact iqr_lower dim wExp expWire mv nA f venv eenv wExpE expWireE mE nAE mp hmp
    hw he hmv hn

/-- The density associated with a vector; no normalization is silently asserted. -/
noncomputable def density {dim : Nat} (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    DensityMat dim := v * vᴴ

/-- The invariant carries the full input vector through each prefix of the parsed loop. -/
theorem vector_loop_hoare (dim base D w : Nat)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    Triple (fun ρ ↦ ρ = density v) (iqrCom dim base D w)
      (fun ρ ↦ ρ = density (iqrMat dim base D w * v)) := by
  have hloop := Triple.range (fun j ↦ stageCom dim base (D + j))
    (fun j ρ ↦ ρ = density (iqrMat dim base D j * v)) w (by
      intro j _
      apply Triple.exactState
      simp only [density, c_eval_stageCom, conj_outer_product, iqrMat,
        ascMat_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  simpa only [iqrMat, ascMat_zero, Matrix.one_mul] using hloop

/-- A stage advances the existing vector invariant without discarding its phase. -/
theorem iqrPsi_step (dim base n D w x z : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hx : x < 2 ^ D) (hw : D + w ≤ n)
    (j : Nat) (hj : j < w) :
    stageMat dim base (D + j) * iqrPsi bg dim base n D j x z =
      iqrPsi bg dim base n D (j + 1) x z := by
  have hprev := iqr_ladder_acts dim base n D w x z bg hfit hx hw j (by omega)
  have hnext := iqr_ladder_acts dim base n D w x z bg hfit hx hw (j + 1) (by omega)
  rw [ascMat_succ, Matrix.mul_assoc, hprev] at hnext
  exact hnext

/-- A finite coherent family includes superposed local values and untouched backgrounds. -/
noncomputable def coherentState {ι : Type*} [Fintype ι]
    (dim base n D j : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ t, coeff t • iqrPsi (bg t) dim base n D j (x t) (z t)

theorem coherentState_step {ι : Type*} [Fintype ι]
    (dim base n D w : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (hfit : base + n ≤ dim) (hx : ∀ t, x t < 2 ^ D) (hw : D + w ≤ n)
    (j : Nat) (hj : j < w) :
    stageMat dim base (D + j) * coherentState dim base n D j coeff bg x z =
      coherentState dim base n D (j + 1) coeff bg x z := by
  classical
  unfold coherentState
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_smul, iqrPsi_step dim base n D w (x t) (z t) (bg t) hfit (hx t) hw j hj]

/-- The intermediate-state specification for a fixed coherent input family. -/
noncomputable def coherentInvariant {ι : Type*} [Fintype ι]
    (dim base n D : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (j : Nat) : Predicate dim :=
  fun ρ ↦ ρ = density (coherentState dim base n D j coeff bg x z)

theorem coherent_stage_hoare {ι : Type*} [Fintype ι]
    (dim base n D w : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (hfit : base + n ≤ dim) (hx : ∀ t, x t < 2 ^ D) (hw : D + w ≤ n)
    (j : Nat) (hj : j < w) :
    Triple (coherentInvariant dim base n D coeff bg x z j)
      (stageCom dim base (D + j))
      (coherentInvariant dim base n D coeff bg x z (j + 1)) := by
  apply Triple.exactState
  rw [density, c_eval_stageCom, conj_outer_product,
    coherentState_step dim base n D w coeff bg x z hfit hx hw j hj]
  rfl

theorem coherentState_evolution {ι : Type*} [Fintype ι]
    (dim base n D w : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (hfit : base + n ≤ dim) (hx : ∀ t, x t < 2 ^ D) (hw : D + w ≤ n) :
    iqrMat dim base D w * coherentState dim base n D 0 coeff bg x z =
      coherentState dim base n D w coeff bg x z := by
  classical
  unfold coherentState
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_smul]
  congr 1
  have hzero := iqr_ladder_acts dim base n D w (x t) (z t) (bg t) hfit (hx t) hw 0
    (Nat.zero_le w)
  simp only [ascMat_zero, Matrix.one_mul] at hzero
  rw [← hzero]
  exact iqr_ladder_acts dim base n D w (x t) (z t) (bg t) hfit (hx t) hw w (Nat.le_refl w)

/-- The `gIdealIQFTRead` loop, composed from its intermediate-state contracts. -/
theorem coherent_loop_hoare {ι : Type*} [Fintype ι]
    (dim base n D w : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (hfit : base + n ≤ dim) (hx : ∀ t, x t < 2 ^ D) (hw : D + w ≤ n) :
    Triple (coherentInvariant dim base n D coeff bg x z 0)
      (iqrCom dim base D w) (coherentInvariant dim base n D coeff bg x z w) := by
  simpa only [coherentInvariant,
    coherentState_evolution dim base n D w coeff bg x z hfit hx hw] using
      vector_loop_hoare dim base D w (coherentState dim base n D 0 coeff bg x z)

/-- A split of the same loop composes at exactly the shared invariant. -/
theorem coherent_split_hoare {ι : Type*} [Fintype ι]
    (dim base n D w k : Nat) (coeff : ι → ℂ) (bg : ι → Nat → Bool) (x z : ι → Nat)
    (hfit : base + n ≤ dim) (hx : ∀ t, x t < 2 ^ D) (hw : D + w ≤ n) (hk : k ≤ w) :
    Triple (coherentInvariant dim base n D coeff bg x z 0)
      (Com.useq
        ((List.range k).foldl (fun acc j ↦ Com.useq acc (stageCom dim base (D + j))) Com.cskip)
        ((List.range (w - k)).foldl
          (fun acc j ↦ Com.useq acc (stageCom dim base (D + (k + j)))) Com.cskip))
      (coherentInvariant dim base n D coeff bg x z w) := by
  have hleft := Triple.range (fun j ↦ stageCom dim base (D + j))
    (coherentInvariant dim base n D coeff bg x z) k
    (fun j hj ↦ coherent_stage_hoare dim base n D w coeff bg x z hfit hx hw j (by omega))
  have hright := Triple.forRange (fun j ↦ stageCom dim base (D + j))
    (coherentInvariant dim base n D coeff bg x z) k (w - k)
    (fun j hj ↦ coherent_stage_hoare dim base n D w coeff bg x z hfit hx hw (k + j) (by omega))
  simpa only [Nat.add_sub_of_le hk] using Triple.seq hleft hright

/-- Exact density evolution between the draft's parsed `assumes` and `ensures`.
The input predicate explicitly names the prepared vector, including its background convention. -/
theorem draft_prepared_hoare (F dim wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA)
    (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    underBinders draftDefs (F + 2) draftRead.binders c (fun cc =>
      match draftRead.assumes, draftRead.ensures with
      | some pre, some post =>
        Triple (fun ρ ↦ ρ = density (Assertion.toVec draftDefs (F + 2) cc dim pre))
          (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp)
          (fun ρ ↦ ρ = density (Assertion.toVec draftDefs (F + 2) cc dim post))
      | _, _ => False) := by
  rw [draft_definitions, draft_state_columns.1, draft_state_columns.2.2.1,
    draft_state_columns.2.2.2, iqr_assumes, iqr_ensures]
  apply underBinders_mp1 geDefs (F + 2) geIQRReq.binders c _ _ _
    (gIdealIQFTRead_vector_action F dim wExp expWire mv nA c h hnA hdim)
  intro cc haction
  simpa only [Assertion.toVec, haction] using
    vector_loop_hoare dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp
      (Ket.toVec geDefs (F + 2) cc dim iqrPreKet)

/-- The parsed draft call executes the composed assumes/ensures certificate above. -/
theorem draft_call_prepared_hoare (F dim wExp expWire mv nA f : Nat) (c : Ctx)
    (eenv venv : VarEnv) (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA)
    (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom [] dim
        (elabAt draftGadgets [] (f + 6) eenv
          (Circ.call "gIdealIQFTRead" [.lit wExp, .lit expWire, .lit mv, .lit nA] MapExpr.idM))
        venv 0 = some C ∧
      underBinders draftDefs (F + 2) draftRead.binders c (fun cc ↦
        match draftRead.assumes, draftRead.ensures with
        | some pre, some post =>
          Triple (fun ρ ↦ ρ = density (Assertion.toVec draftDefs (F + 2) cc dim pre)) C
            (fun ρ ↦ ρ = density (Assertion.toVec draftDefs (F + 2) cc dim post))
        | _, _ => False) :=
  ⟨_, draft_read_lower dim wExp expWire mv nA f venv eenv _ _ _ _ MapExpr.idM
    rfl rfl rfl rfl rfl, draft_prepared_hoare F dim wExp expWire mv nA c h hnA hdim⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_definitions
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_gadgets
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_state_columns
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_adds_a_resource_field
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_read_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.vector_loop_hoare
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.coherent_loop_hoare
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.coherent_split_hoare
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_prepared_hoare
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTRead.draft_call_prepared_hoare

end FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
