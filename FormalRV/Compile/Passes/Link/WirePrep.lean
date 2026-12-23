import FormalRV.Compile.Passes.Link.WireAlgebra
import FormalRV.QParamPPM.CczTeleport.Prep
import FormalRV.QParamPPM.CczTeleport.Kraus

/-!
# The emitted preparations are the instrument's preparations

`allocCircAt` prepares a resource by a circuit on ancilla wires it has reset; the branch semantics
prepares it by replacing the contents of logical wires.  `prep_channel` says that on clean wires the
emitted circuit is `WireView.prepW`, the replacement channel, for all three resource species.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM (MagicSpecies)
open FormalRV.QParamPPM.CczTeleport (rv rv_mul rv_conjTranspose rv_rv rv_wireOp rv_prepW prepCom
  prepCom_eval prep_eq_insert)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.TPreparation (prepT prepTCom prepT_channel)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Fusion (wireOp_mul_same)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.CanonicalPreparationChart (boundedPorts)
open FormalRV.Compile.NamedInjectionPreparation (column t_column y_column)

variable {dim : Nat}

/-! ## Clean wires -/

theorem proj_false_pad (k : Nat) : BaseUCom.proj k dim false = pad_u dim k proj0 := rfl

/-- A wire a state is clean on has nothing to reset. -/
theorem reset0_clean {w : Fin dim} {τ : DensityMat dim} (h : SuppAt dim w false τ) :
    reset0 dim w (rv dim τ) = rv dim τ := by
  have hR : rv dim τ = wireOp dim w proj0 * rv dim τ * wireOp dim w proj0 := by
    conv_lhs => rw [← h]
    rw [rv_mul, rv_mul, proj_false_pad, ← rv_wireOp w proj0, rv_rv]
  have h0 : wireOp dim w (ketBra 0 0) * wireOp dim w proj0 = wireOp dim w proj0 := by
    rw [wireOp_mul_same]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra, proj0, Matrix.mul_apply]
  have h0' : wireOp dim w proj0 * (wireOp dim w (ketBra 0 0))ᴴ = wireOp dim w proj0 := by
    rw [wireOp_conjTranspose, wireOp_mul_same]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketBra, proj0, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : wireOp dim w (ketBra 0 1) * wireOp dim w proj0 = 0 := by
    rw [wireOp_mul_same, show ketBra 0 1 * proj0 = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra, proj0, Matrix.mul_apply]]
    ext i j; simp [wireOp]
  unfold reset0
  rw [Fin.sum_univ_two]
  conv_lhs => rw [hR]
  rw [show wireOp dim w (ketBra 0 1) * (wireOp dim w proj0 * rv dim τ * wireOp dim w proj0) =
      (wireOp dim w (ketBra 0 1) * wireOp dim w proj0) * (rv dim τ * wireOp dim w proj0) by
    simp only [Matrix.mul_assoc], h1, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    show wireOp dim w (ketBra 0 0) * (wireOp dim w proj0 * rv dim τ * wireOp dim w proj0) *
        (wireOp dim w (ketBra 0 0))ᴴ =
      (wireOp dim w (ketBra 0 0) * wireOp dim w proj0) * rv dim τ *
        (wireOp dim w proj0 * (wireOp dim w (ketBra 0 0))ᴴ) by
    simp only [Matrix.mul_assoc], h0, h0']
  exact hR.symm

theorem resets_clean {τ : DensityMat dim} :
    ∀ (ws : List (Fin dim)), (∀ w ∈ ws, SuppAt dim w false τ) →
      resets dim ws (rv dim τ) = rv dim τ
  | [], _ => rfl
  | w :: ws, h => by
      show reset0 dim w (resets dim ws (rv dim τ)) = _
      rw [resets_clean ws fun v hv ↦ h v (List.mem_cons_of_mem _ hv),
        reset0_clean (h w (List.mem_cons_self ..))]

/-! ## The three resources -/

/-- The preparation circuit of a resource on the wires from `s`, after the resets. -/
noncomputable def prepOn (dim s : Nat) : MagicSpecies → BaseCom dim
  | .tState => prepTCom dim s
  | .yState => prepYComC dim s
  | .cczState => Com.useq (Com.embedU (BaseUCom.H s)) (Com.useq (Com.embedU (BaseUCom.H (s + 1)))
      (Com.useq (Com.embedU (BaseUCom.CCX s (s + 1) (s + 2))) (Com.embedU (BaseUCom.H (s + 2)))))

theorem insertOp_one {n : Nat} (W : Fin 1 → Fin n) (ψ : Fin 2 → ℂ) :
    insertOp n W (fun p ↦ ψ (bits.symm p : Fin (2 ^ 1))) = wireOp n (W 0) (column ψ) := by
  have hsum : column ψ = ∑ c : Fin 2, ψ c • ketBra c 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [column, ketBra, Fin.sum_univ_two]
  have hop : ∀ f : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      wireOp n (W 0) (∑ c, f c) = ∑ c, wireOp n (W 0) (f c) := by
    intro f
    simp only [Fin.sum_univ_two, FormalRV.Compile.Passes.Fusion.wireOp_add]
  rw [hsum, hop, insertOp, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [FormalRV.Compile.Passes.Fusion.wireOp_smul]
  congr 1
  · congr 1
    apply Fin.ext
    rw [bits_symm_val]
    simp
  · simp

theorem insertOp_pad {s : Nat} (hs : s < dim) (W : Fin 1 → Fin dim) (hW : W 0 = ⟨s, hs⟩)
    (ψ : Fin 2 → ℂ) :
    insertOp dim W (fun p ↦ ψ (bits.symm p : Fin (2 ^ 1))) = rv dim (pad_u dim s (column ψ)) := by
  rw [insertOp_one, hW, ← rv_wireOp ⟨s, hs⟩, rv_rv]

theorem prepCcz_channel (s : Nat) (h : s + 3 ≤ dim) (τ : DensityMat dim)
    (h0 : SuppAt dim s false τ) (h1 : SuppAt dim (s + 1) false τ)
    (h2 : SuppAt dim (s + 2) false τ) :
    rv dim (c_eval (prepOn dim s .cczState) τ) =
      insertOp dim (boundedPorts dim s 3 h) (fun p ↦ ket .cczState (bits.symm p)) * rv dim τ *
        (insertOp dim (boundedPorts dim s 3 h) (fun p ↦ ket .cczState (bits.symm p)))ᴴ := by
  have hlt0 : s < dim := by omega
  have hlt1 : s + 1 < dim := by omega
  have hlt2 : s + 2 < dim := by omega
  have hxy : (⟨s, hlt0⟩ : Fin dim) ≠ ⟨s + 1, hlt1⟩ := fun e ↦ by
    have := congrArg Fin.val e; simp at this
  have hxz : (⟨s, hlt0⟩ : Fin dim) ≠ ⟨s + 2, hlt2⟩ := fun e ↦ by
    have := congrArg Fin.val e; simp at this
  have hyz : (⟨s + 1, hlt1⟩ : Fin dim) ≠ ⟨s + 2, hlt2⟩ := fun e ↦ by
    have := congrArg Fin.val e; simp at this
  have hW : boundedPorts dim s 3 h = ![⟨s, hlt0⟩, ⟨s + 1, hlt1⟩, ⟨s + 2, hlt2⟩] := by
    funext t
    fin_cases t <;> rfl
  have he := prepCom_eval (x := ⟨s, hlt0⟩) (y := ⟨s + 1, hlt1⟩) (z := ⟨s + 2, hlt2⟩) τ h0 h1 h2
  have hc : (prepOn dim s .cczState : BaseCom dim) =
      prepCom ⟨s, hlt0⟩ ⟨s + 1, hlt1⟩ ⟨s + 2, hlt2⟩ := by
    simp only [prepOn, prepCom]
  rw [hc, he, rv_conjBy, ← rv_prepW hxy hxz hyz, rv_rv, prep_eq_insert hxy hxz hyz, hW]

/-- **The emitted preparation, on clean wires, replaces their contents by the resource.** -/
theorem prep_channel (sp : MagicSpecies) (s : Nat) (h : s + arity sp ≤ dim) (τ : DensityMat dim)
    (hc : ∀ t, t < arity sp → SuppAt dim (s + t) false τ) :
    rv dim (c_eval (prepOn dim s sp) τ) =
      prepW dim (boundedPorts dim s (arity sp) h) (fun p ↦ ket sp (bits.symm p)) (rv dim τ) := by
  have hreset : resets dim (List.ofFn (boundedPorts dim s (arity sp) h)) (rv dim τ) = rv dim τ := by
    refine resets_clean _ fun w hw ↦ ?_
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw
    exact hc t t.isLt
  rw [WireView.prepW, hreset]
  cases sp with
  | tState =>
    have hs : s < dim := h
    have hop := insertOp_pad hs (boundedPorts dim s 1 h) rfl (ket .tState)
    rw [t_column] at hop
    rw [show prepOn dim s .tState = prepTCom dim s from rfl, prepT_channel dim s τ (hc 0 one_pos),
      rv_conjBy, ← hop]
    rfl
  | yState =>
    have hs : s < dim := h
    have hop := insertOp_pad hs (boundedPorts dim s 1 h) rfl (ket .yState)
    rw [y_column] at hop
    rw [show prepOn dim s .yState = prepYComC dim s from rfl, prepY_channel dim s τ (hc 0 one_pos),
      rv_conjBy, ← hop]
    rfl
  | cczState => exact prepCcz_channel s h τ (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide))

#verify_clean prep_channel

end FormalRV.Compile.Passes.Link
