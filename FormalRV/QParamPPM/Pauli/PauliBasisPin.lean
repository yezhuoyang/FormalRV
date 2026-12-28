import FormalRV.QParamPPM.Pauli.PauliBasisConjugation
import FormalRV.QParamPPM.Pauli.PauliLadderPin

/-!
# Production Pauli measurement: local bases and allocation are pinned

Every command below is assembled from the existing BaseCom constructors. The successful
lowering witness is constructed for the actual symbolic emitter and its actual addresses.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliBasisPin

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PPM.Prog FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliLadderPin FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk
open Matrix

noncomputable def preCom (dim q : Nat) : PKind → BaseCom dim
  | .z => Com.cskip
  | .x => Com.embedU (BaseUCom.H q)
  | .y => Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ)^1)) q))
      (Com.embedU (BaseUCom.H q))

noncomputable def postCom (dim q : Nat) : PKind → BaseCom dim
  | .z => Com.cskip
  | .x => Com.embedU (BaseUCom.H q)
  | .y => Com.useq (Com.embedU (BaseUCom.H q))
      (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ)^0)) q))
        (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ)^1)) q)))

theorem pre_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (w : GExpr) (k : PKind) :
    (toZBasis w k).toBaseCom aenv dim env 0 = some (preCom dim (w.eval env aenv) k) := by
  cases k <;> simp [toZBasis, sdgGate, Circ.toBaseCom, preCom, nexpr_eval]

theorem post_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (w : GExpr) (k : PKind) :
    (fromZBasis w k).toBaseCom aenv dim env 0 = some (postCom dim (w.eval env aenv) k) := by
  cases k <;> simp [fromZBasis, ToCirc.sGate, ToCirc.zGate, sdgGate,
    Circ.toBaseCom, postCom, nexpr_eval]

theorem pre_channel (dim q : Nat) (hq : q < dim) (k : PKind) (ρ : DensityMat dim) :
    c_eval (preCom dim q k) ρ = conjBy (pad_u dim q (pre k)) ρ := by
  cases k with
  | z => simp only [preCom, pre, pad_u_one hq, c_eval_skip, conjBy_one]
  | x => simp only [preCom, pre, c_eval_embedU_conj, uc_eval_H_eq]
  | y =>
    simp only [preCom, pre, c_eval_useq, c_eval_embedU_conj, uc_eval_H_eq,
      uc_eval_Rz_lit1, ← conjBy_mul, pad_u_mul_pad_u]

theorem post_channel (dim q : Nat) (hq : q < dim) (k : PKind) (ρ : DensityMat dim) :
    c_eval (postCom dim q k) ρ = conjBy (pad_u dim q (post k)) ρ := by
  cases k with
  | z => simp only [postCom, post, pad_u_one hq, c_eval_skip, conjBy_one]
  | x => simp only [postCom, post, c_eval_embedU_conj, uc_eval_H_eq]
  | y =>
    simp only [postCom, post, c_eval_useq, c_eval_embedU_conj, uc_eval_H_eq,
      uc_eval_Rz_lit0, uc_eval_Rz_lit1, ← conjBy_mul, pad_u_mul_pad_u]
    rw [← Matrix.mul_assoc, sdgMatrix_mul_σz]

noncomputable def basisPreCom (dim : Nat) (P : PauliProduct) : BaseCom dim :=
  P.foldl (fun C f ↦ Com.useq C (preCom dim f.qubit f.kind)) Com.cskip

noncomputable def basisPostCom (dim : Nat) (P : PauliProduct) : BaseCom dim :=
  P.foldl (fun C f ↦ Com.useq C (postCom dim f.qubit f.kind)) Com.cskip

universe u

theorem fold_channel {α : Type u} (dim : Nat) (P : List α)
    (f : α → BaseCom dim) (F : α → Square dim)
    (hf : ∀ x ∈ P, ∀ ρ, c_eval (f x) ρ = conjBy (F x) ρ)
    (C : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (P.foldl (fun C x ↦ Com.useq C (f x)) C) ρ =
      conjBy ((P.map F).reverse.prod) (c_eval C ρ) := by
  induction P generalizing C with
  | nil => simp [conjBy_one]
  | cons x P ih =>
    simp only [List.foldl_cons]
    rw [ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), c_eval_useq,
      hf x List.mem_cons_self]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one, conjBy_mul]

theorem basisPre_channel (dim : Nat) (P : PauliProduct)
    (hw : ∀ f ∈ P, f.qubit < dim) (ρ : DensityMat dim) :
    c_eval (basisPreCom dim P) ρ = conjBy (basisPre dim P) ρ :=
  fold_channel dim P (fun f ↦ preCom dim f.qubit f.kind)
    (fun f ↦ pad_u dim f.qubit (pre f.kind))
    (fun f hf ρ ↦ pre_channel dim f.qubit (hw f hf) f.kind ρ) Com.cskip ρ

theorem basisPost_channel (dim : Nat) (P : PauliProduct)
    (hw : ∀ f ∈ P, f.qubit < dim) (ρ : DensityMat dim) :
    c_eval (basisPostCom dim P) ρ = conjBy (basisPost dim P) ρ :=
  fold_channel dim P (fun f ↦ postCom dim f.qubit f.kind)
    (fun f ↦ pad_u dim f.qubit (post f.kind))
    (fun f hf ρ ↦ post_channel dim f.qubit (hw f hf) f.kind ρ) Com.cskip ρ

noncomputable def measurementCom (dim M r : Nat) (P : PauliProduct) : BaseCom dim :=
  Com.useq (basisPreCom dim P)
    (Com.useq (recordedParityCom dim M r (P.map PFactor.qubit)) (basisPostCom dim P))

def groundAxis (ab off : GExpr) (aenv : ArrEnv) (env : VarEnv)
    (P : List PFactorS) : PauliProduct :=
  P.map (fun f ↦ ⟨(wireOf ab off f).eval env aenv, f.kind⟩)

/-- The arbitrary X/Y/Z circuit emitted in production has this exact measurement channel. -/
theorem meas_pauli_pin (ab off ma rec : GExpr) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (P : List PFactorS) :
    ∃ C : BaseCom dim,
      (measPCircAtWire ab off ma P rec).toBaseCom aenv dim env 0 = some C ∧
      ∀ ρ, c_eval C ρ = c_eval (measurementCom dim (ma.eval env aenv) (rec.eval env aenv)
        (groundAxis ab off aenv env P)) ρ := by
  let G := groundAxis ab off aenv env P
  have hp : (P.foldl (fun C f ↦ Circ.seq C (toZBasis (wireOf ab off f) f.kind)) Circ.skip).toBaseCom
      aenv dim env 0 = some (basisPreCom dim G) := by
    unfold basisPreCom G groundAxis
    rw [List.foldl_map]
    exact fold_seq_denote aenv dim env 0 P _ _ (fun f _ ↦ pre_lower aenv dim env _ _)
      Circ.skip Com.cskip rfl
  have hpost : (P.foldl (fun C f ↦ Circ.seq C (fromZBasis (wireOf ab off f) f.kind))
    Circ.skip).toBaseCom aenv dim env 0 = some (basisPostCom dim G) := by
    unfold basisPostCom G groundAxis
    rw [List.foldl_map]
    exact fold_seq_denote aenv dim env 0 P _ _ (fun f _ ↦ post_lower aenv dim env _ _)
      Circ.skip Com.cskip rfl
  have hl : (P.foldl (fun C f ↦ Circ.seq C (Circ.CX (wireOf ab off f) ma)) Circ.skip).toBaseCom
      aenv dim env 0 = some (ladderCom dim (ma.eval env aenv) (G.map PFactor.qubit)) := by
    unfold ladderCom G groundAxis
    rw [List.map_map, List.foldl_map]
    apply fold_seq_denote
    · intro f _; simp [Circ.toBaseCom]
    · rfl
  have hr : (P.reverse.foldl (fun C f ↦ Circ.seq C (Circ.CX (wireOf ab off f) ma))
    Circ.skip).toBaseCom
      aenv dim env 0 = some (ladderCom dim (ma.eval env aenv) (G.map PFactor.qubit).reverse) := by
    unfold ladderCom G groundAxis
    rw [List.map_map, ← List.map_reverse, List.foldl_map]
    apply fold_seq_denote
    · intro f _; simp [Circ.toBaseCom]
    · rfl
  refine ⟨Com.useq (basisPreCom dim G)
    (Com.useq (ladderCom dim (ma.eval env aenv) (G.map PFactor.qubit))
    (Com.useq (Com.meas (ma.eval env aenv) (Com.embedU (BaseUCom.X (rec.eval env aenv))) Com.cskip)
      (Com.useq (ladderCom dim (ma.eval env aenv) (G.map PFactor.qubit).reverse)
        (basisPostCom dim G)))), ?_, ?_⟩
  · simp only [measPCircAtWire, ← List.map_reverse, List.foldl_map, Circ.toBaseCom,
      hp, hl, hr, hpost, Nat.zero_add]
  · intro ρ; rfl

theorem meas_pauli_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (P : List PFactorS) (m : GExpr) :
    AllocatedAs cfg st ⟨.add st.base (.lit 1), (m, .add cfg.mBase st.base) :: st.cmap⟩
      aenv dim env (.measP P ⟨m, .m⟩)
      (measurementCom dim (cfg.measAnc.eval env aenv) ((GExpr.add cfg.mBase st.base).eval env aenv)
        (groundAxis cfg.ancBase cfg.dataOff aenv env P)) := by
  obtain ⟨C, hd, he⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (.add cfg.mBase st.base) aenv dim env P
  exact ⟨_, C, rfl, hd, he⟩

#verify_clean FormalRV.QParamPPM.PauliBasisPin.pre_channel
#verify_clean FormalRV.QParamPPM.PauliBasisPin.post_channel
#verify_clean FormalRV.QParamPPM.PauliBasisPin.basisPre_channel
#verify_clean FormalRV.QParamPPM.PauliBasisPin.basisPost_channel
#verify_clean FormalRV.QParamPPM.PauliBasisPin.meas_pauli_pin
#verify_clean FormalRV.QParamPPM.PauliBasisPin.meas_pauli_allocated

end FormalRV.QParamPPM.PauliBasisPin
