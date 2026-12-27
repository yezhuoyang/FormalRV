import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.QParamPPM.ToCirc

/-!
# Applied software frames, through the actual target interpreter

The emitted Y factor is Z followed by X. Its matrix is -i times Y, and the unit phase cancels
on every density matrix. List induction then proves the actual frame fold, including arbitrary
symbolic data/resource addresses, without assuming that an accumulated frame was discarded.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.FrameDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.PauliRotation
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.GateDictionary
open Matrix

/-- The exact `BaseCom` returned by lowering one emitted Pauli factor. -/
noncomputable def pauliCom (dim q : Nat) : PKind → BaseCom dim
  | .x => Com.embedU (BaseUCom.X q)
  | .z => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) q)
  | .y => Com.useq
      (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) q))
      (Com.embedU (BaseUCom.X q))

theorem pauliGate_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (w : GExpr) (k : PKind) :
    (pauliGate w k).toBaseCom aenv dim env off =
      some (pauliCom dim (off + w.eval env aenv) k) := by
  cases k <;> rfl

theorem emitted_y_phase (dim q : Nat) :
    pad_u dim q σx * pad_u dim q σz = (-Complex.I) • pad_u dim q σy := by
  rw [pad_u_mul_pad_u, ← pad_u_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]

/-- Y's exact phase is harmless for every input, including entangled spectator qubits. -/
theorem pauliCom_channel (dim q : Nat) (k : PKind) (ρ : DensityMat dim) :
    c_eval (pauliCom dim q k) ρ =
      pad_u dim q (pauliMatrix k) * ρ * (pad_u dim q (pauliMatrix k))ᴴ := by
  cases k with
  | x => simp only [pauliCom, BaseCom.c_eval_embedU, uc_eval_X_eq, pauliMatrix]
  | z => simp only [pauliCom, BaseCom.c_eval_embedU, uc_eval_Rz_lit0, pauliMatrix]
  | y =>
    simp only [pauliCom, c_eval_useq, BaseCom.c_eval_embedU, uc_eval_X_eq,
      uc_eval_Rz_lit0, pauliMatrix]
    rw [show pad_u dim q σx * (pad_u dim q σz * ρ * (pad_u dim q σz)ᴴ) *
        (pad_u dim q σx)ᴴ = (pad_u dim q σx * pad_u dim q σz) * ρ *
          (pad_u dim q σx * pad_u dim q σz)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    rw [emitted_y_phase]
    exact unit_scalar_conjugation dim (-Complex.I) (by simp) _ _

/-- No extra offset is applied after `wireOf` has placed each data/resource factor. -/
noncomputable def frameCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) : BaseCom dim :=
  P.foldl (fun C f ↦ Com.useq C
    (pauliCom dim ((wireOf ancBase off f).eval env aenv) f.kind)) Com.cskip

theorem frameCirc_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) :
    (frameCirc ancBase off P).toBaseCom aenv dim env 0 =
      some (frameCom aenv dim env ancBase off P) := by
  have aux : ∀ (P : List PFactorS) (acc : Circ) (C : BaseCom dim),
      acc.toBaseCom aenv dim env 0 = some C →
      (P.foldl (fun acc f ↦ Circ.seq acc (pauliGate (wireOf ancBase off f) f.kind))
        acc).toBaseCom aenv dim env 0 =
      some (P.foldl (fun C f ↦ Com.useq C
        (pauliCom dim ((wireOf ancBase off f).eval env aenv) f.kind)) C) := by
    intro P
    induction P with
    | nil => intro acc C h; exact h
    | cons f P ih =>
      intro acc C h
      simp only [List.foldl_cons]
      apply ih
      simp only [Circ.toBaseCom, h, pauliGate_lower, Nat.zero_add]
  exact aux P .skip Com.cskip rfl

/-- The matrix product in the actual execution order: later factors act on the left. -/
noncomputable def frameMatrix (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) : DensityMat dim :=
  ((P.map (fun f ↦ pad_u dim ((wireOf ancBase off f).eval env aenv)
    (pauliMatrix f.kind))).reverse).prod

theorem frameCom_channel (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) (ρ : DensityMat dim) :
    c_eval (frameCom aenv dim env ancBase off P) ρ =
      frameMatrix aenv dim env ancBase off P * ρ *
        (frameMatrix aenv dim env ancBase off P)ᴴ := by
  have aux : ∀ (P : List PFactorS) (C : BaseCom dim),
      c_eval (P.foldl (fun C f ↦ Com.useq C
        (pauliCom dim ((wireOf ancBase off f).eval env aenv) f.kind)) C) ρ =
      frameMatrix aenv dim env ancBase off P * c_eval C ρ *
        (frameMatrix aenv dim env ancBase off P)ᴴ := by
    intro P
    induction P with
    | nil => intro C; simp [frameMatrix]
    | cons f P ih =>
      intro C
      simp only [List.foldl_cons]
      rw [ih, c_eval_useq, pauliCom_channel]
      simp only [frameMatrix, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
  exact aux P Com.cskip

/-- The frame matrix is the sparse Pauli operator on its actual allocated physical wires. -/
theorem frameMatrix_axis (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS)
    (hd : (P.map (fun f ↦ (wireOf ancBase off f).eval env aenv)).Nodup)
    (hw : ∀ f ∈ P, (wireOf ancBase off f).eval env aenv < dim) :
    frameMatrix aenv dim env ancBase off P =
      Dictionary.revPerm dim * axisMat dim
        (P.map (fun f ↦ ⟨(wireOf ancBase off f).eval env aenv, f.kind⟩)) *
          Dictionary.revPerm dim := by
  let Q : PauliProduct := P.map (fun f ↦
    ⟨(wireOf ancBase off f).eval env aenv, f.kind⟩)
  have hQ : (Q.map PFactor.qubit).Nodup := by simpa [Q, List.map_map] using! hd
  have hW : ∀ f ∈ Q, f.qubit < dim := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hw g hg
  simpa only [frameMatrix, Q, List.map_map, Function.comp_def] using!
    (pauli_product_reverse_dictionary dim Q hQ hW).symm

/-- Compiler rotation axes contain data factors; their symbolic evaluator uses the same wires. -/
theorem frameMatrix_rotSym_data (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase : GExpr) (off : Nat) (r : RotSym)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off + f.qubit.eval env aenv)).Nodup)
    (hw : ∀ f ∈ r.axis, off + f.qubit.eval env aenv < dim) :
    frameMatrix aenv dim env ancBase (.lit off) r.axis =
      Dictionary.revPerm dim * axisMat dim (r.eval env aenv off).axis *
        Dictionary.revPerm dim := by
  have hwire : ∀ f ∈ r.axis,
      (wireOf ancBase (.lit off) f).eval env aenv = off + f.qubit.eval env aenv := by
    intro f hf
    simp [wireOf, hq f hf, nexpr_eval]
  have hmap : r.axis.map (fun f ↦ (wireOf ancBase (.lit off) f).eval env aenv) =
      r.axis.map (fun f ↦ off + f.qubit.eval env aenv) :=
    List.map_congr_left hwire
  rw [frameMatrix_axis aenv dim env ancBase (.lit off) r.axis (hmap ▸ hd)
    (fun f hf ↦ hwire f hf ▸ hw f hf)]
  let Q : PauliProduct := r.axis.map (fun f ↦
    ⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩)
  have hQ : Q = r.axis.map (fun f ↦
      (⟨(wireOf ancBase (.lit off) f).eval env aenv, f.kind⟩ : PFactor)) := by
    apply List.map_congr_left
    intro f hf
    simp only [hwire f hf, hq f hf, PReg.offset]
  have hdQ : (Q.map PFactor.qubit).Nodup := by
    rw [hQ]
    simpa only [List.map_map, Function.comp_def] using! hmap ▸ hd
  change _ = Dictionary.revPerm dim *
    axisMat dim (Q.mergeSort (fun a b ↦ decide (a.qubit ≤ b.qubit))) *
      Dictionary.revPerm dim
  rw [axisMat_sort_distinct dim Q hdQ, hQ]

/-- The allocator applies the frame and consumes no ancillary or classical SSA slot. -/
theorem frameP_allocation (ancBase mBase measAnc off base : GExpr) (cm : CMap)
    (P : List PFactorS) :
    allocCircAt ancBase mBase measAnc off base cm (.frameP P) =
      some (frameCirc ancBase off P, base, cm) := rfl

/-- The complete production path from `frameP`, through allocation and lowering, to its channel. -/
theorem frameP_channel (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase mBase measAnc off base : GExpr) (cm : CMap) (P : List PFactorS) :
    ∃ (c : Circ) (C : BaseCom dim),
      allocCircAt ancBase mBase measAnc off base cm (.frameP P) = some (c, base, cm) ∧
      c.toBaseCom aenv dim env 0 = some C ∧
      ∀ ρ, c_eval C ρ = frameMatrix aenv dim env ancBase off P * ρ *
        (frameMatrix aenv dim env ancBase off P)ᴴ :=
  ⟨frameCirc ancBase off P, frameCom aenv dim env ancBase off P, rfl,
    frameCirc_lower aenv dim env ancBase off P,
    frameCom_channel aenv dim env ancBase off P⟩

end FormalRV.QParamSpecPPM.FrameDictionary

#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.emitted_y_phase
#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.pauliCom_channel
#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.frameMatrix_axis
#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.frameMatrix_rotSym_data
#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.frameP_channel
