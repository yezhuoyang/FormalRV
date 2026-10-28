import FormalRV.QParamPPM.Pauli.PauliLadderChannel
import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation

/-!
# The production all-Z measurement is the proved arbitrary-length parity channel

This file pins the real `measPCircAtWire` and stateful `allocCircAt`. Symbolic addresses are
evaluated only through the existing `GExpr.eval`; the factor list and parameter expressions are
not rewritten in the compiler. Source-local record names are mapped by the actual allocator.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliLadderPin

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.QParamSpecPPM.ContextualAllocation

universe u

/-- A structural pin for the actual `Circ.toBaseCom` traversal of a sequential list. -/
theorem fold_seq_denote {α : Type u} (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (xs : List α) (f : α → Circ) (F : α → BaseCom dim)
    (hf : ∀ x ∈ xs, (f x).toBaseCom aenv dim env off = some (F x))
    (acc : Circ) (C : BaseCom dim) (hacc : acc.toBaseCom aenv dim env off = some C) :
    (xs.foldl (fun acc x ↦ Circ.seq acc (f x)) acc).toBaseCom aenv dim env off =
      some (xs.foldl (fun C x ↦ Com.useq C (F x)) C) := by
  induction xs generalizing acc C with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
    simp only [Circ.toBaseCom, hacc, hf x List.mem_cons_self]

/-- The basis-change traversals of an all-Z list are actual nested skips. -/
theorem eval_skip_fold {α : Type u} (dim : Nat) (xs : List α) (C : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (xs.foldl (fun C _ ↦ Com.useq C Com.cskip) C) ρ = c_eval C ρ := by
  induction xs generalizing C with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, c_eval_useq, c_eval_skip]

/-- Actual measurement-circuit pin for any all-Z factor list, including symbolic q/anc offsets.
The successful-denotation witness is constructed, rather than assumed. -/
theorem meas_z_pin (ab off ma rec : GExpr) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (P : List PFactorS) (hz : ∀ f ∈ P, f.kind = .z) :
    ∃ C : BaseCom dim,
      (measPCircAtWire ab off ma P rec).toBaseCom aenv dim env 0 = some C ∧
      ∀ ρ, c_eval C ρ = c_eval (recordedParityCom dim (ma.eval env aenv) (rec.eval env aenv)
        (P.map (fun f ↦ (wireOf ab off f).eval env aenv))) ρ := by
  let ws := P.map (fun f ↦ (wireOf ab off f).eval env aenv)
  let S : BaseCom dim := P.foldl (fun C _ ↦ Com.useq C Com.cskip) Com.cskip
  have hws : P.map (fun f ↦ (wireOf ab off f, f.kind)) =
      P.map (fun f ↦ (wireOf ab off f, FormalRV.PPM.Prog.PKind.z)) := by
    apply List.map_congr_left
    intro f hf
    rw [hz f hf]
  have hskip : (P.foldl (fun acc _ ↦ Circ.seq acc Circ.skip) Circ.skip).toBaseCom
      aenv dim env 0 = some S :=
    fold_seq_denote aenv dim env 0 P (fun _ ↦ Circ.skip) (fun _ ↦ Com.cskip)
      (fun _ _ ↦ rfl) Circ.skip Com.cskip rfl
  have hlad : (P.foldl (fun acc f ↦ Circ.seq acc (Circ.CX (wireOf ab off f) ma)) Circ.skip).toBaseCom
      aenv dim env 0 = some (ladderCom dim (ma.eval env aenv) ws) := by
    unfold ladderCom ws
    rw [List.foldl_map]
    apply fold_seq_denote
    · intro f _
      simp [Circ.toBaseCom]
    · rfl
  have hunl : (P.reverse.foldl
      (fun acc f ↦ Circ.seq acc (Circ.CX (wireOf ab off f) ma)) Circ.skip).toBaseCom
      aenv dim env 0 = some (ladderCom dim (ma.eval env aenv) ws.reverse) := by
    unfold ladderCom ws
    rw [← List.map_reverse, List.foldl_map]
    apply fold_seq_denote
    · intro f _
      simp [Circ.toBaseCom]
    · rfl
  refine ⟨Com.useq S (Com.useq (ladderCom dim (ma.eval env aenv) ws)
    (Com.useq (Com.meas (ma.eval env aenv) (Com.embedU (BaseUCom.X (rec.eval env aenv)))
      Com.cskip) (Com.useq (ladderCom dim (ma.eval env aenv) ws.reverse) S))), ?_, ?_⟩
  · simp only [measPCircAtWire, hws, ← List.map_reverse, List.foldl_map,
      toZBasis, fromZBasis, Circ.toBaseCom, hskip, hlad, hunl, Nat.zero_add]
  · intro ρ
    simp only [recordedParityCom, c_eval_useq, S, eval_skip_fold, c_eval_skip]
    rfl

/-- The real allocator advances one record and binds the local m-name to its actual wire.
The generic channel pin is attached to this exact allocation, including q/anc placement. -/
theorem meas_z_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (P : List PFactorS) (hz : ∀ f ∈ P, f.kind = .z) (m : GExpr) :
    AllocatedAs cfg st
      ⟨.add st.base (.lit 1), (m, .add cfg.mBase st.base) :: st.cmap⟩ aenv dim env
      (.measP P ⟨m, .m⟩)
      (recordedParityCom dim (cfg.measAnc.eval env aenv)
        ((GExpr.add cfg.mBase st.base).eval env aenv)
        (P.map (fun f ↦ (wireOf cfg.ancBase cfg.dataOff f).eval env aenv))) := by
  obtain ⟨C, hd, he⟩ := meas_z_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (.add cfg.mBase st.base) aenv dim env P hz
  exact ⟨_, C, rfl, hd, he⟩

#verify_clean FormalRV.QParamPPM.PauliLadderPin.fold_seq_denote
#verify_clean FormalRV.QParamPPM.PauliLadderPin.meas_z_pin
#verify_clean FormalRV.QParamPPM.PauliLadderPin.meas_z_allocated

end FormalRV.QParamPPM.PauliLadderPin
