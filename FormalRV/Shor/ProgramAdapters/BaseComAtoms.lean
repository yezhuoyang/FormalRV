/-
  FormalRV.Shor.ProgramAdapters.BaseComAtoms
  ═══════════════════════════════════════════
  ★ **A COMMAND'S CHANNEL IS THE FOLD OF ITS ATOMS.**

  `atoms C` lists the parts of `C` that are not sequences, left to right, with `cskip` contributing
  none.  `c_eval C` is the left-to-right composition of their channels (`c_eval_atoms`), so two
  commands with the same atoms have the same channel however their sequences are associated or
  padded with `cskip` (`c_eval_eq_of_atoms`).  Like `BaseComFold`, this is a re-association fact:
  it mentions only `BaseCom`, `Com.useq`, `Com.cskip` and `c_eval`.
-/
import FormalRV.Core.DensitySem
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.BaseComAtoms

open FormalRV.Framework
open FormalRV.Framework.BaseCom

set_option autoImplicit false

/-- the parts of a command that are not sequences, left to right; `cskip` contributes none -/
def atoms {dim : Nat} : BaseCom dim → List (BaseCom dim)
  | .cskip => []
  | .useq a b => atoms a ++ atoms b
  | .embedU u => [.embedU u]
  | .meas n a b => [.meas n a b]

/-- ★ a command's channel is the left-to-right composition of its atoms' channels -/
theorem c_eval_atoms {dim : Nat} : ∀ (C : BaseCom dim) (ρ : DensityMat dim),
    c_eval C ρ = (atoms C).foldl (fun σ a ↦ c_eval a σ) ρ
  | .cskip, ρ => c_eval_skip ρ
  | .useq a b, ρ => by
      rw [c_eval_useq, atoms, List.foldl_append, ← c_eval_atoms a, ← c_eval_atoms b]
  | .embedU _, _ => rfl
  | .meas _ _ _, _ => rfl

/-- two commands with the same atoms have the same channel -/
theorem c_eval_eq_of_atoms {dim : Nat} {C C' : BaseCom dim} (h : atoms C = atoms C')
    (ρ : DensityMat dim) : c_eval C ρ = c_eval C' ρ := by
  rw [c_eval_atoms C, c_eval_atoms C', h]

#verify_clean c_eval_atoms
#verify_clean c_eval_eq_of_atoms

end FormalRV.Shor.ProgramAdapters.BaseComAtoms
