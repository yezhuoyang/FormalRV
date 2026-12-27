import FormalRV.QParamSpecPPM.GateDictionary.GateDictionary
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli

/-!
# Commutation of Pauli-product rotation axes

This module proves when the Pauli products of rotation axes commute. `products` shows that two lists of
pairwise commuting monoid elements have commuting products, `same_kind` that one Pauli on two wires
commutes with itself, and `axes` that the axis products of two rotations with distinct, in-range wires
commute when their factors commute pairwise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AxisProductCommute

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

theorem products {M : Type*} [Monoid M] (xs ys : List M)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x * y = y * x) : xs.prod * ys.prod = ys.prod * xs.prod := by
  apply Commute.list_prod_left
  intro x hx
  apply Commute.list_prod_right
  exact fun y hy ↦ h x hx y hy

theorem axes (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (r s : RotSym)
    (hrd : (r.axis.map (fun f ↦ f.reg.offset off + f.qubit.eval env aenv)).Nodup)
    (hsd : (s.axis.map (fun f ↦ f.reg.offset off + f.qubit.eval env aenv)).Nodup)
    (hrb : ∀ f ∈ r.axis, f.reg.offset off + f.qubit.eval env aenv < dim)
    (hsb : ∀ f ∈ s.axis, f.reg.offset off + f.qubit.eval env aenv < dim)
    (hc : ∀ f ∈ r.axis, ∀ g ∈ s.axis,
      pad_u dim (f.reg.offset off + f.qubit.eval env aenv) (GateDictionary.pauliMatrix f.kind) *
        pad_u dim (g.reg.offset off + g.qubit.eval env aenv) (GateDictionary.pauliMatrix g.kind) =
      pad_u dim (g.reg.offset off + g.qubit.eval env aenv) (GateDictionary.pauliMatrix g.kind) *
        pad_u dim (f.reg.offset off + f.qubit.eval env aenv) (GateDictionary.pauliMatrix f.kind)) :
    axisMat dim (r.eval env aenv off).axis * axisMat dim (s.eval env aenv off).axis =
      axisMat dim (s.eval env aenv off).axis * axisMat dim (r.eval env aenv off).axis := by
  have hx := GateDictionary.rotSym_axis_dictionary dim env aenv off r hrd hrb
  have hy := GateDictionary.rotSym_axis_dictionary dim env aenv off s hsd hsb
  have h : Dictionary.revPerm dim *
      (axisMat dim (r.eval env aenv off).axis * axisMat dim (s.eval env aenv off).axis) *
        Dictionary.revPerm dim = Dictionary.revPerm dim *
      (axisMat dim (s.eval env aenv off).axis * axisMat dim (r.eval env aenv off).axis) *
        Dictionary.revPerm dim := by
    rw [← Dictionary.revPerm_conj_mul, ← Dictionary.revPerm_conj_mul, hx, hy]
    apply products
    intro x hx y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact hc f hf g hg
  have hh := congrArg (fun N ↦ Dictionary.revPerm dim * N * Dictionary.revPerm dim) h
  simpa only [Dictionary.revPerm_conj_conj] using! hh

theorem same_kind (dim i j : Nat) (k : PKind) :
    pad_u dim i (GateDictionary.pauliMatrix k) * pad_u dim j (GateDictionary.pauliMatrix k) =
      pad_u dim j (GateDictionary.pauliMatrix k) * pad_u dim i (GateDictionary.pauliMatrix k) := by
  by_cases hij : i = j
  · subst j; rfl
  · exact pad_u_disjoint_comm' _ _ _ _ _ hij

#verify_clean FormalRV.QParamSpecPPM.AxisProductCommute.axes

end FormalRV.QParamSpecPPM.AxisProductCommute
