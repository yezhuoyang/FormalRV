import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.QParamSpec.Hoare.GateAvoids

/-!
# Coherent rows from a gate's classical action

This module is the reverse bridge from basis behaviour to a coherent (`∀α`) row. If a gate is local
to the wires a coherent row names and maps each named basis state `W(z)` to `W'(z)`, then the row
`Σ z < N . α(z) * W(z) ⟹ Σ z < N . α(z) * W'(z)` holds at every amplitude family: the prepared
Σ-state is the amplitude-weighted sum of basis vectors (`toVec_sum_amp`), a gate acts on that sum
term by term, and `PreparedAt.block_of_avoids` carries the exact-state conclusion to every state
whose marginal is that Σ-state. The main results are `preparedAt_of_gate_vectors`,
`coherent_blockAt_of_gate_vectors` and `coherent_blockAt_of_gate`; §2 treats the double-Σ shape
through `pairsBelow` and `toVec_sum2_amp`.

The opposite direction, reading a coherent row at a basis input, is
`CoherentCells.cellStep_of_coherent_blockAt`; this module serves gate-only gadgets.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisForget
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Arithmetic
open Matrix

theorem lookupAmp_withVar (c : Ctx) (v : String) (z : ℂ) (a : String) :
    (c.withVar v z).lookupAmp a = c.lookupAmp a := rfl

theorem evalF_amp (de : DefEnv) (fuel : Nat) (c : Ctx) (nm : String) (i : SExpr) :
    SExpr.evalF de fuel c (.amp nm i) = c.lookupAmp nm (toN (SExpr.evalF de fuel c i)) := by
  simp [SExpr.evalF]

/-- the Σ-ket at any amplitude family is the amplitude-weighted sum of its basis vectors -/
theorem toVec_sum_amp (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v a : String) (bd : SExpr) (W : Writer) (hW : isBasisWriter W = true) :
    Ket.toVec de fuel c dim (.sum v bd (.smul (.amp a (.var v)) (.w W)))
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun j : Nat =>
          c.lookupAmp a j
            • f_to_vec dim (basisOf de fuel (c.withVar v (j : ℂ)) W (fun _ => false)))).sum := by
  rw [toVec_sum]
  have hterm : ∀ j : Nat,
      Ket.toVec de fuel (c.withVar v (j : ℂ)) dim (.smul (.amp a (.var v)) (.w W))
        = c.lookupAmp a j
          • f_to_vec dim (basisOf de fuel (c.withVar v (j : ℂ)) W (fun _ => false)) := by
    intro j
    rw [toVec_smul, toVec_of_isBasis de fuel _ dim W hW, evalF_amp, lookupAmp_withVar,
      valN_toN (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c v (j : ℂ)))]
  have hcast : (do let j ← List.range (toN (SExpr.evalF de fuel c bd)); pure ((j : Nat) : ℂ)
        : List ℂ)
      = (List.range (toN (SExpr.evalF de fuel c bd))).map (fun j : Nat => ((j : Nat) : ℂ)) :=
    List.flatMap_pure_eq_map _ _
  have hmap : List.map (fun j : ℂ => Ket.toVec de fuel (c.withVar v j) dim
        (.smul (.amp a (.var v)) (.w W)))
      ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun j : Nat => ((j : Nat) : ℂ)))
      = List.map (fun j : Nat => c.lookupAmp a j
          • f_to_vec dim (basisOf de fuel (c.withVar v (j : ℂ)) W (fun _ => false)))
        (List.range (toN (SExpr.evalF de fuel c bd))) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => hterm j)
  rw [hcast, hmap]

/-- **The vector-level reverse bridge.**  If the prepared `assumes` vector is a linear combination
of basis vectors on which the gate acts by `π`, and the `ensures` vector is the same combination of
the images, the exact prepared row holds — whatever ket syntax produced the two vectors. -/
theorem preparedAt_of_gate_vectors {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {pre post : Assertion} {ι : Type*} (g : Gate) (hwt : Gate.WellTyped dim g)
    (l : List ι) (a : ι → ℂ) (w w' : ι → BasisFn)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (hpre : Ket.toVec de fuel c dim pre.ket = (l.map (fun i => a i • f_to_vec dim (w i))).sum)
    (hpost : Ket.toVec de fuel c dim post.ket = (l.map (fun i => a i • f_to_vec dim (w' i))).sum)
    (hact : ∀ i ∈ l, Gate.applyNat g (w i) = w' i) :
    PreparedAt b de fuel c dim (gateCom dim g) := by
  intro ρ hρ
  obtain ⟨pre', hpre', rfl⟩ := hρ
  rw [hA] at hpre'
  injection hpre' with hpp
  subst hpp
  simp only [postHolds, hA, hE, hqk, satisfiesKetStab]
  congr 1
  unfold PreparedState Assertion.toVec
  rw [c_eval_gateCom_conj g hwt, hpre, hpost]
  have hUv : uc_eval (Gate.toUCom dim g) * (l.map (fun i => a i • f_to_vec dim (w i))).sum
      = (l.map (fun i => a i • f_to_vec dim (w' i))).sum := by
    rw [mul_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim g hwt, hact i hi]
  rw [← hUv, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **A coherent row from A gate's classical action.**  The gate must be local to the
wires the `assumes` names (so it commutes with forgetting the rest) and the `ensures` may name
only wires the `assumes` names. -/
theorem coherent_blockAt_of_gate_vectors {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {pre post : Assertion} {ι : Type*} (g : Gate) (hwt : Gate.WellTyped dim g)
    (l : List ι) (a : ι → ℂ) (w w' : ι → BasisFn)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (hpre : Ket.toVec de fuel c dim pre.ket = (l.map (fun i => a i • f_to_vec dim (w i))).sum)
    (hpost : Ket.toVec de fuel c dim post.ket = (l.map (fun i => a i • f_to_vec dim (w' i))).sum)
    (hact : ∀ i ∈ l, Gate.applyNat g (w i) = w' i)
    (hsub : ∀ q ∈ Ket.wires de fuel c post.ket, q ∈ Ket.wires de fuel c pre.ket)
    (hloc : ∀ q ∈ restWires dim (Ket.wires de fuel c pre.ket), gIn (q ≠ ·) g) :
    BlockAt b de fuel c dim (gateCom dim g) :=
  PreparedAt.block_of_avoids b de fuel c (gateCom dim g) pre post hA hE hpk hqk hsub
    (fun q hq => ComAvoids.gateCom dim q g (hloc q hq))
    (preparedAt_of_gate_vectors g hwt l a w w' hA hE hpk hqk hpre hpost hact)

/-- the single-Σ syntactic corollary: `Σ v < bd . α(v) * W` ⟹ `Σ v < bd . α(v) * W'` -/
theorem coherent_blockAt_of_gate {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {pre post : Assertion} (g : Gate) (hwt : Gate.WellTyped dim g)
    (v a : String) (bd : SExpr) (Wpre Wpost : Writer)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpre : pre.ket = .sum v bd (.smul (.amp a (.var v)) (.w Wpre)))
    (hpost : post.ket = .sum v bd (.smul (.amp a (.var v)) (.w Wpost)))
    (hwp : isBasisWriter Wpre = true) (hwq : isBasisWriter Wpost = true)
    (hsub : ∀ q ∈ Ket.wires de fuel c post.ket, q ∈ Ket.wires de fuel c pre.ket)
    (hloc : ∀ q ∈ restWires dim (Ket.wires de fuel c pre.ket), gIn (q ≠ ·) g)
    (hact : ∀ j, j < toN (SExpr.evalF de fuel c bd) →
      Gate.applyNat g (basisOf de fuel (c.withVar v (j : ℂ)) Wpre (fun _ => false))
        = basisOf de fuel (c.withVar v (j : ℂ)) Wpost (fun _ => false)) :
    BlockAt b de fuel c dim (gateCom dim g) :=
  coherent_blockAt_of_gate_vectors g hwt (List.range (toN (SExpr.evalF de fuel c bd)))
    (fun j => c.lookupAmp a j)
    (fun j => basisOf de fuel (c.withVar v (j : ℂ)) Wpre (fun _ => false))
    (fun j => basisOf de fuel (c.withVar v (j : ℂ)) Wpost (fun _ => false))
    hA hE (by unfold Assertion.asWriter; rw [hpre]) (by unfold Assertion.asWriter; rw [hpost])
    (by rw [hpre]; exact toVec_sum_amp de fuel c dim v a bd Wpre hwp)
    (by rw [hpost]; exact toVec_sum_amp de fuel c dim v a bd Wpost hwq)
    (fun j hj => hact j (List.mem_range.mp hj)) hsub hloc

/-! ## §2 The double-Σ shape `Σ x < bdx . Σ y < bdy . α(e) * W` as a flat vector sum -/

/-- the pairs `(x, y)` with `x < Nx`, `y < Ny`, `x`-major -/
def pairsBelow (Nx Ny : Nat) : List (Nat × Nat) :=
  (List.range Nx).flatMap (fun x => (List.range Ny).map (fun y => (x, y)))

/-- the double Σ-ket at any amplitude family is the amplitude-weighted sum of its basis vectors,
indexed by the pairs; the inner bound may not depend on the outer binder, and the amplitude
argument `e` evaluates to `idx x y` -/
theorem toVec_sum2_amp (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (vx vy a : String) (bdx bdy e : SExpr) (W : Writer) (hW : isBasisWriter W = true)
    (Ny : Nat) (hy : ∀ x : Nat, toN (SExpr.evalF de fuel (c.withVar vx (x : ℂ)) bdy) = Ny)
    (idx : Nat → Nat → Nat)
    (hidx : ∀ x y : Nat,
      toN (SExpr.evalF de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) e) = idx x y) :
    Ket.toVec de fuel c dim (.sum vx bdx (.sum vy bdy (.smul (.amp a e) (.w W))))
      = ((pairsBelow (toN (SExpr.evalF de fuel c bdx)) Ny).map (fun p =>
          c.lookupAmp a (idx p.1 p.2) • f_to_vec dim
            (basisOf de fuel ((c.withVar vx (p.1 : ℂ)).withVar vy (p.2 : ℂ)) W
              (fun _ => false)))).sum := by
  have inner : ∀ x : Nat, Ket.toVec de fuel (c.withVar vx (x : ℂ)) dim
        (.sum vy bdy (.smul (.amp a e) (.w W)))
      = ((List.range Ny).map (fun y : Nat => c.lookupAmp a (idx x y) • f_to_vec dim
          (basisOf de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) W
            (fun _ => false)))).sum := by
    intro x
    rw [toVec_sum, hy x]
    have hterm : ∀ y : Nat, Ket.toVec de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) dim
          (.smul (.amp a e) (.w W))
        = c.lookupAmp a (idx x y) • f_to_vec dim
            (basisOf de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) W (fun _ => false)) := by
      intro y
      rw [toVec_smul, toVec_of_isBasis de fuel _ dim W hW, evalF_amp, lookupAmp_withVar,
        lookupAmp_withVar, hidx x y]
    have hcast : (do let j ← List.range Ny; pure ((j : Nat) : ℂ) : List ℂ)
        = (List.range Ny).map (fun j : Nat => ((j : Nat) : ℂ)) := List.flatMap_pure_eq_map _ _
    have hmap : List.map (fun j : ℂ => Ket.toVec de fuel ((c.withVar vx (x : ℂ)).withVar vy j) dim
          (.smul (.amp a e) (.w W))) ((List.range Ny).map (fun j : Nat => ((j : Nat) : ℂ)))
        = List.map (fun y : Nat => c.lookupAmp a (idx x y) • f_to_vec dim
            (basisOf de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) W (fun _ => false)))
          (List.range Ny) := by
      rw [List.map_map]
      exact List.map_congr_left (fun y _ => hterm y)
    rw [hcast, hmap]
  rw [toVec_sum]
  have hcast : (do let j ← List.range (toN (SExpr.evalF de fuel c bdx)); pure ((j : Nat) : ℂ)
        : List ℂ)
      = (List.range (toN (SExpr.evalF de fuel c bdx))).map (fun j : Nat => ((j : Nat) : ℂ)) :=
    List.flatMap_pure_eq_map _ _
  have hmap : List.map (fun j : ℂ => Ket.toVec de fuel (c.withVar vx j) dim
        (.sum vy bdy (.smul (.amp a e) (.w W))))
      ((List.range (toN (SExpr.evalF de fuel c bdx))).map (fun j : Nat => ((j : Nat) : ℂ)))
      = List.map (fun x : Nat => ((List.range Ny).map (fun y : Nat =>
          c.lookupAmp a (idx x y) • f_to_vec dim
            (basisOf de fuel ((c.withVar vx (x : ℂ)).withVar vy (y : ℂ)) W (fun _ => false)))).sum)
        (List.range (toN (SExpr.evalF de fuel c bdx))) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => inner x)
  rw [hcast, hmap, pairsBelow, List.map_flatMap, sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [List.map_map]
  rfl

end FormalRV.QParamSpec.Hoare
