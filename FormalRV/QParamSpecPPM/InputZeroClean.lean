import FormalRV.QParamSpecPPM.InputLocality

/-! Cleanliness of a fresh-resource wire that the precondition **names at zero**.

`InputLocality.input_clean` derives `CleanOn` from *disjointness*: the pool wires are clean
because the assertion does not mention them. That is the wrong direction for a precondition that
spells its idle region out, as `Shor.prog`'s does with `|0⟩_q[m+bits, dim)`. There the pool
wires *are* named, and named at zero, which is a stronger fact and must be usable as one.

Nothing else in the tree concludes `SuppAt`; every other result about it consumes one. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.InputZeroClean

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamSpecPPM.InputLocality
open Matrix

/-- A constant write over wires the list does not name leaves the wire alone. Stated for this
exact fold shape: `InputLocality.write_fold_outside` is the same fact through `wire`/`bit`
projections, and its `id x` does not match `fun g v ↦ setAt g v bit` syntactically. -/
theorem foldl_setAt_outside (bit : Bool) :
    ∀ (ws : List Nat) (w : Nat), w ∉ ws → ∀ f : BasisFn,
      (ws.foldl (fun g v ↦ setAt g v bit) f) w = f w := by
  intro ws
  induction ws with
  | nil => intro w _ f; rfl
  | cons v rest ih =>
    intro w hw f
    have hne : w ≠ v := by
      intro he
      apply hw
      rw [he]
      simp
    rw [List.foldl_cons, ih w (fun h ↦ hw (List.mem_cons_of_mem v h)) (setAt f v bit),
      setAt_outside f v w bit hne]

/-- Folding one constant bit over a wire list fixes every wire the list names. The `w ∈ rest`
case is genuine, not a convenience: a band may name a wire more than once, and every write
stores the same bit, so the last one still leaves `bit`. -/
theorem foldl_setAt_mem (bit : Bool) :
    ∀ (ws : List Nat) (w : Nat), w ∈ ws → ∀ f : BasisFn,
      (ws.foldl (fun g v ↦ setAt g v bit) f) w = bit := by
  intro ws
  induction ws with
  | nil => intro w hw; simp at hw
  | cons v rest ih =>
    intro w hw f
    rw [List.foldl_cons]
    by_cases hr : w ∈ rest
    · exact ih w hr _
    · have hv : w = v := by
        rcases List.mem_cons.mp hw with h | h
        · exact h
        · exact absurd h hr
      rw [foldl_setAt_outside bit rest w hr (setAt f v bit)]
      simp [setAt, hv]

/-- ★ A basis precondition that assigns `false` to a wire makes that wire clean. This is the
zero-pinned counterpart of `InputLocality.input_clean`, and the two cover the two ways a
precondition can leave a fresh resource idle: by not mentioning it, or by mentioning it at 0. -/
theorem clean_of_basis_zero (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (pre : Assertion) (writer : Writer)
    (hket : pre.ket = .w writer) (hbasis : isBasisWriter writer = true)
    (W : List Nat) (hbound : ∀ w ∈ W, w < dim)
    (hzero : ∀ w ∈ W, basisOf de F c writer (fun _ ↦ false) w = false) :
    CleanOn dim W (ApproximateSpec.inputDensity de F c dim pre) := by
  intro w hw
  have hv : BaseUCom.proj w dim false * Ket.toVec de F c dim pre.ket
      = Ket.toVec de F c dim pre.ket := by
    rw [hket, toVec_of_isBasis de F c dim writer hbasis]
    exact f_to_vec_proj_eq dim w (hbound w hw) false _ (hzero w hw)
  have hv' := congrArg Matrix.conjTranspose hv
  rw [Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose] at hv'
  change BaseUCom.proj w dim false *
    (Ket.toVec de F c dim pre.ket * (Ket.toVec de F c dim pre.ket)ᴴ) *
      BaseUCom.proj w dim false = _
  rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, hv']
  rfl

/-- ★★ The shape every whole-program precondition in this corpus actually has: a trailing
`|0⟩` band covering the idle region. Every wire that band names is clean, whatever the earlier
factors write, because the trailing factor is applied last. -/
theorem clean_of_trailing_zero_band (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (pre : Assertion) (l : Writer) (b : Band)
    (hket : pre.ket = .w (.tensor l (.ketConst false b)))
    (hbasis : isBasisWriter (.tensor l (.ketConst false b)) = true)
    (W : List Nat) (hbound : ∀ w ∈ W, w < dim)
    (hmem : ∀ w ∈ W, w ∈ b.wires de F c) :
    CleanOn dim W (ApproximateSpec.inputDensity de F c dim pre) := by
  refine clean_of_basis_zero de F c dim pre _ hket hbasis W hbound ?_
  intro w hw
  exact foldl_setAt_mem false _ w (hmem w hw) _

/-- Membership in a `q` range band, so a client can discharge `hmem` from plain inequalities
rather than by computing the wire list. -/
theorem mem_range_band (de : DefEnv) (F : Nat) (c : Ctx) (lo hi : SExpr) (w : Nat)
    (hlo : toN (SExpr.evalF de F c lo) ≤ w) (hhi : w < toN (SExpr.evalF de F c hi)) :
    w ∈ (Band.range Space.q lo hi).wires de F c := by
  simp only [Band.wires, beq_iff_eq, reduceCtorEq, if_false, List.mem_map, List.mem_range]
  exact ⟨w - toN (SExpr.evalF de F c lo), by omega, by omega⟩

/-- ⚠ Anti-vacuity: the hypothesis is satisfiable. A one-wire `|0⟩` band names its wire, so the
lemma is not quantified over an empty pool. -/
theorem trailing_band_names_its_wires (de : DefEnv) (F : Nat) (c : Ctx) (a : Nat) :
    a ∈ (Band.range Space.q (.lit a) (.lit (a + 1))).wires de F c := by
  simp [Band.wires, SExpr.evalF, toN, toI]

#verify_clean foldl_setAt_outside
#verify_clean foldl_setAt_mem
#verify_clean clean_of_basis_zero
#verify_clean clean_of_trailing_zero_band
#verify_clean mem_range_band
#verify_clean trailing_band_names_its_wires

end FormalRV.QParamSpecPPM.InputZeroClean
