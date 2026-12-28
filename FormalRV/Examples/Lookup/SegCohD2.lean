import FormalRV.Examples.Lookup.ListDriver

/-!
# The `unaryQROMSegCoh` row at `d = 2`: the lowering and the bounded reduction

This module pins the channel `lkSegC` of `Lookup.prog`'s `unaryQROMSegCoh` block at `d = 2` to the
block's own total lowering (`lkSeg_lowering_is_total`, `lkSegC_is_the_lowering`). It shows that the
run hypothesis of the reduction, if taken over all `y` and `u`, has no model: the one-wire control
band makes the input state equal at `u = 0` and `u = 2` (`lkSeg_inVec_collides_u0_u2`) while the
targets differ (`lkSeg_outVec_differs_u0_u2`), so `lkSeg_run_hypothesis_is_unsatisfiable` derives
`False`. It proves the reduction `lkSeg_row_at_d2_of_run_bounded`, whose hypothesis ranges only over
the binder bounds `y < 4` and `u < 2`, and states the circuit fact `lkSegResidual` about `lkSegC`,
which gives the row by `lkSeg_row_at_d2_of_residual` and is proved in `SegCohD2Run`. -/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.SegCohD2

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 The actual lowering — total, and pinned without a `.getD` default -/

/-- **The lowering is total at the ground fuel.**  `Circ.toBaseCom` returns `none` on an
    un-inlined `.call`, an `.inv` or a `.prim`; at `d = 2` and fuel 19 (`lkSeg_ground_fuel`) it
    returns `some`.  Stated as `isSome`, so no `.getD Com.cskip` can turn a refusal into a true
    theorem about the identity. -/
theorem lkSeg_lowering_is_total :
    ((elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0).isSome = true := rfl

/-- **The block's own channel.**  `Option.get`, discharged by the theorem above — this is
    the `C` every statement below is about, not an arbitrary `BaseCom 10`. -/
noncomputable def lkSegC : BaseCom 10 :=
  ((elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0).get lkSeg_lowering_is_total

theorem lkSegC_is_the_lowering :
    (elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0 = some lkSegC :=
  (Option.some_get lkSeg_lowering_is_total).symm

/-! ## §2 The collision — `assumes` cannot see `u = 2`, `ensures` can

`lkSegPre` is the block's own `assumes` (`lkSegPre_is_the_parse`), written out so `Ket.denote`
can be unfolded on it. -/

/-- the `assumes` ket, as the file parses it. -/
noncomputable def lkSegPreKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE (.var "y")
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketE (.var "u") (Band.one .q (.var "ctlW"))))))

theorem lkSegPre_ket : lkSegPre.ket = lkSegPreKet := rfl

theorem inVec_eq (jy ju : Nat) (g : ℕ → ℂ) :
    inVec jy ju g = Ket.toVec lkDefs 64 (ctxAt jy ju g) 10 lkSegPreKet := by
  rw [inVec, Assertion.toVec, lkSegPre_ket]

/-- **The input state is the same at `u = 0` and at `u = 2`.**  `|u⟩_q[ctlW]` is a one-wire
    band, so `writeBits` writes `Nat.testBit u 0` and nothing else — and
    `testBit 0 0 = testBit 2 0`. A run hypothesis over all `u` therefore fixes `c_eval C` on this
    vector twice, with two different right-hand sides. -/
theorem lkSeg_inVec_collides_u0_u2 (jy : Nat) (g : ℕ → ℂ) : inVec jy 0 g = inVec jy 2 g := by
  rw [inVec_eq, inVec_eq]
  unfold Ket.toVec
  simp [lkSegPreKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupAmp, toN, toI, writeBits]

/-- …and the same at `u = 1` vs `u = 3`. -/
theorem lkSeg_inVec_collides_u1_u3 (jy : Nat) (g : ℕ → ℂ) : inVec jy 1 g = inVec jy 3 g := by
  rw [inVec_eq, inVec_eq]
  unfold Ket.toVec
  simp [lkSegPreKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupAmp, toN, toI, writeBits]

/-- A channel `C` that satisfies the run hypothesis over all `jy` and `ju` sends one input to the
right-hand sides at `ju = 0` and at `ju = 2`, so these must agree. By
`lkSeg_run_hypothesis_is_unsatisfiable` they do not. -/
theorem lkSeg_run_hypothesis_forces_two_targets_to_agree (C : BaseCom 10)
    (h : ∀ (jy ju : Nat) (g : ℕ → ℂ),
      c_eval C (inVec jy ju g * (inVec jy ju g)ᴴ)
        = branchSum 10 (allMasks [7, 8, 9])
            ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ)))
    (jy : Nat) (g : ℕ → ℂ) :
    branchSum 10 (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (outVec jy 0 g * (outVec jy 0 g)ᴴ))
      = branchSum 10 (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (outVec jy 2 g * (outVec jy 2 g)ᴴ)) := by
  rw [← h jy 0 g, ← h jy 2 g, lkSeg_inVec_collides_u0_u2 jy g]

/-! ## §3 The reduction, with the hypothesis on the binder range

`specTriple`'s prefix is `∀ y < 2^W . ∀ u < 2 . ∀α`. The hypothesis below keeps both bounds, which
§2 shows to be necessary for `u`. -/

/-- the `y` binder's bound, evaluated at `ctx2`. -/
theorem lkSeg_ybound : toN (SExpr.evalF lkDefs 64 ctx2 ((SExpr.lit 2).pow (SExpr.var "W"))) =
    4 := by
  simp [ctx2, SExpr.evalF, Ctx.lookupVar, toN, toI]
  norm_num

/-- the `u` binder's bound, in the context the `y` binder hands on. -/
theorem lkSeg_ubound (jy : Nat) :
    toN (SExpr.evalF lkDefs 64 (ctx2.withVar "y" ((jy : Nat) : ℂ)) (SExpr.lit 2)) = 2 := by
  simp [ctx2, Ctx.withVar, SExpr.evalF, toN, toI]

/-- The row at `d = 2` from a run of `C`. The hypothesis ranges over exactly the points that the
block's own `∀` prefix quantifies over. -/
theorem lkSeg_row_at_d2_of_run_bounded (C : BaseCom 10)
    (h : ∀ jy < 4, ∀ ju < 2, ∀ g : ℕ → ℂ,
      c_eval C (inVec jy ju g * (inVec jy ju g)ᴴ)
        = branchSum 10 (allMasks [7, 8, 9])
            ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ))) :
    specTriple lkSegReq lkDefs 64 ctx2 10 C := by
  intro jy hjy ju hju g
  rw [lkSeg_ybound] at hjy
  rw [lkSeg_ubound jy] at hju
  refine satisfiesKetStab_of_branches lkDefs 64 (ctxAt jy ju g) 10 lkSegKet
    (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ)) _ ?_
    (h jy hjy ju hju g) ?_
  · rw [lkSeg_restWires_at_d2 jy ju g]; exact allMasks_sub [7, 8, 9]
  · rw [allMasks_length]
    show (2 ^ 3 : Nat) • _ = _
    rw [show (2 ^ 3 : Nat) = 8 from rfl]
    exact lkSeg_branch_core_always_exists _

/-! ## §5 The two targets are different — `outVec` does see bit 1 of `u`

The `define` table, off the parse (`find_bit`, `find_xorLow` in `Lookup/Proof.lean`), so the
`xorLow` recursion can be evaluated. -/

theorem four : (⌊((2 : ℂ) ^ (2:ℤ)).re⌋).toNat = 4 := by norm_num

/-- `four` with the natural-number exponent, the form `simp` leaves. -/
theorem four_nat : (⌊((2 : ℂ) ^ (2:ℕ)).re⌋).toNat = 4 := by norm_num

/-- entry `(0,0)` of the target at `u = 0`: the all-zero basis index carries `α(0)`. -/
theorem outVec_u0_entry (g : ℕ → ℂ) : outVec 0 0 g 0 0 = g 0 := by
  unfold outVec Ket.toVec
  simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    find_bit, find_xorLow, cmpHolds, f_to_vec, basis_vector, funbool_to_nat, four_nat,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Nat.testBit]

/-- …and at `u = 2` it is zero, because `xorLow(2, 0, 2*T[k]) = 2` puts wire 5 at `|1⟩`. -/
theorem outVec_u2_entry (g : ℕ → ℂ) : outVec 0 2 g 0 0 = 0 := by
  unfold outVec Ket.toVec
  simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    find_bit, find_xorLow, cmpHolds, f_to_vec, basis_vector, funbool_to_nat, four_nat,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Nat.testBit]
  intro _ h2
  norm_num [Nat.shiftRight_eq_div_pow, show Nat.xor 0 1 = 1 from rfl,
    show ((2 : ℤ)).toNat = 2 from rfl] at h2

/-- The `ensures` at `u = 0` and at `u = 2` are different states, while §2 shows that the `assumes`
at these two points is the same state. So a run hypothesis over all `u` demands two different
outputs for one input. -/
theorem lkSeg_outVec_differs_u0_u2 (g : ℕ → ℂ) (hg : g 0 ≠ 0) :
    outVec 0 0 g ≠ outVec 0 2 g := by
  intro hcon
  have e : outVec 0 0 g 0 0 = outVec 0 2 g 0 0 := by rw [hcon]
  rw [outVec_u0_entry, outVec_u2_entry] at e
  exact hg e

/-- the witness that the hypothesis of `lkSeg_outVec_differs_u0_u2` is satisfiable: `α ≡ 1`. -/
theorem lkSeg_outVec_differs_witness : outVec 0 0 (fun _ => 1) ≠ outVec 0 2 (fun _ => 1) :=
  lkSeg_outVec_differs_u0_u2 _ one_ne_zero

/-! ## §6 The residual goal, self-contained and against the real channel -/

/-- The circuit fact to which the `unaryQROMSegCoh` row at `d = 2` reduces, stated for the lowering
`lkSegC` itself. `SegCohD2Run` proves it (`lkSegResidual_holds`). -/
noncomputable def lkSegResidual : Prop :=
  ∀ jy < 4, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval lkSegC (inVec jy ju g * (inVec jy ju g)ᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ))

/-- …and it closes the row. -/
theorem lkSeg_row_at_d2_of_residual (h : lkSegResidual) :
    specTriple lkSegReq lkDefs 64 ctx2 10 lkSegC :=
  lkSeg_row_at_d2_of_run_bounded lkSegC h

/-! ## §7 The refutation — no channel satisfies the unbounded hypothesis -/

theorem outVec_supp0 (g : ℕ → ℂ) (w : Nat) (hw : w = 7 ∨ w = 8 ∨ w = 9) :
    BaseUCom.proj w 10 false * outVec 0 0 g = outVec 0 0 g := by
  rcases hw with rfl | rfl | rfl <;>
  · unfold outVec Ket.toVec
    refine proj_false_on_denote_sum 10 _ (by norm_num) _ ?_
    simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
      SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
      find_bit, find_xorLow, cmpHolds, List.range_succ, Nat.testBit]

theorem outVec_supp2 (g : ℕ → ℂ) (w : Nat) (hw : w = 7 ∨ w = 8 ∨ w = 9) :
    BaseUCom.proj w 10 false * outVec 0 2 g = outVec 0 2 g := by
  rcases hw with rfl | rfl | rfl <;>
  · unfold outVec Ket.toVec
    refine proj_false_on_denote_sum 10 _ (by norm_num) _ ?_
    simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
      SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
      find_bit, find_xorLow, cmpHolds, List.range_succ, Nat.testBit]

theorem outVec_forget (ju : Nat) (g : ℕ → ℂ)
    (hs : ∀ w, w = 7 ∨ w = 8 ∨ w = 9 → BaseUCom.proj w 10 false * outVec 0 ju g = outVec 0 ju g) :
    forgetRest 10 [7,8,9] (outVec 0 ju g * (outVec 0 ju g)ᴴ)
      = outVec 0 ju g * (outVec 0 ju g)ᴴ := by
  refine forgetRest_of_support 10 [7,8,9] _ ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro w hw
    rw [← Matrix.mul_assoc, hs w (by simpa using! hw)]

/-- The run hypothesis over all `jy` and `ju` has no model. -/
theorem lkSeg_run_hypothesis_is_unsatisfiable (C : BaseCom 10)
    (h : ∀ (jy ju : Nat) (g : ℕ → ℂ),
      c_eval C (inVec jy ju g * (inVec jy ju g)ᴴ)
        = branchSum 10 (allMasks [7, 8, 9])
            ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ))) :
    False := by
  have stab : ∀ ju : Nat,
      forgetRest 10 [7,8,9] (c_eval C (inVec 0 ju (fun _ => 1) * (inVec 0 ju (fun _ => 1))ᴴ))
        = forgetRest 10 [7,8,9]
            (outVec 0 ju (fun _ => 1) * (outVec 0 ju (fun _ => 1))ᴴ) := by
    intro ju
    have hs := satisfiesKetStab_of_branches lkDefs 64 (ctxAt 0 ju (fun _ => 1)) 10 lkSegKet
      (allMasks [7,8,9])
      ((8:ℂ)⁻¹ • (outVec 0 ju (fun _ => 1) * (outVec 0 ju (fun _ => 1))ᴴ)) _
      (by rw [lkSeg_restWires_at_d2 0 ju (fun _ => 1)]; exact allMasks_sub [7,8,9])
      (h 0 ju (fun _ => 1))
      (by rw [allMasks_length]
          show (2 ^ 3 : Nat) • _ = _
          rw [show (2 ^ 3 : Nat) = 8 from rfl]
          exact lkSeg_branch_core_always_exists _)
    have hs' : forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (ctxAt 0 ju (fun _ => 1)) lkSegKet))
                 (c_eval C (inVec 0 ju (fun _ => 1) * (inVec 0 ju (fun _ => 1))ᴴ))
             = forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (ctxAt 0 ju (fun _ => 1)) lkSegKet))
                 (outVec 0 ju (fun _ => 1) * (outVec 0 ju (fun _ => 1))ᴴ) := hs
    rwa [lkSeg_restWires_at_d2 0 ju (fun _ => 1)] at hs'
  have key : outVec 0 0 (fun _ => 1) * (outVec 0 0 (fun _ => 1))ᴴ
           = outVec 0 2 (fun _ => 1) * (outVec 0 2 (fun _ => 1))ᴴ := by
    rw [← outVec_forget 0 (fun _ => 1) (outVec_supp0 _),
        ← outVec_forget 2 (fun _ => 1) (outVec_supp2 _), ← stab 0, ← stab 2,
        lkSeg_inVec_collides_u0_u2 0 (fun _ => 1)]
  have e : (outVec 0 0 (fun _ => 1) * (outVec 0 0 (fun _ => 1))ᴴ) 0 0
         = (outVec 0 2 (fun _ => 1) * (outVec 0 2 (fun _ => 1))ᴴ) 0 0 := by rw [key]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    outVec_u0_entry, outVec_u2_entry] at e
  norm_num at e

end FormalRV.Examples.Lookup.SegCohD2
