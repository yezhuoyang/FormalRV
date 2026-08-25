import FormalRV.QParamSpec.Corpus.Lookup.ListDriver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.SegCohD2

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 THE ACTUAL LOWERING — total, and pinned without a `.getD` default -/

/-- ★★★★ **THE LOWERING IS TOTAL AT THE GROUND FUEL.**  `Circ.toBaseCom` returns `none` on an
    un-inlined `.call`, an `.inv` or a `.prim`; at `d = 2` and fuel 19 (`lkSeg_ground_fuel`) it
    returns `some`.  ⚠ Stated as `isSome`, so no `.getD Com.cskip` can turn a refusal into a true
    theorem about the identity. -/
theorem lkSeg_lowering_is_total :
    ((elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0).isSome = true := rfl

/-- ★★★★★ **THE BLOCK'S OWN CHANNEL.**  `Option.get`, discharged by the theorem above — this is
    the `C` every statement below is about, not an arbitrary `BaseCom 10`. -/
noncomputable def lkSegC : BaseCom 10 :=
  ((elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0).get lkSeg_lowering_is_total

theorem lkSegC_is_the_lowering :
    (elabAt lkGadgets aenvT 19 env2 lkSegBody).toBaseCom aenvT 10 env2 0 = some lkSegC :=
  (Option.some_get lkSeg_lowering_is_total).symm

/-! ## §2 ★★★★★★ THE COLLISION — `assumes` CANNOT SEE `u = 2`, `ensures` CAN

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

/-- ⚠⚠⚠ **THE INPUT STATE IS THE SAME AT `u = 0` AND AT `u = 2`.**  `|u⟩_q[ctlW]` is a ONE-wire
    band, so `writeBits` writes `Nat.testBit u 0` and nothing else — and `testBit 0 0 = testBit 2 0`.
    This is the half of the refutation that does the work: the hypothesis of
    `lkSeg_row_at_d2_of_run` fixes `c_eval C` on this ONE vector twice, with two different
    right-hand sides. -/
theorem lkSeg_inVec_collides_u0_u2 (jy : Nat) (g : ℕ → ℂ) : inVec jy 0 g = inVec jy 2 g := by
  rw [inVec_eq, inVec_eq]
  unfold Ket.toVec
  simp [lkSegPreKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupAmp, toN, toI, writeBits, setAt]

/-- …and the same at `u = 1` vs `u = 3`. -/
theorem lkSeg_inVec_collides_u1_u3 (jy : Nat) (g : ℕ → ℂ) : inVec jy 1 g = inVec jy 3 g := by
  rw [inVec_eq, inVec_eq]
  unfold Ket.toVec
  simp [lkSegPreKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupAmp, toN, toI, writeBits, setAt]

/-- ⚠⚠ **THE CONSEQUENCE, AS ONE LINE.**  Any `C` satisfying `lkSeg_row_at_d2_of_run`'s hypothesis
    must send ONE input to TWO right-hand sides.  So the hypothesis is satisfiable IF AND ONLY IF
    those two right-hand sides coincide — and the numerics say they do not (`|out(.,0) - out(.,2)|`
    = 7.0e-01 at every `jy`; the run-vs-target residual at `ju = 2` is 6.125e-02, entirely on
    wire 5).  ★ Stated as an implication rather than as `False` so that it carries no unproved
    inequality: it is the exact shape of the defect and it is fully proved. -/
theorem lkSeg_run_hypothesis_forces_two_targets_to_agree (C : BaseCom 10)
    (h : ∀ (jy ju : Nat) (g : ℕ → ℂ),
      c_eval C (inVec jy ju g * (inVec jy ju g)ᴴ)
        = branchSum 10 (allMasks [7, 8, 9])
            ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ)))
    (jy : Nat) (g : ℕ → ℂ) :
    branchSum 10 (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (outVec jy 0 g * (outVec jy 0 g)ᴴ))
      = branchSum 10 (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (outVec jy 2 g * (outVec jy 2 g)ᴴ)) := by
  rw [← h jy 0 g, ← h jy 2 g, lkSeg_inVec_collides_u0_u2 jy g]

/-! ## §3 ★★★★★★ THE CORRECTED REDUCTION — the hypothesis on the BINDER RANGE

★ `specTriple`'s prefix is `∀ y < 2^W . ∀ u < 2 . ∀α`; `lkSeg_row_at_d2_of_branches` throws both
bounds away.  Keeping them costs two `rfl`-shaped arithmetic facts and buys a hypothesis that is
not refuted by §2. -/

/-- the `y` binder's bound, evaluated at `ctx2`. -/
theorem lkSeg_ybound : toN (SExpr.evalF lkDefs 64 ctx2 ((SExpr.lit 2).pow (SExpr.var "W"))) = 4 := by
  simp [ctx2, SExpr.evalF, Ctx.lookupVar, toN, toI]
  norm_num
  rfl

/-- the `u` binder's bound, in the context the `y` binder hands on. -/
theorem lkSeg_ubound (jy : Nat) :
    toN (SExpr.evalF lkDefs 64 (ctx2.withVar "y" ((jy : Nat) : ℂ)) (SExpr.lit 2)) = 2 := by
  simp [ctx2, Ctx.withVar, SExpr.evalF, toN, toI]

/-- ★★★★★★★ **THE ROW AT `d = 2`, FROM A HYPOTHESIS THAT IS NOT SELF-CONTRADICTORY.**
    Identical conclusion to `lkSeg_row_at_d2_of_run`; the hypothesis is restricted to exactly the
    range the block's own `∀` prefix quantifies over. -/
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


/-! ## §5 ★★★★★★ THE TWO TARGETS ARE DIFFERENT — `outVec` DOES see bit 1 of `u`

The `define` table, off the parse, so the `xorLow` recursion can be evaluated. -/

theorem find_bit :
    lkDefs.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e", "k"],
                       body := ((SExpr.var "e").shr (SExpr.var "k")).mod (SExpr.lit 2) }) := rfl

theorem find_xorLow :
    lkDefs.find? (fun p => p.1 == "xorLow")
      = some ("xorLow",
          { params := ["k", "x", "y"],
            body := SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.lit 0)
              ((SExpr.app "xorLow"
                  [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"]).add
                (((SExpr.lit 2).pow ((SExpr.var "k").sub (SExpr.lit 1))).mul
                  ((SExpr.app "bit" [SExpr.var "x", (SExpr.var "k").sub (SExpr.lit 1)]).xor
                    (SExpr.app "bit"
                      [SExpr.var "y", (SExpr.var "k").sub (SExpr.lit 1)])))) }) := rfl

theorem four : (⌊((2 : ℂ) ^ (2:ℤ)).re⌋).toNat = 4 := by norm_num; rfl

/-- entry `(0,0)` of the target at `u = 0`: the all-zero basis index carries `α(0)`. -/
theorem outVec_u0_entry (g : ℕ → ℂ) : outVec 0 0 g 0 0 = g 0 := by
  unfold outVec Ket.toVec
  simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    find_bit, find_xorLow, cmpHolds, f_to_vec, basis_vector, funbool_to_nat, four,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Nat.testBit]

/-- ⚠⚠ …and at `u = 2` it is ZERO, because `xorLow(2, 0, 2*T[k]) = 2` puts wire 5 at `|1⟩`. -/
theorem outVec_u2_entry (g : ℕ → ℂ) : outVec 0 2 g 0 0 = 0 := by
  unfold outVec Ket.toVec
  simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
    SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
    find_bit, find_xorLow, cmpHolds, f_to_vec, basis_vector, funbool_to_nat, four,
    List.range_succ, List.sum_cons, List.sum_nil, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Nat.testBit]
  intro _ h2
  norm_num [Nat.shiftRight_eq_div_pow, show Nat.xor 0 1 = 1 from rfl,
    show ((2 : ℤ)).toNat = 2 from rfl] at h2

/-- ⚠⚠⚠ **THE OTHER HALF OF THE REFUTATION.**  The `ensures` at `u = 0` and at `u = 2` are DIFFERENT
    states — while §2 shows the `assumes` at those two points is the SAME state.  So
    `lkSeg_row_at_d2_of_run`'s hypothesis pins one channel output against two different targets. -/
theorem lkSeg_outVec_differs_u0_u2 (g : ℕ → ℂ) (hg : g 0 ≠ 0) :
    outVec 0 0 g ≠ outVec 0 2 g := by
  intro hcon
  have e : outVec 0 0 g 0 0 = outVec 0 2 g 0 0 := by rw [hcon]
  rw [outVec_u0_entry, outVec_u2_entry] at e
  exact hg e

/-- ★ the witness that the hypothesis of `lkSeg_outVec_differs_u0_u2` is satisfiable: `α ≡ 1`. -/
theorem lkSeg_outVec_differs_witness : outVec 0 0 (fun _ => 1) ≠ outVec 0 2 (fun _ => 1) :=
  lkSeg_outVec_differs_u0_u2 _ one_ne_zero

/-! ## §6 ★★★★★★ THE RESIDUAL GOAL, SELF-CONTAINED AND AGAINST THE REAL CHANNEL -/

/-- ★★★★★★★ **THE EXACT REMAINING OBLIGATION for `unaryQROMSegCoh` at `d = 2`.**
    Numerically true: worst residual `1.804e-16` over `jy < 4`, `ju < 2` and five `α`
    (`delta_0`, `delta_3`, uniform, real, complex), against the lowering `lkSegC` itself. -/
noncomputable def lkSegResidual : Prop :=
  ∀ jy < 4, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval lkSegC (inVec jy ju g * (inVec jy ju g)ᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ))

/-- ★ …and it closes the row. -/
theorem lkSeg_row_at_d2_of_residual (h : lkSegResidual) :
    specTriple lkSegReq lkDefs 64 ctx2 10 lkSegC :=
  lkSeg_row_at_d2_of_run_bounded lkSegC h

#print axioms lkSeg_lowering_is_total
#print axioms lkSegC_is_the_lowering
#print axioms lkSegPre_ket
#print axioms inVec_eq
#print axioms lkSeg_inVec_collides_u0_u2
#print axioms lkSeg_inVec_collides_u1_u3
#print axioms lkSeg_run_hypothesis_forces_two_targets_to_agree
#print axioms lkSeg_ybound
#print axioms lkSeg_ubound
#print axioms lkSeg_row_at_d2_of_run_bounded
#print axioms find_bit
#print axioms find_xorLow
#print axioms four
#print axioms outVec_u0_entry
#print axioms outVec_u2_entry
#print axioms lkSeg_outVec_differs_u0_u2
#print axioms lkSeg_outVec_differs_witness
#print axioms lkSeg_row_at_d2_of_residual


/-! ## §7 ★★★★★★★ THE REFUTATION — NO CHANNEL SATISFIES THE UNBOUNDED HYPOTHESIS -/

theorem proj_false_list (dim w : Nat) (hw : w < dim) :
    ∀ (M : List (ℂ × (Nat → Bool))), (∀ p ∈ M, p.2 w = false) →
      BaseUCom.proj w dim false * (M.map (fun p => p.1 • f_to_vec dim p.2)).sum
        = (M.map (fun p => p.1 • f_to_vec dim p.2)).sum
  | [],     _ => by simp
  | p :: t, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [f_to_vec_proj_eq dim w hw false p.2 (h p (by simp)),
        proj_false_list dim w hw t (fun q hq => h q (by simp [hq]))]

theorem outVec_supp0 (g : ℕ → ℂ) (w : Nat) (hw : w = 7 ∨ w = 8 ∨ w = 9) :
    BaseUCom.proj w 10 false * outVec 0 0 g = outVec 0 0 g := by
  rcases hw with rfl | rfl | rfl <;>
  · unfold outVec Ket.toVec
    refine proj_false_list 10 _ (by norm_num) _ ?_
    simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
      SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
      find_bit, find_xorLow, cmpHolds, four, List.range_succ, Nat.testBit]

theorem outVec_supp2 (g : ℕ → ℂ) (w : Nat) (hw : w = 7 ∨ w = 8 ∨ w = 9) :
    BaseUCom.proj w 10 false * outVec 0 2 g = outVec 0 2 g := by
  rcases hw with rfl | rfl | rfl <;>
  · unfold outVec Ket.toVec
    refine proj_false_list 10 _ (by norm_num) _ ?_
    simp [lkSegKet, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote, Band.wires,
      SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits, setAt,
      find_bit, find_xorLow, cmpHolds, four, List.range_succ, Nat.testBit]

theorem outVec_forget (ju : Nat) (g : ℕ → ℂ)
    (hs : ∀ w, w = 7 ∨ w = 8 ∨ w = 9 → BaseUCom.proj w 10 false * outVec 0 ju g = outVec 0 ju g) :
    forgetRest 10 [7,8,9] (outVec 0 ju g * (outVec 0 ju g)ᴴ)
      = outVec 0 ju g * (outVec 0 ju g)ᴴ := by
  refine forgetRest_of_support 10 [7,8,9] _ ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro w hw
    rw [← Matrix.mul_assoc, hs w (by simpa using hw)]

/-- ★★★★★★★ **`lkSeg_row_at_d2_of_run` IS VACUOUS: ITS HYPOTHESIS HAS NO MODEL.** -/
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

#print axioms proj_false_list
#print axioms outVec_supp0
#print axioms outVec_supp2
#print axioms outVec_forget
#print axioms lkSeg_run_hypothesis_is_unsatisfiable

end FormalRV.QParamSpec.CorpusLookup.SegCohD2
