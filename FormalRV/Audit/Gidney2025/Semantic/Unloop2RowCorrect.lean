/-
  FormalRV.Audit.Gidney2025.Semantic.Unloop2RowCorrect —
  ★★★★★★★★ **`70_Gidney2025.prog`'s `gUnloop2` MEETS ITS SPEC.**

  ⚠ THIS ROW IS NOT THE MIRROR OF `gLoop2`'s.  Its `assumes` writes `pyLoop2(D, cl, modulus, x0)`
  onto the band and its `ensures` demands `x0` back, so the row is only true because
  `Loop2Inverse.pyUnloop2_inverts_pyLoop2` holds — arithmetic the forward row never needed.

  Everything else is the forward recipe:
    * the CHANNEL  — `Unloop2Row.MxLC_gUnloop2_full`
    * the LOWERING — `Unloop2Row.gUnloop2_lower`
    * the VALUE    — `Unloop2LoopValue.gPyUnloop2_value` and `Loop2LoopValue.gPyLoop2_value`
                     (BOTH: the `assumes` cites the forward function, the circuit runs the inverse)
    * the JOIN     — `Unloop2FoldState.u2Fold_target_inverts` / `_carry`

  ⚠ THE `ensures`' SECOND FACTOR IS A ONE-WIRE BAND, `q[dlogBase + 3*(D-1)]`, not a strided one —
  and it lands on the `%3 = 0` residue, so it is discharged by the same carry lemma.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Unloop2FoldState
import FormalRV.Audit.Gidney2025.Semantic.Loop2RowCorrect

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Unloop2RowCorrect

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer Space)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusMxLCFold (foldMap)
open FormalRV.QParamSpec.MeasAdder (bandMix)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gGadgets)
open FormalRV.Audit.Gidney2025.Loop2Arith (loop2StepNat unloop2StepNat)
open FormalRV.Audit.Gidney2025.Loop2LoopValue (gPyLoop2_value)
open FormalRV.Audit.Gidney2025.Unloop2LoopValue (gPyUnloop2_value)
open FormalRV.Audit.Gidney2025.Loop2Row (gU2Row)
open FormalRV.Audit.Gidney2025.Unloop2Row (u2F u2Cell MxLC_gUnloop2_full gUnloop2_lower)
open FormalRV.Audit.Gidney2025.Unloop2FoldState (u2Fold_target_inverts u2Fold_target_carry)
open FormalRV.Audit.Gidney2025.Loop2RowCorrect (writerCells_strided_const_mem)

/-! ## §1 THE BANDS AND THE TWO VALUES, READ OFF THE PARSE -/

def u2Lo1 : SExpr := (SExpr.var "dlogBase").add (.lit 1)
def u2Top : SExpr := (SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))
def u2Band1 : Band := .strided .q u2Lo1 (u2Top.add (.lit 1)) (.lit 3)
def u2Flag : SExpr :=
  (SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "D").sub (.lit 1)))

def u2PreVal : SExpr :=
  SExpr.app "pyLoop2" [.var "D", .var "cl", .var "modulus", .var "x0"]

def u2Pre : Writer := .ketE u2PreVal u2Band1
def u2Post : Writer :=
  .tensor (.ketE (SExpr.var "x0") u2Band1) (.ketConst false (Band.one .q u2Flag))

/-! ## §2 THE PINS -/

theorem gU2Row_is_a_full_triple :
    (gU2Row.assumes.isSome && gU2Row.ensures.isSome) = true := rfl

theorem u2_binders :
    gU2Row.binders = [("x0", some ((SExpr.lit 2).pow (.var "D")))] := rfl

theorem u2_assumes : gU2Row.assumes = some { ket := .w u2Pre } := rfl

theorem u2_ensures : gU2Row.ensures = some { ket := .w u2Post } := rfl

/-! ## §3 ★★★★★★★★ THE ROW -/

set_option maxHeartbeats 8000000 in
/-- ★★★★★★★★ **`70_Gidney2025`'s `gUnloop2` MEETS ITS SPEC.**

The inverse loop takes the register from `pyLoop2(D, cl, modulus, x0)` back to `x0`, at every `x0`
the block admits, and leaves `q[dlogBase + 3*(D-1)]` at `|0⟩`.

⚠ TRUE ONLY BECAUSE OF THE INVERSE.  Unlike `gLoop2_correct`, this row cannot be read off the
circuit's own fold: the fold computes `pyUnloop2`, and the `ensures` asks for `x0`.  What closes
the gap is `pyUnloop2_inverts_pyLoop2`, which is arithmetic, unconditional, and new.

⚠ THE FUEL IS THE `ensures`/`assumes` TEXT: `pyLoop2` is a recursive define, so the row is at
`2*(D-cl) + F + 6` — set by the ASSUMES here, since the `ensures` is just `x0`. -/
theorem gUnloop2_correct (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hDC : c.lookupVar "D" = ((D : Nat) : ℂ))
    -- the `requires`, VERBATIM
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hmd : modulus < 2 ^ cl)
    (hdimreq : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    specTriple gU2Row gDefs (2 * (D - cl) + F + 6) c dim
      (comAsc (u2Cell dim cl modulus dlogBase cb) (D - cl)) := by
  refine FormalRV.QParamSpec.CorpusMeasAdder.specTriple_of_basis_mixture
    gU2Row gDefs (2 * (D - cl) + F + 6) c dim _ u2Pre u2Post u2_assumes u2_ensures rfl ?_
  rw [u2_binders]
  intro x0v _
  set cc : Ctx := c.withVar "x0" ((x0v : Nat) : ℂ) with hcc
  have hcl' : cc.lookupVar "cl" = ((cl : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hclC
  have hmd' : cc.lookupVar "modulus" = ((modulus : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hmdC
  have hdb' : cc.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hdbC
  have hD' : cc.lookupVar "D" = ((D : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hDC
  have hx0' : cc.lookupVar "x0" = ((x0v : Nat) : ℂ) := by rw [hcc]; rfl
  have vcl : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "cl") = ((cl : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcl'
  have vmd : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "modulus") = ((modulus : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmd'
  have vdb : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "dlogBase") = ((dlogBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hdb'
  have vD : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "D") = ((D : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hD'
  have vx0 : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "x0") = ((x0v : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hx0'
  have hSt : ∀ f, SExpr.evalF gDefs f cc (SExpr.lit 3) = ((3 : Nat) : ℂ) :=
    fun f => valN_lit _ _ _ _
  have hTop : ∀ f, SExpr.evalF gDefs f cc u2Top = ((dlogBase + 3 * D : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase (3 * D) (vdb _)
      (valN_mul _ _ _ _ _ 3 D (valN_lit _ _ _ _) (vD _))
  have hLo1 : ∀ f, SExpr.evalF gDefs f cc u2Lo1 = ((dlogBase + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 1 (vdb _) (valN_lit _ _ _ _)
  have hHi1 : ∀ f, SExpr.evalF gDefs f cc (u2Top.add (.lit 1))
      = ((dlogBase + 3 * D + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * D) 1 (hTop _) (valN_lit _ _ _ _)
  have hFlag : ∀ f, SExpr.evalF gDefs f cc u2Flag = ((dlogBase + 3 * (D - 1) : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase (3 * (D - 1)) (vdb _)
      (valN_mul _ _ _ _ _ 3 (D - 1) (valN_lit _ _ _ _)
        (valN_sub _ _ _ _ _ D 1 (vD _) (valN_lit _ _ _ _) (by omega)))
  have hb1 : Band.wires gDefs (2 * (D - cl) + F + 6) cc u2Band1
      = strideWires (dlogBase + 1) 3 D := by
    rw [u2Band1, wires_strided_q gDefs _ cc _ _ _ (dlogBase + 1) (dlogBase + 3 * D + 1) 3
      (hLo1 _) (hHi1 _) (hSt _) (by omega),
      show (dlogBase + 3 * D + 1 - (dlogBase + 1) + 3 - 1) / 3 = D from by omega]
  -- the forward value the `assumes` writes
  have hfwd : SExpr.evalF gDefs (2 * (D - cl) + F + 6) cc u2PreVal
      = (((List.range (D - cl)).foldl
            (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v : Nat) : ℂ) :=
    gPyLoop2_value F cc _ _ _ _ D cl modulus x0v (vD _) (vcl _) (vmd _) (vx0 _) hclD
  have hbasis : basisOf gDefs (2 * (D - cl) + F + 6) cc u2Pre (fun _ => false)
      = writeBits (strideWires (dlogBase + 1) 3 D)
          ((List.range (D - cl)).foldl
            (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v) (fun _ => false) := by
    show writeBits (Band.wires gDefs _ cc u2Band1)
        (FormalRV.QParamSpec.QParamSpec.toN (SExpr.evalF gDefs _ cc u2PreVal)) _ = _
    rw [hb1, valN_toN hfwd]
  have hrec : ∀ i, i < (D - cl) * (D + cl - 2) →
      writeBits (strideWires (dlogBase + 1) 3 D)
        ((List.range (D - cl)).foldl
          (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v)
        (fun _ => false) (cb + i) = false := by
    intro i _
    exact writeBits_stride_off (dlogBase + 1) 3 _ D _ _ (fun k hk he => by omega)
  refine Exists.intro (bandMix dim cb ((D - cl) * (D + cl - 2))
      (foldMap (u2F dlogBase cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 D)
          ((List.range (D - cl)).foldl
            (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v) (fun _ => false))))
    (And.intro (FormalRV.QParamSpec.CorpusMeasAdder.bandMix_conjT dim cb _ _)
      (And.intro ?_ ?_))
  · refine FormalRV.QParamSpec.CorpusMeasAdder.bandMix_support dim cb _
      ((D - cl) * (D + cl - 2)) _ ?_
    intro h hh
    refine writer_proj_support gDefs (2 * (D - cl) + F + 6) cc dim _ rfl h ?_
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · obtain ⟨j, hj, e1, e2⟩ := FormalRV.QParamSpec.CorpusStridedBand.writerCells_strided_mem
        gDefs _ cc _ _ _ _ (dlogBase + 1) (dlogBase + 3 * D + 1) 3 D x0v
        (hLo1 _) (hHi1 _) (hSt _) (by omega) (by omega) (vx0 _) q hq1
      refine ⟨by omega, ?_⟩
      rw [e1, e2, hh (dlogBase + 1 + 3 * j) (by omega)]
      exact u2Fold_target_inverts dlogBase D cl modulus D x0v j hcl hclD (le_refl D) hmd hj
    · have hw : Band.wires gDefs (2 * (D - cl) + F + 6) cc (Band.one Space.q u2Flag)
          = [dlogBase + 3 * (D - 1)] :=
        wires_one_q gDefs _ cc u2Flag (dlogBase + 3 * (D - 1)) (hFlag _)
      simp only [writerCells, hw, List.zipIdx, List.map_cons, List.map_nil,
        List.mem_singleton] at hq2
      subst hq2
      refine ⟨by omega, ?_⟩
      rw [hh (dlogBase + 3 * (D - 1)) (by omega)]
      exact u2Fold_target_carry dlogBase D cl modulus D _ (D - 1) hcl hclD (le_refl D) hmd
  · show c_eval (comAsc (u2Cell dim cl modulus dlogBase cb) (D - cl))
        (pureOf dim (basisOf gDefs (2 * (D - cl) + F + 6) cc u2Pre (fun _ => false))) = _
    rw [hbasis]
    exact MxLC_gUnloop2_full dim D cl modulus dlogBase cb hcl hclD hsep hdimreq _ hrec

/-! ## §4 ★★★★★★★★ AT THE ARTIFACT'S OWN CALL -/

/-- ★★★★★★★★ **`gUnloop2` AS THE `.prog` WRITES IT SATISFIES `gUnloop2` AS THE `.prog` SPECIFIES
IT.** -/
theorem gUnloop2_row_at_the_lowered_call
    (F FE : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (env venv : List (String × Nat)) (C : BaseCom dim)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hDC : c.lookupVar "D" = ((D : Nat) : ℂ))
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hmd : modulus < 2 ^ cl)
    (hdimreq : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hC : (elabAt gGadgets [] (FE + 28) env
        (Circ.call "gUnloop2"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some C) :
    specTriple gU2Row gDefs (2 * (D - cl) + F + 6) c dim C := by
  rw [gUnloop2_lower dim D cl modulus dlogBase cb FE hcl hclD env venv] at hC
  rw [(Option.some.inj hC).symm]
  exact gUnloop2_correct F c dim D cl modulus dlogBase cb hclC hmdC hdbC hDC hcl hclD hmd
    hdimreq hsep

/-! ## §5 CONTROLS -/

/-- ⚠ ANTI-VACUITY — **THE `ensures` IS NOT THE `assumes` RESTATED.**  The `assumes` writes
`pyLoop2(x0)` and the `ensures` demands `x0` back.  At `D=4, cl=2, modulus=3` those differ at 15 of
the 16 inputs the block admits — so the row is a real claim that the register is restored.

⚠ MEASURED, AND THE FIRST VERSION OF THIS CONTROL WAS FALSE.  `gUnloop2`'s domain is `2^D = 16`,
not the forward block's `modulus * 2^(D-cl) = 12`, and over the WIDER domain there is exactly one
fixed point (`x0 = 15`).  `decide` refuted the "differs everywhere" phrasing outright. -/
theorem assumes_and_ensures_differ_almost_everywhere :
    ((List.range 16).filter
      (fun x0 => decide
        ((List.range (4 - 2)).foldl (fun x t => loop2StepNat 2 3 x (4 - 1 - t)) x0 = x0))).length
      = 1 := by
  decide

/-- ⚠ ANTI-VACUITY — the `requires` bundle is satisfiable. -/
theorem row_hypotheses_are_satisfiable :
    (2:Nat) ≤ 2 ∧ (2:Nat) ≤ 4 ∧ (3:Nat) < 2 ^ 2
      ∧ 18 + (4 - 2) * (4 + 2 - 2) ≤ 30 ∧ 0 + 3 * (4 + 2) ≤ 18 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end FormalRV.Audit.Gidney2025.Unloop2RowCorrect
