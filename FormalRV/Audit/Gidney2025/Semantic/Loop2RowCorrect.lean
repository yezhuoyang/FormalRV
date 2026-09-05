/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2RowCorrect —
  ★★★★★★★★ **`70_Gidney2025.prog`'s `gLoop2` MEETS ITS SPEC.**

  The row itself.  Everything it consumes is already proved:

    * the CHANNEL   — `Loop2Row.MxLC_gLoop2_full`, the loop as a mixture ledger on the block's own
                      declared record band `(D-cl)*(D+cl-2)`;
    * the LOWERING  — `Loop2Row.gLoop2_lower`, the artifact's own `Circ.call "gLoop2"`;
    * the VALUE     — `Loop2LoopValue.gPyLoop2_value`, `pyLoop2` as the `loop2StepNat` fold;
    * the JOIN      — `Loop2FoldState.l2Fold_target{,_carry,_helper}`, the ledger's bit-action read
                      at all three of the `ensures`' bands.

  ⚠ THE `ensures` IS A THREE-FACTOR TENSOR — carry band `|0>`, data band `pyLoop2`, helper band
  `|0>` — so the row asserts ancilla cleanliness AND the arithmetic.  Both come from the same
  whole-basis-function equality; see `Loop2FoldState` §3b.

  ⚠ THE ROW'S FUEL IS ITS `ensures` TEXT, NOT ITS CIRCUIT.  `pyLoop2` is a RECURSIVE define, so the
  clause needs `2*(D-cl) + F + 6`; at less it silently reads `= 0`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Loop2FoldState
import FormalRV.Audit.Gidney2025.HoareLoop2Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2RowCorrect

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer Space)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMxLCFold (foldMap)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.Loop2Arith (loop2StepNat)
open FormalRV.Audit.Gidney2025.Loop2LoopValue (gPyLoop2_value)
open FormalRV.Audit.Gidney2025.Loop2Row (gL2Row l2Cell l2F l2LoopCom_eq_comAsc MxLC_gLoop2_full gLoop2_lower)
open FormalRV.Audit.Gidney2025.Loop2FoldState
  (l2Fold_target l2Fold_target_carry l2Fold_target_helper)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1 THE THREE BANDS AND THE VALUE, READ OFF THE PARSE

⚠ Every definition here is checked by a `rfl` pin in §2.  A mis-transcription of the artifact
cannot survive; it is not asserted, it is matched. -/

def l2Lo0 : SExpr := .var "dlogBase"
def l2Lo1 : SExpr := (SExpr.var "dlogBase").add (.lit 1)
def l2Lo2 : SExpr := (SExpr.var "dlogBase").add (.lit 2)
def l2Top : SExpr := (SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))
def l2Band0 : Band := .strided .q l2Lo0 l2Top (.lit 3)
def l2Band1 : Band := .strided .q l2Lo1 (l2Top.add (.lit 1)) (.lit 3)
def l2Band2 : Band := .strided .q l2Lo2 (l2Top.add (.lit 2)) (.lit 3)

def l2Val : SExpr :=
  SExpr.app "pyLoop2" [.var "D", .var "cl", .var "modulus", .var "x0"]

def l2Pre : Writer :=
  .tensor (.tensor (.ketConst false l2Band0) (.ketE (.var "x0") l2Band1))
    (.ketConst false l2Band2)

def l2Post : Writer :=
  .tensor (.tensor (.ketConst false l2Band0) (.ketE l2Val l2Band1))
    (.ketConst false l2Band2)

/-! ## §2 THE PINS -/

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gL2Row_is_a_full_triple :
    (gL2Row.assumes.isSome && gL2Row.ensures.isSome) = true := rfl

theorem l2_binders :
    gL2Row.binders
      = [("x0", some ((SExpr.var "modulus").mul ((SExpr.lit 2).pow
          ((SExpr.var "D").sub (.var "cl")))))] := rfl

theorem l2_assumes : gL2Row.assumes = some { ket := .w l2Pre } := rfl

theorem l2_ensures : gL2Row.ensures = some { ket := .w l2Post } := rfl


/-! ## §3 ONE CELL OF A STRIDED `ketConst`

`StridedBand.writerCells_strided_mem` does the `ketE` factor.  The two cleanliness factors need the
same fact for a `ketConst`, which is the easier half — the value is the constant. -/

theorem writerCells_strided_const_mem (de : FormalRV.QParamSpec.QParamSpec.DefEnv) (FF : Nat)
    (cx : Ctx) (LO HI ST : SExpr) (lo hi st n : Nat) (bit : Bool)
    (hlo : SExpr.evalF de FF cx LO = (lo : ℂ)) (hhi : SExpr.evalF de FF cx HI = (hi : ℂ))
    (hst : SExpr.evalF de FF cx ST = (st : ℂ)) (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n) :
    ∀ p ∈ writerCells de FF cx (Writer.ketConst bit (Band.strided Space.q LO HI ST)),
      ∃ j, j < n ∧ p.1 = lo + st * j ∧ p.2 = bit := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisStridedBand.wires_strided_q de FF cx LO HI ST lo hi st n
      hlo hhi hst hst0 hn, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, rfl⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]

/-! ## §4 ★★★★★★★★ THE ROW -/

set_option maxHeartbeats 8000000 in
/-- ★★★★★★★★ **`70_Gidney2025`'s `gLoop2` MEETS ITS SPEC.**

After the loop the register holds `pyLoop2(D, cl, modulus, x0)` on its data band, at every `x0` the
block admits, AND the carry and helper bands are back to `|0⟩`.

⚠ THE HYPOTHESES ARE THE BLOCK'S OWN `requires`, and the separation conjunct
`dlogBase + 3*(D+2) ≤ cb` is the one REPAIRED on 2026-08-29 — without it `cb` may sit inside the
very register the `ensures` describes, and `ConstAdderMaps.overlap_refutes_the_ensures` shows the
clause is then not merely unprovable but FALSE.

⚠ THE FUEL IS THE `ensures` TEXT, NOT THE CIRCUIT: `pyLoop2` is a recursive define costing two per
trip, so the row is stated at `2*(D-cl) + F + 6`.  At less the clause reads `= 0`.

★ NOTHING IS UNROLLED.  The circuit is `comAsc (l2Cell …) (D-cl)` — the chain of the loop's own
trips, each CITED through `MxLC_gLoop2Step`. -/
theorem gLoop2_correct (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hDC : c.lookupVar "D" = ((D : Nat) : ℂ))
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hmd : modulus < 2 ^ cl)
    (hdimreq : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    specTriple gL2Row gDefs (2 * (D - cl) + F + 6) c dim
      (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl)) := by
  refine FormalRV.Examples.MeasAdder.specTriple_of_basis_mixture
    gL2Row gDefs (2 * (D - cl) + F + 6) c dim _ l2Pre l2Post l2_assumes l2_ensures rfl ?_
  rw [l2_binders]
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
  have hTop : ∀ f, SExpr.evalF gDefs f cc l2Top = ((dlogBase + 3 * D : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase (3 * D) (vdb _)
      (valN_mul _ _ _ _ _ 3 D (valN_lit _ _ _ _) (vD _))
  have hLo0 : ∀ f, SExpr.evalF gDefs f cc l2Lo0 = ((dlogBase : Nat) : ℂ) := fun f => vdb f
  have hLo1 : ∀ f, SExpr.evalF gDefs f cc l2Lo1 = ((dlogBase + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 1 (vdb _) (valN_lit _ _ _ _)
  have hLo2 : ∀ f, SExpr.evalF gDefs f cc l2Lo2 = ((dlogBase + 2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 2 (vdb _) (valN_lit _ _ _ _)
  have hHi1 : ∀ f, SExpr.evalF gDefs f cc (l2Top.add (.lit 1))
      = ((dlogBase + 3 * D + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * D) 1 (hTop _) (valN_lit _ _ _ _)
  have hHi2 : ∀ f, SExpr.evalF gDefs f cc (l2Top.add (.lit 2))
      = ((dlogBase + 3 * D + 2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * D) 2 (hTop _) (valN_lit _ _ _ _)
  have hb0 : Band.wires gDefs (2 * (D - cl) + F + 6) cc l2Band0 = strideWires dlogBase 3 D := by
    rw [l2Band0, wires_strided_q gDefs _ cc _ _ _ dlogBase (dlogBase + 3 * D) 3
      (hLo0 _) (hTop _) (hSt _) (by omega),
      show (dlogBase + 3 * D - dlogBase + 3 - 1) / 3 = D from by omega]
  have hb1 : Band.wires gDefs (2 * (D - cl) + F + 6) cc l2Band1
      = strideWires (dlogBase + 1) 3 D := by
    rw [l2Band1, wires_strided_q gDefs _ cc _ _ _ (dlogBase + 1) (dlogBase + 3 * D + 1) 3
      (hLo1 _) (hHi1 _) (hSt _) (by omega),
      show (dlogBase + 3 * D + 1 - (dlogBase + 1) + 3 - 1) / 3 = D from by omega]
  have hb2 : Band.wires gDefs (2 * (D - cl) + F + 6) cc l2Band2
      = strideWires (dlogBase + 2) 3 D := by
    rw [l2Band2, wires_strided_q gDefs _ cc _ _ _ (dlogBase + 2) (dlogBase + 3 * D + 2) 3
      (hLo2 _) (hHi2 _) (hSt _) (by omega),
      show (dlogBase + 3 * D + 2 - (dlogBase + 2) + 3 - 1) / 3 = D from by omega]
  have hbasis : basisOf gDefs (2 * (D - cl) + F + 6) cc l2Pre (fun _ => false)
      = writeBits (strideWires (dlogBase + 1) 3 D) x0v (fun _ => false) := by
    show basisOf gDefs _ cc (.ketConst false l2Band2)
        (basisOf gDefs _ cc (.ketE (SExpr.var "x0") l2Band1)
          (basisOf gDefs _ cc (.ketConst false l2Band0) (fun _ => false))) = _
    rw [basisOf_ketConst_of_agrees gDefs _ cc false l2Band0 _ (fun _ _ => rfl)]
    have h1 : basisOf gDefs (2 * (D - cl) + F + 6) cc (.ketE (SExpr.var "x0") l2Band1)
        (fun _ => false) = writeBits (strideWires (dlogBase + 1) 3 D) x0v (fun _ => false) := by
      show writeBits (Band.wires gDefs _ cc l2Band1)
          (FormalRV.QParamSpec.QParamSpec.toN (SExpr.evalF gDefs _ cc (SExpr.var "x0"))) _ = _
      rw [hb1, valN_toN (vx0 _)]
    rw [h1]
    refine basisOf_ketConst_of_agrees gDefs _ cc false l2Band2 _ ?_
    rw [hb2]
    intro w hw
    simp only [strideWires, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    exact writeBits_stride_off (dlogBase + 1) 3 x0v D _ _ (fun k _ he => by omega)
  have hrec : ∀ i, i < (D - cl) * (D + cl - 2) →
      writeBits (strideWires (dlogBase + 1) 3 D) x0v (fun _ => false) (cb + i) = false := by
    intro i _
    exact writeBits_stride_off (dlogBase + 1) 3 x0v D _ _ (fun k hk he => by omega)
  have hval : SExpr.evalF gDefs (2 * (D - cl) + F + 6) cc l2Val
      = (((List.range (D - cl)).foldl
            (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v : Nat) : ℂ) :=
    gPyLoop2_value F cc _ _ _ _ D cl modulus x0v (vD _) (vcl _) (vmd _) (vx0 _) hclD
  refine Exists.intro (bandMix dim cb ((D - cl) * (D + cl - 2))
      (foldMap (l2F dlogBase D cl modulus) (D - cl)
        (writeBits (strideWires (dlogBase + 1) 3 D) x0v (fun _ => false))))
    (And.intro (FormalRV.Examples.MeasAdder.bandMix_conjT dim cb _ _)
      (And.intro ?_ ?_))
  · refine FormalRV.Examples.MeasAdder.bandMix_support dim cb _
      ((D - cl) * (D + cl - 2)) _ ?_
    intro h hh
    refine writer_proj_support gDefs (2 * (D - cl) + F + 6) cc dim _ rfl h ?_
    intro q hq
    rcases List.mem_append.mp hq with hq' | hq2
    · rcases List.mem_append.mp hq' with hq0 | hq1
      · obtain ⟨j, hj, e1, e2⟩ := writerCells_strided_const_mem gDefs _ cc _ _ _
          dlogBase (dlogBase + 3 * D) 3 D false (hLo0 _) (hTop _) (hSt _) (by omega)
          (by omega) q hq0
        refine ⟨by omega, ?_⟩
        rw [e1, e2, hh (dlogBase + 3 * j) (by omega)]
        exact l2Fold_target_carry dlogBase D cl modulus D x0v j hcl hclD (le_refl D) hmd
      · obtain ⟨j, hj, e1, e2⟩ := FormalRV.QParamSpec.BasisStridedBand.writerCells_strided_mem
          gDefs _ cc _ _ _ _ (dlogBase + 1) (dlogBase + 3 * D + 1) 3 D
          ((List.range (D - cl)).foldl (fun x t => loop2StepNat cl modulus x (D - 1 - t)) x0v)
          (hLo1 _) (hHi1 _) (hSt _) (by omega) (by omega) hval q hq1
        refine ⟨by omega, ?_⟩
        rw [e1, e2, hh (dlogBase + 1 + 3 * j) (by omega)]
        exact l2Fold_target dlogBase D cl modulus D x0v j hcl hclD (le_refl D) hmd hj
    · obtain ⟨j, hj, e1, e2⟩ := writerCells_strided_const_mem gDefs _ cc _ _ _
        (dlogBase + 2) (dlogBase + 3 * D + 2) 3 D false (hLo2 _) (hHi2 _) (hSt _) (by omega)
        (by omega) q hq2
      refine ⟨by omega, ?_⟩
      rw [e1, e2, hh (dlogBase + 2 + 3 * j) (by omega)]
      exact l2Fold_target_helper dlogBase D cl modulus D x0v j hcl hclD (le_refl D) hmd
  · show c_eval (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl))
        (pureOf dim (basisOf gDefs (2 * (D - cl) + F + 6) cc l2Pre (fun _ => false))) = _
    rw [hbasis]
    exact FormalRV.Audit.Gidney2025.HoareLoop2.loop dim D cl modulus dlogBase cb _
      hcl hclD hsep hdimreq hrec _ rfl


/-! ## §5 ★★★★★★★★ THE ROW AT THE ARTIFACT'S OWN CALL -/

/-- ★★★★★★★★ **`gLoop2` AS THE `.prog` WRITES IT SATISFIES `gLoop2` AS THE `.prog` SPECIFIES IT.**

`C` is pinned to be whatever `elabAt` produces from `Circ.call "gLoop2" …` against `gGadgets`, the
gadget environment PARSED from `70_Gidney2025.prog`; the spec is `gL2Row`, PARSED from the same
file.  Neither side is hand-written. -/
theorem gLoop2_row_at_the_lowered_call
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
        (Circ.call "gLoop2"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some C) :
    specTriple gL2Row gDefs (2 * (D - cl) + F + 6) c dim C := by
  rw [gLoop2_lower dim D cl modulus dlogBase cb FE hcl hclD env venv] at hC
  rw [(Option.some.inj hC).symm]
  exact gLoop2_correct F c dim D cl modulus dlogBase cb hclC hmdC hdbC hDC hcl hclD hmd
    hdimreq hsep

/-- ★ …and the lowering hypothesis is discharged by the artifact itself, so the row holds outright
under the block's own `requires`. -/
theorem gLoop2_row_holds_unconditionally
    (F FE : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (env venv : List (String × Nat))
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hDC : c.lookupVar "D" = ((D : Nat) : ℂ))
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hmd : modulus < 2 ^ cl)
    (hdimreq : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    specTriple gL2Row gDefs (2 * (D - cl) + F + 6) c dim
      (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl)) :=
  gLoop2_row_at_the_lowered_call F FE c dim D cl modulus dlogBase cb env venv _
    hclC hmdC hdbC hDC hcl hclD hmd hdimreq hsep
    (gLoop2_lower dim D cl modulus dlogBase cb FE hcl hclD env venv)

/-! ## §6 CONTROLS -/

/-- ⚠ ANTI-VACUITY — **THE `ensures` IS NOT THE `assumes` RESTATED.**

At `D=4, cl=2, modulus=3` — a point the block's `requires` admits — `pyLoop2` moves EVERY one of the
twelve admissible inputs, e.g. `0 ↦ 12`.  So the row's postcondition is a claim about a computation,
not a rephrasing of its precondition.

★ This is the check that six headline blocks in this tree failed: a `specTriple` whose `ensures`
merely repeats what the `assumes` already fixes is provable by `Com.cskip`. -/
theorem ensures_moves_the_register :
    (List.range (4 - 2)).foldl (fun x t => loop2StepNat 2 3 x (4 - 1 - t)) 0 = 12 := by
  decide

/-- ⚠ …and it moves every point of the block's own domain `modulus * 2^(D-cl) = 12`, not just one. -/
theorem ensures_moves_every_admissible_point :
    ((List.range 12).filter
      (fun x0 => decide
        ((List.range (4 - 2)).foldl (fun x t => loop2StepNat 2 3 x (4 - 1 - t)) x0 = x0))).length
      = 0 := by
  decide

/-- ⚠ ANTI-VACUITY — **THE ROW'S HYPOTHESIS BUNDLE IS SATISFIABLE.**  `D=4, cl=2, modulus=3,
dlogBase=0, cb=18, dim=30` meets every conjunct of the block's `requires` at once, so
`gLoop2_correct` is not a theorem about an empty parameter set. -/
theorem row_hypotheses_are_satisfiable :
    (2:Nat) ≤ 2 ∧ (2:Nat) ≤ 4 ∧ (3:Nat) < 2 ^ 2
      ∧ 18 + (4 - 2) * (4 + 2 - 2) ≤ 30 ∧ 0 + 3 * (4 + 2) ≤ 18 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- ⚠ CONTROL — **THE SEPARATION CONJUNCT IS NOT IMPLIED BY THE DIMENSION ONE.**  `cb = dlogBase+1`
satisfies `cb + (D-cl)*(D+cl-2) ≤ dim` at `D=4, cl=2, dlogBase=0, dim=30` and VIOLATES
`dlogBase + 3*(D+2) ≤ cb`.  That is the point the 2026-08-29 `.prog` repair excluded, and
`ConstAdderMaps.overlap_refutes_the_ensures` shows the `ensures` is FALSE there. -/
theorem separation_is_independent_of_the_dimension_bound :
    1 + (4 - 2) * (4 + 2 - 2) ≤ 30 ∧ ¬ (0 + 3 * (4 + 2) ≤ 1) := by
  refine ⟨by omega, by omega⟩


/-- ⚠ **THE BLOCK'S `0 < modulus` CONJUNCT IS NOT NEEDED, AND `gLoop2_correct` DOES NOT TAKE IT.**

`gLoop2`'s `requires` reads `2 ≤ cl ∧ cl ≤ D ∧ 0 < modulus ∧ modulus < 2^cl ∧ …`, but the row above
is proved from four of those five.  That is a STRONGER theorem, not a gap: it holds at the
degenerate `modulus = 0` the block also admits.

★ The non-degeneracy was removed one level down, by `prepareConstRead_mod` — the naive route
through `c < 2^bits` would have silently required it.  This records that the conjunct is spare at
the loop level too, so a later reader does not go looking for where it is spent. -/
theorem row_does_not_need_positive_modulus (F : Nat) (c : Ctx)
    (dim D cl dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((0 : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hDC : c.lookupVar "D" = ((D : Nat) : ℂ))
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hdimreq : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    specTriple gL2Row gDefs (2 * (D - cl) + F + 6) c dim
      (comAsc (l2Cell dim D cl 0 dlogBase cb) (D - cl)) :=
  gLoop2_correct F c dim D cl 0 dlogBase cb hclC hmdC hdbC hDC hcl hclD
    (Nat.two_pow_pos cl) hdimreq hsep

end FormalRV.Audit.Gidney2025.Loop2RowCorrect
