/-
  FormalRV.Audit.CainXu2026.Semantic.MulConst — `mulInPlaceConst` and `mulFromLowConst`.

  ⚠⚠ **THE MATHEMATICS IS NOT HERE — IT IS SHARED, AND DELIBERATELY.**  Both blocks are declared by
  `60_GE2021.prog` too, with the SAME `assumes`/`ensures`, and their entire 13-gadget dependency
  closure is identical in the two files (measured; the one textual difference is a line break in
  `accYSwapG`'s header).  `FormalRV.QParamSpec.Corpus.MulConstBasis` carries the algorithm — the
  masked flip, the controlled constant add, the multiply-accumulate fold, the XOR swap, and the
  modular-inverse cancellation — so this file is ONE of the two instantiations rather than one of
  two copies.

  ★ WHAT IS CAIN–XU's: the six lowerings AT `cxGadgets` (each is the shared assembly lemma plus one
  `rfl` that checks `80_CainXu2026.prog` really defines that gadget with that body), and the two
  rows.

  ⚠ THE FUEL LADDER IS NOT DECORATIVE.  `Circ.seq` consumes ONE fuel PER LEVEL (`elab_seq`), so a
  three-statement body puts its first statement one fuel above the other two.  Getting that wrong
  does not give a wrong answer — it gives a `rfl` that spins to a `whnf` timeout, which reads like
  a performance problem rather than an arithmetic one.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.SmallRows
import FormalRV.QParamSpec.Corpus.MulConstBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParamSpec.CorpusMulConst
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxMulInPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "mulInPlaceConst"
qparmspec_def cxMulFromLowReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "mulFromLowConst"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxMulReqs_are_full_triples :
    (cxMulInPlaceReq.assumes.isSome && cxMulInPlaceReq.ensures.isSome
      && cxMulFromLowReq.assumes.isSome && cxMulFromLowReq.ensures.isSome) = true := rfl

/-! ## §1 THE SIX LOWERINGS, AT `cxGadgets`

★ Read bottom-up, each `rfl` checks one gadget's body against the artifact:
`cxCascade` → `accYSwapG`; `cPrepMasked` + `relocAdder` → `ctrlAddConst` → `mulAccConst` /
`mulAccConstLow`; and those three → `mulInPlaceConst` / `mulFromLowConst`. -/

set_option maxHeartbeats 1000000 in
/-- ★ one `CX` cascade at stride one. -/
theorem cxCascade_lower (dim m cB tB F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "cxCascade" [GExpr.lit m, GExpr.lit 1, GExpr.lit cB, GExpr.lit 1,
          GExpr.lit tB] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (cascCom dim cB tB m) := by
  have h : elabAt cxGadgets [] (F + 3) env
      (Circ.call "cxCascade" [GExpr.lit m, GExpr.lit 1, GExpr.lit cB, GExpr.lit 1,
        GExpr.lit tB] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun i => elabAt cxGadgets [] (F + 1) (("i", 0 + i) :: env)
          (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i")))
            (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i")))))
        (m - 0) := rfl
  rw [h, Nat.sub_zero]
  exact toBaseCom_cascCom cxGadgets dim cB tB m F env venv

set_option maxHeartbeats 1000000 in
/-- ★ three cascades — the XOR swap.  ⚠ `F+4` for the first, `F+3` for the other two: that is
`elab_seq`'s one-fuel-per-level, visible. -/
theorem accYSwapG_lower (dim bits aB yB F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit aB, GExpr.lit 1, GExpr.lit yB,
          GExpr.lit 1] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (swapCom dim aB yB bits) := by
  have h : elabAt cxGadgets [] (F + 6) env
      (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit aB, GExpr.lit 1, GExpr.lit yB,
        GExpr.lit 1] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 4) env
          (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit 1, GExpr.lit aB, GExpr.lit 1,
            GExpr.lit yB] MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 3) env
            (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit 1, GExpr.lit yB, GExpr.lit 1,
              GExpr.lit aB] MapExpr.idM))
          (elabAt cxGadgets [] (F + 3) env
            (Circ.call "cxCascade" [GExpr.lit bits, GExpr.lit 1, GExpr.lit aB, GExpr.lit 1,
              GExpr.lit yB] MapExpr.idM))) := rfl
  rw [h]
  exact toBaseCom_swapCom dim aB yB bits venv _ _ _
    (cxCascade_lower dim bits aB yB (F + 1) env venv)
    (cxCascade_lower dim bits yB aB F env venv)
    (cxCascade_lower dim bits aB yB F env venv)

set_option maxHeartbeats 1000000 in
/-- ★ prep, add, unprep. -/
theorem ctrlAddConst_lower (dim bits cst ctl accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 12) env
        (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit ctl,
          GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (cacCom dim bits cst ctl accBase addBase) := by
  have h : elabAt cxGadgets [] (F + 12) env
      (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit ctl,
        GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 10) env
          (Circ.call "cPrepMasked" [GExpr.lit ctl, GExpr.lit addBase, GExpr.lit cst,
            GExpr.lit bits] MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "cPrepMasked" [GExpr.lit ctl, GExpr.lit addBase, GExpr.lit cst,
              GExpr.lit bits] MapExpr.idM))) := rfl
  rw [h]
  exact toBaseCom_cacCom dim bits cst ctl accBase addBase venv _ _ _
    (cPrepMasked_lower dim ctl addBase cst bits (F + 6) env venv)
    (relocAdder_lower dim bits accBase addBase F env venv)
    (cPrepMasked_lower dim ctl addBase cst bits (F + 5) env venv)

set_option maxHeartbeats 2000000 in
/-- ★ the multiply-accumulate loop.  ⚠ The cell's SECOND and THIRD arguments are expressions in the
trip variable; `elabAt` literalises arguments before substituting, so the expression form and the
literal form are the SAME elaboration and the bridge is `rfl`. -/
theorem mulAccConst_lower (dim bits cst srcBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 14) env
        (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit srcBase,
          GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (macCom dim bits cst srcBase accBase addBase bits) := by
  have h : elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit srcBase,
        GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun i => elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
          (Circ.call "ctrlAddConst"
            [GExpr.lit bits,
             GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
               (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
             GExpr.add (GExpr.lit srcBase) (GExpr.var "i"),
             GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))
        (bits - 0) := rfl
  rw [h, Nat.sub_zero]
  refine toBaseCom_macCom dim bits cst srcBase accBase addBase bits venv _ (fun i => ?_)
  have hb : elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.add (GExpr.lit srcBase) (GExpr.var "i"),
         GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits, GExpr.lit ((cst * 2 ^ (0 + i)) % 2 ^ bits),
         GExpr.lit (srcBase + (0 + i)), GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM) := rfl
  rw [hb, ctrlAddConst_lower dim bits ((cst * 2 ^ (0 + i)) % 2 ^ bits) (srcBase + (0 + i))
    accBase addBase F _ venv]
  simp only [Nat.zero_add]

set_option maxHeartbeats 2000000 in
/-- ★ the same loop, `low` trips.  ⚠ `80_CainXu2026.prog` keeps `mulAccConstLow` a SEPARATE gadget
from `mulAccConst` (its own comment says so), and at the circuit level they are — but the invariant
is `macCom` at a different trip count, so nothing is proved twice. -/
theorem mulAccConstLow_lower (dim bits low cst srcBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 14) env
        (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
          GExpr.lit srcBase, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (macCom dim bits cst srcBase accBase addBase low) := by
  have h : elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
        GExpr.lit srcBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun i => elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
          (Circ.call "ctrlAddConst"
            [GExpr.lit bits,
             GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
               (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
             GExpr.add (GExpr.lit srcBase) (GExpr.var "i"),
             GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))
        (low - 0) := rfl
  rw [h, Nat.sub_zero]
  refine toBaseCom_macCom dim bits cst srcBase accBase addBase low venv _ (fun i => ?_)
  have hb : elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.add (GExpr.lit srcBase) (GExpr.var "i"),
         GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = elabAt cxGadgets [] (F + 12) (("i", 0 + i) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits, GExpr.lit ((cst * 2 ^ (0 + i)) % 2 ^ bits),
         GExpr.lit (srcBase + (0 + i)), GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM) := rfl
  rw [hb, ctrlAddConst_lower dim bits ((cst * 2 ^ (0 + i)) % 2 ^ bits) (srcBase + (0 + i))
    accBase addBase F _ venv]
  simp only [Nat.zero_add]

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`mulInPlaceConst`'s PARSE IS `mipCom` AT `T = bits`.** -/
theorem mulInPlaceConst_lower (dim bits cst cstInv regBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 17) env
        (Circ.call "mulInPlaceConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit cstInv,
          GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (mipCom dim bits cst cstInv regBase accBase addBase bits) := by
  have h : elabAt cxGadgets [] (F + 17) env
      (Circ.call "mulInPlaceConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit cstInv,
        GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 15) env
          (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit regBase,
            GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 14) env
            (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit regBase, GExpr.lit 1,
              GExpr.lit accBase, GExpr.lit 1] MapExpr.idM))
          (elabAt cxGadgets [] (F + 14) env
            (Circ.call "mulAccConst"
              [GExpr.lit bits,
               GExpr.mod (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit bits))
                   (GExpr.lit cstInv))
                 (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
               GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))) := rfl
  have h3 : elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit cstInv))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConst"
        [GExpr.lit bits, GExpr.lit ((2 ^ bits - cstInv) % 2 ^ bits),
         GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM) := rfl
  rw [h, h3]
  exact toBaseCom_mipCom dim bits cst cstInv regBase accBase addBase bits venv _ _ _
    (mulAccConst_lower dim bits cst regBase accBase addBase (F + 1) env venv)
    (accYSwapG_lower dim bits regBase accBase (F + 8) env venv)
    (mulAccConst_lower dim bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase F env venv)

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`mulFromLowConst`'s PARSE IS `mipCom` AT `T = low`.**  The ONLY difference from the
theorem above is the first stage's trip count — which is exactly what the two blocks differ by. -/
theorem mulFromLowConst_lower (dim bits low cst cstInv regBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 17) env
        (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
          GExpr.lit cstInv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (mipCom dim bits cst cstInv regBase accBase addBase low) := by
  have h : elabAt cxGadgets [] (F + 17) env
      (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
        GExpr.lit cstInv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 15) env
          (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
            GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 14) env
            (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit regBase, GExpr.lit 1,
              GExpr.lit accBase, GExpr.lit 1] MapExpr.idM))
          (elabAt cxGadgets [] (F + 14) env
            (Circ.call "mulAccConst"
              [GExpr.lit bits,
               GExpr.mod (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit bits))
                   (GExpr.lit cstInv))
                 (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
               GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM))) := rfl
  have h3 : elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)) (GExpr.lit cstInv))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)
    = elabAt cxGadgets [] (F + 14) env
      (Circ.call "mulAccConst"
        [GExpr.lit bits, GExpr.lit ((2 ^ bits - cstInv) % 2 ^ bits),
         GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM) := rfl
  rw [h, h3]
  exact toBaseCom_mipCom dim bits cst cstInv regBase accBase addBase low venv _ _ _
    (mulAccConstLow_lower dim bits low cst regBase accBase addBase (F + 1) env venv)
    (accYSwapG_lower dim bits regBase accBase (F + 8) env venv)
    (mulAccConst_lower dim bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase F env venv)

/-! ## §2 THE TWO ROWS

★ Both are the shared driver at `cxDefs`.  The `rfl`s check that `80_CainXu2026.prog`'s writers
really are the shape the driver expects; the pins are the ordinary band-endpoint evaluations. -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `mulInPlaceConst` MEETS ITS SPEC.** -/
theorem mulInPlaceConst_correct (F : Nat) (c : Ctx)
    (dim bits cst cstInv regBase accBase addBase : Nat)
    (hRLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hbndv : toN (SExpr.evalF cxDefs F c ((SExpr.lit 2).pow (.var "bits"))) = 2 ^ bits)
    (hxv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ))
        (SExpr.var "x")) = j)
    (hSumv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ)) mcSumE)
        = (cst * j) % 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hdim : addBase + bits + 1 ≤ dim) :
    specTriple cxMulInPlaceReq cxDefs F c dim
      (mipCom dim bits cst cstInv regBase accBase addBase bits) :=
  specTriple_of_mulConst cxMulInPlaceReq cxDefs F c dim bits cst cstInv regBase accBase addBase
    bits ((SExpr.lit 2).pow (.var "bits")) rfl rfl rfl
    hRLo hRHi hALo hAHi hDLo hDHi hbndv hxv hSumv hsrc hv hinv hci (le_refl bits) hdim

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `mulFromLowConst` MEETS ITS SPEC.**  ⚠ Same driver, `T = low` and
`bnd = 2^low` — the block's binder is `∀ x < 2^low` and its first stage runs `low` trips.  The
`low ≤ bits` conjunct of its own `requires` is what ties them. -/
theorem mulFromLowConst_correct (F : Nat) (c : Ctx)
    (dim bits low cst cstInv regBase accBase addBase : Nat)
    (hRLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hbndv : toN (SExpr.evalF cxDefs F c ((SExpr.lit 2).pow (.var "low"))) = 2 ^ low)
    (hxv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ))
        (SExpr.var "x")) = j)
    (hSumv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ)) mcSumE)
        = (cst * j) % 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hlow : low ≤ bits) (hdim : addBase + bits + 1 ≤ dim) :
    specTriple cxMulFromLowReq cxDefs F c dim
      (mipCom dim bits cst cstInv regBase accBase addBase low) :=
  specTriple_of_mulConst cxMulFromLowReq cxDefs F c dim bits cst cstInv regBase accBase addBase
    low ((SExpr.lit 2).pow (.var "low")) rfl rfl rfl
    hRLo hRHi hALo hAHi hDLo hDHi hbndv hxv hSumv hsrc hv hinv hci hlow hdim

/-! ## §3 THE TWO HALVES MEET -/

/-- ★★★★★★ **THE `Com` IS THE PARSE** — §1 lowers the call, §2 is about that same `Com`. -/
theorem mulInPlaceConst_spec_is_about_the_parsed_call (F : Nat) (c : Ctx)
    (dim bits cst cstInv regBase accBase addBase : Nat)
    (hRLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hbndv : toN (SExpr.evalF cxDefs F c ((SExpr.lit 2).pow (.var "bits"))) = 2 ^ bits)
    (hxv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ))
        (SExpr.var "x")) = j)
    (hSumv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ)) mcSumE)
        = (cst * j) % 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hdim : addBase + bits + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 17) env
          (Circ.call "mulInPlaceConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit cstInv,
            GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxMulInPlaceReq cxDefs F c dim C :=
  ⟨_, mulInPlaceConst_lower dim bits cst cstInv regBase accBase addBase G env venv,
    mulInPlaceConst_correct F c dim bits cst cstInv regBase accBase addBase
      hRLo hRHi hALo hAHi hDLo hDHi hbndv hxv hSumv hsrc hv hinv hci hdim⟩

/-- ★★★★★★ …and the same for `mulFromLowConst`. -/
theorem mulFromLowConst_spec_is_about_the_parsed_call (F : Nat) (c : Ctx)
    (dim bits low cst cstInv regBase accBase addBase : Nat)
    (hRLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF cxDefs F (c.withVar "x" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hbndv : toN (SExpr.evalF cxDefs F c ((SExpr.lit 2).pow (.var "low"))) = 2 ^ low)
    (hxv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ))
        (SExpr.var "x")) = j)
    (hSumv : ∀ j : Nat, toN (SExpr.evalF cxDefs F (c.withVar "x" ((j : Nat) : ℂ)) mcSumE)
        = (cst * j) % 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hlow : low ≤ bits) (hdim : addBase + bits + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 17) env
          (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
            GExpr.lit cstInv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxMulFromLowReq cxDefs F c dim C :=
  ⟨_, mulFromLowConst_lower dim bits low cst cstInv regBase accBase addBase G env venv,
    mulFromLowConst_correct F c dim bits low cst cstInv regBase accBase addBase
      hRLo hRHi hALo hAHi hDLo hDHi hbndv hxv hSumv hsrc hv hinv hci hlow hdim⟩


end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
