/-
  FormalRV.Audit.GidneyEkera2021.Semantic.CosetPrep — `cosetPrepFromZero`.

  ⚠⚠ **THE MATHEMATICS IS SHARED.**  `80_CainXu2026.prog` declares the SAME block over an
  IDENTICAL body — its only textual difference is that it names the offset `kOff` where this file
  names it `k` — so `FormalRV.QParamSpec.Corpus.CosetPrepBasis` carries the algorithm AND the row
  driver, and the offset's EXPRESSION is a parameter each lane pins.

  ★ WHAT IS GE2021's: three lowerings at `geGadgets` and one row.

  ⚠ THIS IS THE FIRST ROW IN THIS LANE WHOSE `assumes` IS A SUPERPOSITION.  The density bridge
  (`c_eval C (pureOf f) = pureOf (act f)`) is PHASE-BLIND, which one basis state in and one out
  never notices and a Σ notices immediately — which is why the shared module gives the multiplier
  a `Gate` form and takes it through `uc_eval_toUCom_acts_on_basis`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.MulConst
import FormalRV.QParamSpec.Corpus.CosetPrepBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParamSpec.CorpusMulConst
open FormalRV.QParamSpec.CorpusCosetPrep
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def geCosetReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "cosetPrepFromZero"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem geCosetReq_is_a_full_triple :
    (geCosetReq.assumes.isSome && geCosetReq.ensures.isSome) = true := rfl

/-! ## §1 THE THREE LOWERINGS, AT `geGadgets` -/

set_option maxHeartbeats 1000000 in
/-- ★ the Hadamard layer, reached through a CALL.  ⚠ `Ex1.hBandCom` is the CONTIGUOUS band, and
`hBandCom_eq_hBandComW` is what lets §14d′'s family-indexed bridge lower it. -/
theorem hadamards_lower (dim regBase cm F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F + 3) env
        (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)).toBaseCom
        [] dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim regBase cm) := by
  have h : elabAt geGadgets [] (F + 3) env
      (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt geGadgets [] (F + 1) (("i", 0 + k) :: env)
          (Circ.H (GExpr.add (GExpr.lit regBase) (GExpr.var "i"))))
        (cm - 0) := rfl
  rw [h, Nat.sub_zero, FormalRV.QParam.Ex1.hBandCom_eq_hBandComW]
  refine toBaseCom_unrollAsc_HW venv (fun i => regBase + i) _ (fun k => ?_) cm
  show some (Com.embedU (BaseUCom.H (0 + (regBase + (0 + k)))))
     = some (Com.embedU (BaseUCom.H (regBase + k)))
  rw [show 0 + (regBase + (0 + k)) = regBase + k from by omega]

set_option maxHeartbeats 1000000 in
/-- ★ `addConstInto` — prep, add, unprep, unconditional. -/
theorem addConstInto_lower (dim bits cst accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (acGateAll bits cst accBase addBase)) := by
  have h : elabAt geGadgets [] (F + 12) env
      (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt geGadgets [] (F + 10) env
          (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
            MapExpr.idM))
        (Circ.seq
          (elabAt geGadgets [] (F + 9) env
            (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt geGadgets [] (F + 9) env
            (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
              MapExpr.idM))) := rfl
  rw [h, ← acCom_eq_gateCom, acCom]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (cPrepConst_lower dim addBase cst bits (F + 6) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ (relocAdder_lower dim bits accBase addBase F env venv)
      (cPrepConst_lower dim addBase cst bits (F + 5) env venv))

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`cosetPrepFromZero`'s PARSE IS `cosetCom`.** -/
theorem cosetPrepFromZero_lower (dim bits cm N Ninv kOff regBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (cosetCom dim bits cm N Ninv kOff regBase accBase addBase) := by
  have h : elabAt geGadgets [] (F + 20) env
      (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
        GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt geGadgets [] (F + 18) env
          (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM))
        (Circ.seq
          (elabAt geGadgets [] (F + 17) env
            (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
              GExpr.lit Ninv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt geGadgets [] (F + 17) env
            (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit kOff, GExpr.lit regBase,
              GExpr.lit addBase] MapExpr.idM))) := rfl
  rw [h, cosetCom, cosetGate, gateCom, ← mipCom_eq_gateCom]
  exact toBaseCom_seq [] venv 0 _ _ _ _ (hadamards_lower dim regBase cm (F + 15) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (mulFromLowConst_lower dim bits cm N Ninv regBase accBase addBase F env venv)
      (addConstInto_lower dim bits kOff regBase addBase (F + 5) env venv))

/-! ## §2 THE ROW -/

def geCosetVal : SExpr :=
  ((SExpr.var "k").add ((SExpr.var "j").mul (.var "N"))).mod ((SExpr.lit 2).pow (.var "bits"))

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`60_GE2021`'s `cosetPrepFromZero` MEETS ITS SPEC.** -/
theorem cosetPrepFromZero_correct (F : Nat) (c : Ctx)
    (dim bits cm N Ninv kOff regBase accBase addBase : Nat)
    (hNv : toN (SExpr.evalF geDefs F c ((SExpr.lit 2).pow (.var "cm"))) = 2 ^ cm)
    (hRLo : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hS : ∀ z : ℂ, SExpr.evalF geDefs F (c.withVar "j" z)
        ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
          = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)))
    (hVal : ∀ j : Nat, toN (SExpr.evalF geDefs F (c.withVar "j" ((j : Nat) : ℂ)) geCosetVal)
        = (kOff + j * N) % 2 ^ bits)
    (hcmb : cm ≤ bits) (hkN : kOff < N) (hNb : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) (h0 : 0 < dim) :
    specTriple geCosetReq geDefs F c dim
      (cosetCom dim bits cm N Ninv kOff regBase accBase addBase) :=
  specTriple_of_cosetPrep geCosetReq geDefs F c dim "j" geCosetVal
    bits cm N Ninv kOff regBase accBase addBase rfl rfl rfl hNv hRLo hRHi hALo hAHi hDLo hDHi
    hS hVal hcmb hkN hNb hinv hNi hsrc hv hdim h0

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
