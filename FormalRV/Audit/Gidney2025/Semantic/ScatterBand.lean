/-
  FormalRV.Audit.Gidney2025.Semantic.ScatterBand — `scatterBand`, and the FIRST Σ row in this lane.

  The whole block, as parsed:

      gadget scatterBand[q: accBase + 3*maskBits + 2]():
        for 0 ≤ b < maskBits:
          H(accBase + 3*b + 1)

      spec scatterBand:
        requires   0 < maskBits ∧ (∀ k < maskBits . accBase + 3*k + 1 < dim)
        assumes    {{ |0⟩_q[accBase+1, accBase + 3*maskBits + 1 : 3) }}
        ensures    {{ Σ s < 2^maskBits . (1/sqrt(2^maskBits)) * |s⟩_q[…same band…] }}

  ⚠⚠ **WHY THIS ROW NEEDED A RAIL CHANGE AND NOT A PROOF.**  `BasisRail` §14d's
  `specTriple_of_hband` closes exactly this shape — but only for a CONTIGUOUS band, because
  `Ex1_ParallelH`'s `bandAssign` reads membership as `base ≤ j ∧ j < base + n` and recovers the bit
  index as `j - base`.  `70_Gidney2025.prog` lays every register out at STRIDE THREE, so no block
  in this lane is contiguous and the whole file was unreachable from that rail.

  ★ `QParam.Ex1_HBandWires` now proves the band's linear algebra over an ARBITRARY distinct-wire
  family and `Ex1_ParallelH` §4a DERIVES the contiguous case from it — one rail, not two — and
  `BasisRail` §14d′ is the strided driver.  This file is the instantiation: a lowering and a row.

  ⚠ THE GADGET TAKES NO PARAMETERS.  `accBase` and `maskBits` are free in its body and come from
  the CALLER's environment, so the lowering below is stated at an explicit `env`
  (`gadget-body-free-names-are-silently-wrong-circuits` is about a free name with NO binding
  anywhere; here the binding is the caller's, which is what `hA`/`hM` pin).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.SemanticProof
import FormalRV.Audit.Gidney2025.HoarePrepLoops
import FormalRV.QParamSpec.Hoare.Parsed

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gScatterReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "scatterBand"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gScatterReq_is_a_full_triple :
    (gScatterReq.assumes.isSome && gScatterReq.ensures.isSome) = true := rfl

/-! ## §1 THE BAND, AS PARSED -/

def sbLo : SExpr := (SExpr.var "accBase").add (.lit 1)
def sbHi : SExpr :=
  ((SExpr.var "accBase").add ((SExpr.lit 3).mul (.var "maskBits"))).add (.lit 1)
def sbBand : Band := .strided .q sbLo sbHi (.lit 3)

theorem sb_binders : gScatterReq.binders = [] := rfl

theorem sb_assumes : gScatterReq.assumes
    = some { ket := .w (.ketConst false sbBand) } := rfl

theorem sb_ensures : gScatterReq.ensures
    = some { ket := (Ket.sum "s" ((SExpr.lit 2).pow (.var "maskBits"))
        (.smul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "maskBits")).sqrt))
          (.w (.ketE (.var "s") sbBand)))) } := rfl

/-! ## §2 THE LOWERING

★ The cell is a bare `H` at a computed wire, so its lowering names the family and §14d′'s bridge
does the rest.  ⚠ The family is written `accBase + 1 + 3*i` (what the driver's `a + st*i` shape
wants) while the `.prog` writes `accBase + 3*b + 1`; they are the same wire and the `funext`/`omega`
below is where that is discharged rather than assumed. -/

theorem scatterBand_lower (dim accBase maskBits F : Nat) (env : List (String × Nat)) :
    (elabAt gGadgets [] (F + 3) (("accBase", accBase) :: ("maskBits", maskBits) :: env)
        (Circ.call "scatterBand" [] MapExpr.idM)).toBaseCom [] dim
        (("accBase", accBase) :: ("maskBits", maskBits) :: env) 0
      = some (FormalRV.QParam.Ex1W.hBandComW dim (fun i => accBase + 1 + 3 * i) maskBits) := by
  have h : elabAt gGadgets [] (F + 3)
      (("accBase", accBase) :: ("maskBits", maskBits) :: env)
      (Circ.call "scatterBand" [] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets [] (F + 1)
          (("b", 0 + k) :: ("accBase", accBase) :: ("maskBits", maskBits) :: env)
          (Circ.H (GExpr.add
            (GExpr.add (GExpr.var "accBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "b")))
            (GExpr.lit 1))))
        (maskBits - 0) := rfl
  rw [h, Nat.sub_zero]
  refine toBaseCom_unrollAsc_HW _ (fun i => accBase + 1 + 3 * i) _ (fun k => ?_) maskBits
  show some (Com.embedU (BaseUCom.H (0 + (accBase + 3 * (0 + k) + 1))))
     = some (Com.embedU (BaseUCom.H (accBase + 1 + 3 * k)))
  rw [show 0 + (accBase + 3 * (0 + k) + 1) = accBase + 1 + 3 * k from by omega]

/-! ## §3 THE ROW -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`70_Gidney2025`'s `scatterBand` MEETS ITS SPEC** — the mask register, at stride
three, ends in the uniform superposition over all `2^maskBits` values.

⚠ `hfit` IS PER-WIRE and that is the block's OWN `requires` (`∀ k < maskBits . accBase + 3*k + 1 <
dim`).  A strided band's top wire is `accBase + 1 + 3*(maskBits-1)`, not `accBase + 1 + 3*maskBits`,
so reading the bound as an interval would assume more than the artifact states. -/
theorem scatterBand_correct (F : Nat) (c : Ctx) (dim accBase maskBits : Nat)
    (hfit : ∀ i, i < maskBits → accBase + 1 + 3 * i < dim)
    (hLo : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z) sbLo
        = ((accBase + 1 : Nat) : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z) sbHi
        = ((accBase + 1 + 3 * maskBits : Nat) : ℂ))
    (hN : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "maskBits"))) = 2 ^ maskBits)
    (hS : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z)
        ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "maskBits")).sqrt))
          = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ maskBits) : ℂ))) :
    specTriple gScatterReq gDefs F c dim
      (FormalRV.QParam.Ex1W.hBandComW dim (fun i => accBase + 1 + 3 * i) maskBits) := by
  -- The loop equation comes from the common Hoare range rule; the existing H-band theorem
  -- below supplies only its mathematical action on the initial zero vector.
  refine specTriple_of_conjugation gScatterReq gDefs F c dim _
    (FormalRV.QParam.Ex1W.bandMatW dim (fun i ↦ accBase + 1 + 3 * i) maskBits)
    (fun ρ ↦ HoarePrepLoops.hband dim _ maskBits ρ _ rfl)
    _ _ sb_assumes sb_ensures rfl ?_
  rw [sb_binders]
  change FormalRV.QParam.Ex1W.bandMatW dim (fun i ↦ accBase + 1 + 3 * i) maskBits *
    Ket.toVec gDefs F c dim _ = Ket.toVec gDefs F c dim _
  have hpre : Ket.toVec gDefs F c dim (.w (.ketConst false sbBand))
      = f_to_vec dim (fun _ ↦ false) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    exact foldl_setAt_false_eq _ _ (fun _ ↦ rfl)
  rw [hpre, sbBand, toVec_uniform_band_stride gDefs F c dim "s"
    ((SExpr.lit 2).pow (.var "maskBits")) sbLo sbHi (.lit 3)
    ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "maskBits")).sqrt))
    (accBase + 1) 3 maskBits (by omega) hN hLo hHi (fun _ ↦ valN_lit _ _ _ _)
    (fun j ↦ by
      apply valN_toN
      apply valN_var
      simp [Ctx.withVar, Ctx.lookupVar]) hS]
  exact FormalRV.QParam.Ex1W.bandMatW_on_zeros_norm dim _ maskBits hfit
    (fun a b _ _ he ↦ by omega)

/-! ## §4 THE TWO HALVES MEET, AND THE WITNESS -/

/-- The parsed call satisfies the parsed row on its explicitly prepared input. -/
theorem scatterBand_prepared_parsedCall (F : Nat) (c : Ctx)
    (dim accBase maskBits : Nat)
    (hfit : ∀ i, i < maskBits → accBase + 1 + 3 * i < dim)
    (hLo : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z) sbLo
        = ((accBase + 1 : Nat) : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z) sbHi
        = ((accBase + 1 + 3 * maskBits : Nat) : ℂ))
    (hN : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "maskBits"))) = 2 ^ maskBits)
    (hS : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "s" z)
        ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "maskBits")).sqrt))
          = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ maskBits) : ℂ)))
    (G : Nat) (env : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 3) (("accBase", accBase) :: ("maskBits", maskBits) :: env)
          (Circ.call "scatterBand" [] MapExpr.idM)).toBaseCom [] dim
          (("accBase", accBase) :: ("maskBits", maskBits) :: env) 0 = some C
      ∧ FormalRV.QParamSpec.Hoare.PreparedAt gScatterReq gDefs F c dim C :=
  ⟨_, scatterBand_lower dim accBase maskBits G env,
    (FormalRV.QParamSpec.Hoare.preparedAt_iff_runPost gScatterReq gDefs F c dim _ rfl).mpr
      (scatterBand_correct F c dim accBase maskBits hfit hLo hHi hN hS)⟩

end FormalRV.Audit.Gidney2025.SemanticProof
