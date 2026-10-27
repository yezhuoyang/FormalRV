import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticProof
import FormalRV.QParamSpec.Basis.Arithmetic.CascadeBasis

/-!
# `cxCascade`: the parsed row's bands, lowering and one-term action

This module sets up the row of `cxCascade`,

  gadget cxCascade[…](n, cStride, cBase, tStride, tBase):
    for 0 ≤ i < n:  CX(cBase + cStride*i, tBase + tStride*i)

It binds the parsed block and pins that it is a full triple (`gCxCascReq_is_a_full_triple`: `specTriple`
reads a missing `ensures` as `False`), states its bands, values and spectator-scoped family (`ccCBand`,
`ccTBand`, `ccFamily`, with `cc_binders`, `cc_assumes`, `cc_ensures`), proves the lowering
`cxCascade_lower`, and shows that the cascade takes one term of the superposition to one term (`ccEnc_step`,
`ccEnc_step_on`). The row itself is proved on the superposition in `HoareCascadeContract.block`.

## The cross-index `requires`

A `requires` that separates the two bands only at the same index (`cBase + cStride*i ≠ tBase + tStride*i`)
lets them interleave, and then trip `i` writes a wire that trip `i+1` reads as its control: at
`n=2, cBase=0, cStride=1, tBase=1, tStride=1, z=1` the gadget ends `{0:1, 1:1, 2:1}` where the `ensures`
demands `{0:1, 1:1, 2:0}`. The block's `requires` is cross-index, and `ccEnc_step`'s `hdisj` is exactly it.
The row quantifies over the amplitude function (`∀α`), and both sides carry the same coefficient expression,
so nothing needs to be known about it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCascade
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gCxCascReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "cxCascade"

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gCxCascReq_is_a_full_triple :
    (gCxCascReq.assumes.isSome && gCxCascReq.ensures.isSome) = true := rfl

/-! ## §1 THE BANDS AND THE VALUES, AS PARSED -/

def ccCBand : Band :=
  .strided .q (.var "cBase")
    ((SExpr.var "cBase").add ((SExpr.var "cStride").mul (.var "n"))) (.var "cStride")
def ccTBand : Band :=
  .strided .q (.var "tBase")
    ((SExpr.var "tBase").add ((SExpr.var "tStride").mul (.var "n"))) (.var "tStride")
def ccCVal : SExpr := (SExpr.var "x").mod ((SExpr.lit 2).pow (.var "n"))
def ccPreT : SExpr := (SExpr.var "x").shr (.var "n")
def ccPostT : SExpr := SExpr.app "bitXor" [.var "n", ccPreT, ccCVal]
def ccBound : SExpr := (SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "n"))
/-- SPECTATOR SCOPE (2026-09-16): the outer sum runs over the whole register's word `z`, the
amplitude is indexed by `z + 2^dim*x`, and `|z⟩_q[0, dim)` comes FIRST so that the two bands
overwrite it (`writeBits` folds left to right). -/
def ccDimBound : SExpr := (SExpr.lit 2).pow (.var "dim")
def ccAmpIdx : SExpr := (SExpr.var "z").add (ccDimBound.mul (.var "x"))
def ccSpect : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "dim"))
def ccFamily (target : SExpr) : Ket :=
  .sum "z" ccDimBound (.sum "x" ccBound (.smul (.amp "α" ccAmpIdx)
    (.w (.tensor (.tensor ccSpect (.ketE ccCVal ccCBand)) (.ketE target ccTBand)))))

theorem cc_binders : gCxCascReq.binders = [("α", none)] := rfl

theorem cc_assumes : gCxCascReq.assumes = some { ket := ccFamily ccPreT } := rfl

theorem cc_ensures : gCxCascReq.ensures = some { ket := ccFamily ccPostT } := rfl

/-! ## §2 THE LOWERING -/

set_option maxHeartbeats 1000000 in
theorem cxCascade_lower (dim n cS cB tS tB F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 3) env
        (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
          GExpr.lit tB] MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (cascGateS cB cS tB tS) n)) := by
  have h : elabAt gGadgets aenv (F + 3) env
      (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
        GExpr.lit tB] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun i => elabAt gGadgets aenv (F + 1) (("i", 0 + i) :: env)
          (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit cS) (GExpr.var "i")))
            (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "i")))))
        (n - 0) := rfl
  rw [h, Nat.sub_zero]
  exact toBaseCom_cascS gGadgets dim cB cS tB tS n F env venv aenv

/-! ## §3 ONE TERM OF THE SUPERPOSITION -/

/-- the `assumes` assignment at index `z`. -/
noncomputable def ccEnc (n cB cS tB tS z : Nat) : BasisFn :=
  writeBits (strideWires tB tS n) (z >>> n)
    (writeBits (strideWires cB cS n) (z % 2 ^ n) (fun _ => false))

set_option maxHeartbeats 2000000 in
/-- **THE CASCADE TAKES ONE TERM TO ONE TERM.**  `hdisj` is the REPAIRED `requires`;
with only the same-index form this is false, and `Gidney2025.prog` shipped the same-index
form. -/
theorem ccEnc_step (n cB cS tB tS z : Nat) (hcS : 0 < cS) (htS : 0 < tS)
    (hdisj : ∀ i k, i < n → k < n → cB + cS * i ≠ tB + tS * k) :
    FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) (ccEnc n cB cS tB tS z)
      = writeBits (strideWires tB tS n) (xorNN n (z >>> n) (z % 2 ^ n))
          (writeBits (strideWires cB cS n) (z % 2 ^ n) (fun _ => false)) := by
  have htinj : ∀ i k, i < n → k < n → i ≠ k → tB + tS * i ≠ tB + tS * k := by
    intro i k _ _ hne he
    exact hne (Nat.eq_of_mul_eq_mul_left htS (Nat.add_left_cancel he))
  set f : BasisFn := ccEnc n cB cS tB tS z with hf
  -- the encoding, read on each band
  have hfc : ∀ i, i < n → f (cB + cS * i) = Nat.testBit (z % 2 ^ n) i := by
    intro i hi
    rw [hf, ccEnc, writeBits_stride_off tB tS _ n _ _ (fun k hk he => hdisj i k hi hk he)]
    exact writeBits_stride_at cB cS _ hcS n _ i hi
  have hft : ∀ i, i < n → f (tB + tS * i) = Nat.testBit (z >>> n) i := by
    intro i hi
    rw [hf, ccEnc]
    exact writeBits_stride_at tB tS _ htS n _ i hi
  funext w
  by_cases hw : ∃ j, j < n ∧ w = tB + tS * j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [show FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) f (tB + tS * j)
          = cascActS cB cS tB tS n f (tB + tS * j) from rfl,
      cascActS_at cB cS tB tS f n j hj hdisj htinj, hft j hj, hfc j hj,
      writeBits_stride_at tB tS _ htS n _ j hj, testBit_xorNN _ _ n j hj]
  · have hw' : ∀ i, i < n → w ≠ tB + tS * i := fun i hi he => hw ⟨i, hi, he⟩
    rw [show FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) f w
          = cascActS cB cS tB tS n f w from rfl,
      cascActS_off cB cS tB tS f n w hw',
      hf, ccEnc, writeBits_stride_off tB tS _ n _ w (fun i hi he => hw' i hi he),
      writeBits_stride_off tB tS _ n _ w (fun i hi he => hw' i hi he)]

/-- THE SAME ACTION ON ANY BASE ASSIGNMENT (2026-09-16).  The spectator-scoped family puts the
register's word under the two bands; the cascade reads and writes the bands only, so the
base `f` is carried through untouched. -/
theorem ccEnc_step_on (n cB cS tB tS a b : Nat) (f : BasisFn) (hcS : 0 < cS) (htS : 0 < tS)
    (hdisj : ∀ i k, i < n → k < n → cB + cS * i ≠ tB + tS * k) :
    FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n)
      (writeBits (strideWires tB tS n) b (writeBits (strideWires cB cS n) a f))
      = writeBits (strideWires tB tS n) (xorNN n b a)
          (writeBits (strideWires cB cS n) a f) := by
  have htinj : ∀ i k, i < n → k < n → i ≠ k → tB + tS * i ≠ tB + tS * k := by
    intro i k _ _ hne he
    exact hne (Nat.eq_of_mul_eq_mul_left htS (Nat.add_left_cancel he))
  set g : BasisFn := writeBits (strideWires tB tS n) b (writeBits (strideWires cB cS n) a f)
    with hg
  have hgc : ∀ i, i < n → g (cB + cS * i) = Nat.testBit a i := by
    intro i hi
    rw [hg, writeBits_stride_off tB tS _ n _ _ (fun k hk he => hdisj i k hi hk he)]
    exact writeBits_stride_at cB cS _ hcS n _ i hi
  have hgt : ∀ i, i < n → g (tB + tS * i) = Nat.testBit b i := by
    intro i hi
    rw [hg]
    exact writeBits_stride_at tB tS _ htS n _ i hi
  funext w
  by_cases hw : ∃ j, j < n ∧ w = tB + tS * j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [show FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) g (tB + tS * j)
          = cascActS cB cS tB tS n g (tB + tS * j) from rfl,
      cascActS_at cB cS tB tS g n j hj hdisj htinj, hgt j hj, hgc j hj,
      writeBits_stride_at tB tS _ htS n _ j hj, testBit_xorNN _ _ n j hj]
  · have hw' : ∀ i, i < n → w ≠ tB + tS * i := fun i hi he => hw ⟨i, hi, he⟩
    rw [show FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) g w
          = cascActS cB cS tB tS n g w from rfl,
      cascActS_off cB cS tB tS g n w hw',
      hg, writeBits_stride_off tB tS _ n _ w hw', writeBits_stride_off tB tS _ n _ w hw']

/-! ## §4 THE ROW — proved on the superposition in `HoareCascadeContract.block` (2026-09-16).

The old `cxCascade_correct` was a `specTriple` on the two-band family; with the row at spectator
scope the row IS `HoareCascadeContract.block`: `family_density` (the family's vector is the
superposition of its members), `superOf_map` with `IsPairChannel.gateCom` (the gate acts on
every member) and `ccEnc_step_on` (what it does to a member). -/

end FormalRV.Audit.Gidney2025.SemanticProof
