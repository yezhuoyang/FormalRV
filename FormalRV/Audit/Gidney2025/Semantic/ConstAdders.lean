/-
  FormalRV.Audit.Gidney2025.Semantic.ConstAdders — **`addConstNoCarry` AND `conditionalAddPNC`,
  LOWERED.**

  These are the two gadgets `gLoop2Step` is built from, and each is a three-line conjugation:

      addConstNoCarry(W, d, cb)      = prepConst(W,d)      ; gidneyAddNoCarry(W,cb) ; prepConst(W,d)
      conditionalAddPNC(W, f, p, cb) = prepMaskedP(W,p,f)  ; gidneyAddNoCarry(W,cb) ; prepMaskedP(W,p,f)

  Every part is already lowered — `Semantic/PrepGadgets.lean` for the two preps (landing on
  `Arithmetic/ModularAdder/`'s own `prepareConstRead` / `prepareMaskedConstRead`) and
  `Semantic/MeasAdderShared.lean` for the adder (built from `30_MeasAdder.prog`'s `fpCell` and
  `relCom`).  So this file is assembly: three rewrites each, no new circuit reasoning.

  ⚠ **OFFSET `0`, AND THAT IS NOT A RESTRICTION HERE.**  `PrepGadgets`' lowerings are stated at
  offset `0` because the `Gate` they land on carries ABSOLUTE wire indices, and `gateCom` has no
  shifted form.  That is the right frame for these gadgets: `gLoop2Step` supplies the offset
  OUTSIDE them, with `@ shift(dlogBase)`, which is a `Circ.embed` and is applied by `toBaseCom`'s
  own `off` accumulator.

  ⚠ **FUEL IS MEASURED, NOT GUESSED.**  The body is `seq A (seq B C)`, so at top `F+23` the three
  parts land at `F+21`, `F+20`, `F+20` — pinned by `rfl` before anything was built on it.  The
  offsets are what they are because `gidneyAddNoCarry` itself needs `F+20` (its `Meas*Rev` cells
  are seven `Circ` levels deep, and a symbolic fuel stalls where a numeral would reduce to `0`).

  ⚠ These are LOWERINGS, not rows.  `70_Gidney2025.prog` declares no `spec` for either gadget; the
  row they feed is `gLoop2Step`.  What is still owed for that row is the SEMANTIC step — that this
  conjugation computes `(x + d) mod 2^W` — for which `gidney_modadd.prog`'s `maAddConst`/`maCondAdd`
  are a template over the UNMEASURED adder, not a source.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.PrepGadgets
import FormalRV.Audit.Gidney2025.Semantic.MeasAdderShared

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

namespace FormalRV.Audit.Gidney2025.ConstAdders

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Audit.Gidney2025.PrepGadgets (g_prepConst_lower g_prepMaskedP_lower)
open FormalRV.Audit.Gidney2025.MeasAdderShared (g_addNoCarry_lower ncCell)
open FormalRV.QParamSpec.CorpusRail (gateCom)
open FormalRV.QParamSpec.CorpusMeasAdder (fpCell)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead)

/-- the carry-free adder's lowering, named once so the two conjugations below read. -/
noncomputable def addNoCarryCom (dim W CB : Nat) : BaseCom dim :=
  Com.useq ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip)
    (Com.useq
      ((List.range W).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1)))))
        Com.cskip)
      ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (ncCell dim 0 W CB k)) Com.cskip))

/-- ★★★★★★★ **`addConstNoCarry` IS ITS CONJUGATION, LOWERED.**  `prepareConstRead` on both sides
    of the carry-free adder — the shape `Arithmetic/ModularAdder/`'s `maAddConst` has over the
    unmeasured adder. -/
theorem g_addConstNoCarry_lower (dim W D CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 23) env
        (Circ.call "addConstNoCarry" [GExpr.lit W, GExpr.lit D, GExpr.lit CB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (prepareConstRead W D))
          (Com.useq (addNoCarryCom dim W CB) (gateCom dim (prepareConstRead W D)))) := by
  show (match (elabAt gGadgets [] (F + 21) env
                (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D] MapExpr.idM)).toBaseCom
                  [] dim venv 0,
              (match (elabAt gGadgets [] (F + 20) env
                       (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB]
                         MapExpr.idM)).toBaseCom [] dim venv 0,
                     (elabAt gGadgets [] (F + 20) env
                       (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D]
                         MapExpr.idM)).toBaseCom [] dim venv 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [g_prepConst_lower dim W D (F + 13) env venv,
      g_addNoCarry_lower dim 0 W CB F env venv,
      g_prepConst_lower dim W D (F + 12) env venv]
  rfl

/-- ★★★★★★★ **AND `conditionalAddPNC` IS THE FLAG-GATED TWIN.**  `prepareMaskedConstRead` writes
    the addend into the read band THROUGH the flag, so at `flag = 0` the band stays clean and the
    adder it conjugates adds zero — the gating is in the PREP, not in the adder. -/
theorem g_conditionalAddPNC_lower (dim W FL P CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 23) env
        (Circ.call "conditionalAddPNC" [GExpr.lit W, GExpr.lit FL, GExpr.lit P, GExpr.lit CB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (prepareMaskedConstRead W P FL))
          (Com.useq (addNoCarryCom dim W CB)
                    (gateCom dim (prepareMaskedConstRead W P FL)))) := by
  show (match (elabAt gGadgets [] (F + 21) env
                (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL]
                  MapExpr.idM)).toBaseCom [] dim venv 0,
              (match (elabAt gGadgets [] (F + 20) env
                       (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB]
                         MapExpr.idM)).toBaseCom [] dim venv 0,
                     (elabAt gGadgets [] (F + 20) env
                       (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL]
                         MapExpr.idM)).toBaseCom [] dim venv 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [g_prepMaskedP_lower dim W P FL (F + 13) env venv,
      g_addNoCarry_lower dim 0 W CB F env venv,
      g_prepMaskedP_lower dim W P FL (F + 12) env venv]
  rfl

/-! ## §V ANTI-VACUITY

⚠ The conjugation is `prep ; adder ; prep` with the SAME prep on both sides, so a lowering that
collapsed the preps to `Circ.skip` would still typecheck and would say nothing about the addend.
`PrepGadgets` §V already pins that the preps are non-trivial at a constant with bits set; what is
checked here is that the ASSEMBLED gadget is not the identity either. -/

theorem g_addConstNoCarry_is_not_trivial :
    elabAt gGadgets [] 25 []
        (Circ.call "addConstNoCarry" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 40] MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

theorem g_conditionalAddPNC_is_not_trivial :
    elabAt gGadgets [] 25 []
        (Circ.call "conditionalAddPNC" [GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 40]
          MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

end FormalRV.Audit.Gidney2025.ConstAdders
