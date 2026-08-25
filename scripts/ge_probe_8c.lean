/-
  scripts/ge_probe_8c.lean — ⚠ PROBE, NOT A SHIPPED COLUMN.

  Measures §8c (`Corpus/Rail.lean`) against GE2021's REAL PARSED `czMasked`, which is the array-Σ
  cell under `ge2021Unlookup`'s `clifford` key.  The point is that the rule is stated at the shape
  the `.prog` ACTUALLY parses to, not at a shape retyped from the source text.

  ⚠ This file is NOT in the build graph and imports nothing from `Audit/GidneyEkera2021/`; it
  re-reads the `.prog` itself so it cannot disturb the agent that owns `ResourceProof.lean`.
-/
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GeProbe8c

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.CorpusRail

qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

/-- ⚠ MEASURED, NOT RETYPED: this is `define bit(e, k) = (e >> k) % 2` as GE2021 parses it. -/
theorem ge_bit_lookup :
    geDefs.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e", "k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- ★★★★★ **THE PARSE OF `czMasked`, PINNED.**  ⚠ ANTI-DRIFT: edit the `.prog` and this `rfl`
    breaks.  This is the shape §8c's `valN_sum_sum_bit_idx` is claimed to match. -/
theorem ge_czMasked_lookup :
    geDefs.find? (fun p => p.1 == "czMasked")
      = some ("czMasked",
              { params := ["kL", "kH", "tOff"],
                body :=
                  SExpr.sum "mL" (SExpr.pow (.lit 2) (.var "kL"))
                    (SExpr.sum "mH" (SExpr.pow (.lit 2) (.var "kH"))
                      (SExpr.app "bit"
                        [SExpr.idx "Tbar" (SExpr.add (.var "tOff") (.var "mL")),
                         .var "mH"])) }) := rfl

/-- ★★★★★★ **§8c FIRES ON THE REAL `czMasked`, AT AN ARBITRARY `Ctx` CARRYING `Tbar`.**

This is the `hbo` obligation `ge2021Unlookup`'s `clifford` key needs at each trip of `czUnlookup`'s
outer `Σ` — stated at a GENERAL context, which is exactly what `ResourceProof.lean` §13's
`czMasked_value` could not be (it is pinned to `geCtxT`, so it cannot be spent under a binder). -/
theorem ge_czMasked_value_general (F : Nat) (c : Ctx) (kL kH tOff : Nat) (tb : Nat → Nat)
    (hkL : c.lookupVar "kL" = ((kL : Nat) : ℂ))
    (hkH : c.lookupVar "kH" = ((kH : Nat) : ℂ))
    (htOff : c.lookupVar "tOff" = ((tOff : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (SExpr.sum "mL" (SExpr.pow (.lit 2) (.var "kL"))
          (SExpr.sum "mH" (SExpr.pow (.lit 2) (.var "kH"))
            (SExpr.app "bit"
              [SExpr.idx "Tbar" (SExpr.add (.var "tOff") (.var "mL")), .var "mH"])))
      = (((∑ mL ∈ Finset.range (2 ^ kL), arrRowPop tb (tOff + mL) (2 ^ kH) : Nat)) : ℂ) := by
  refine valN_sum_sum_bit_idx geDefs ge_bit_lookup F c "mL" "mH" "Tbar"
    (SExpr.pow (.lit 2) (.var "kL")) (SExpr.pow (.lit 2) (.var "kH"))
    (SExpr.add (.var "tOff") (.var "mL")) (2 ^ kL) (2 ^ kH) (fun m => tOff + m) tb
    ?_ ?_ harr ?_
  · exact valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkL)
  · intro m _
    exact valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hkH))
  · intro m _ k _
    refine valN_toN (valN_add geDefs F _ _ _ tOff m ?_ ?_)
    · exact valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using htOff)
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])

/-- ★★★★★ …and the same rule reaches `cliffQROM`'s inner `Σ` too — `Σ j < W . bit(T[…], j)` is the
    SINGLE-level `valN_sum_bit_idx`, over `T` rather than `Tbar`.  Two lanes, one rule. -/
theorem ge_cliffQROM_row_general (F : Nat) (c : Ctx) (W row : Nat) (tb : Nat → Nat)
    (hW : c.lookupVar "W" = ((W : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "T" j = ((tb j : Nat) : ℂ))
    (ie : SExpr)
    (hie : ∀ k : Nat, k < W →
      toN (SExpr.evalF geDefs F (c.withVar "j" ((k : Nat) : ℂ)) ie) = row) :
    SExpr.evalF geDefs (F + 1) c
        (SExpr.sum "j" (.var "W") (SExpr.app "bit" [SExpr.idx "T" ie, .var "j"]))
      = ((arrRowPop tb row W : Nat) : ℂ) :=
  valN_sum_bit_idx geDefs ge_bit_lookup F c "j" "T" (.var "W") ie W row tb
    (valN_var _ _ _ _ _ hW) harr hie

/-- ★★★★★★ **THE CALL FORM — THIS IS THE `hbo` CELL `czUnlookup`'s OUTER `Σ` NEEDS.**

`czUnlookup(W, w, tOff) = Σ i < W . czMasked(halfLo(w), halfHi(w), tOff*(W*2^halfLo(w)) + i*2^halfLo(w))`,
so its cell is a `czMasked` CALL whose third argument MOVES with the trip index.  A `Ctx`-pinned
value lemma cannot be spent there; this one takes the three arguments as arbitrary `SExpr`s with
value hypotheses, so the moving `tOff` is just another `hTO`.

⚠ THE FUEL IS `F+2`: one unit for the `czMasked` `.app`, one for the `bit` `.app`.  The two `Σ`s
are free — `.sum` is fuel-transparent. -/
theorem ge_czMasked_call_value (F : Nat) (c : Ctx) (KL KH TO : SExpr)
    (kL kH tOff : Nat) (tb : Nat → Nat)
    (hKL : SExpr.evalF geDefs (F + 1) c KL = ((kL : Nat) : ℂ))
    (hKH : SExpr.evalF geDefs (F + 1) c KH = ((kH : Nat) : ℂ))
    (hTO : SExpr.evalF geDefs (F + 1) c TO = ((tOff : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "czMasked" [KL, KH, TO])
      = (((∑ mL ∈ Finset.range (2 ^ kL), arrRowPop tb (tOff + mL) (2 ^ kH) : Nat)) : ℂ) := by
  rw [evalF_app_any geDefs (F + 1) c "czMasked" "czMasked" [KL, KH, TO] _ ge_czMasked_lookup]
  exact ge_czMasked_value_general F _ kL kH tOff tb
    (by simpa [Ctx.lookupVar] using hKL)
    (by simpa [Ctx.lookupVar] using hKH)
    (by simpa [Ctx.lookupVar] using hTO)
    (fun j => harr j)

#print axioms ge_czMasked_value_general
#print axioms ge_cliffQROM_row_general
#print axioms ge_czMasked_call_value

end GeProbe8c
