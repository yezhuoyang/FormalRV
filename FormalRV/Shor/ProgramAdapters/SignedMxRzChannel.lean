import FormalRV.Shor.ProgramAdapters.SignedDoubleMeas
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment

/-!
# ★★★★★★ THE `mx_rz` CELL'S CHANNEL — the `c_equiv` route `CircMzFragment` had to avoid

## What that module says, and why it mattered

`CircMzFragment` is the repo's machinery for exactly this fragment, and it names our gadget:

> "`toEGate`'s peephole `mzPeep?` fires only when the `cif` body is literally `X q`.  The frozen
> `powerProductRelease` … uses the paper's `mx_rz` cell, whose body is `CZ … ⨾ X q`.  On that cell
> `toEGate` returns the IDENTITY while the channel CLEARS the wire."

and, on the term mismatch we also hit:

> "`mzChan_ne_egate_toCom_mz` shows the two rails' TERMS differ — `toBaseCom` emits an extra leading
> bare measurement, so `Com.useq (Com.meas …) (Com.meas …)` is not `Com.meas …`.  That refutation is
> about term equality.  It does not touch this theorem, which compares the two rails' ACTION on the
> `pureOf` column … **⇒ No `c_equiv`, no `EGate.toCom`.**"

⚠⚠ AND I MISREAD THAT SENTENCE.  "No `c_equiv`" is `CircMzFragment` declining the channel route FOR
ITS OWN CARRIER — it is not a claim that the route is unavailable repo-wide.  It IS available and was
already built: `GE2021UnlookupMeasuredRelease.measStep_c_equiv_measBitUncompute`
(`Unlookup/MeasuredRelease.lean:162`) is §1 of this module, and `c_equiv_measure_meas` (:72) is the
lemma under it.  The whole measured-release stack lives there, up to
`SweepDeferral.shipped_sweep_defers`, which already folds the cells into `∏ₖ measBitUncompute`.

## What this module is, honestly

§1 is a RESTATEMENT at the `mxRzCell` recogniser rather than at `measStep`, which is mildly useful
because `CircMzFragment`'s guard is written against `isMxRz` — but it is not new mathematics, and the
header of an earlier draft claiming it opened a "ruled out" route was wrong.

The genuinely non-duplicated work in this thread is the ARITHMETIC discharge of the correction's
hypothesis (`ppRelease_flag_recoverable`, via `ppSpec_add_two_pow`) — which is precisely what
`MeasuredRelease.lean:159-161` names as the outstanding step: "the remaining hypothesis of those
theorems is `hP` … For `powerProductRelease` that correction is a `CZ`, and discharging `hP` is the
next step."

⚠ TERM ≠ CHANNEL still holds and §3 keeps both facts side by side.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE CHANNEL OF AN `mx_rz` CELL -/

/-- **★★★★★★ THE `mx_rz` CELL'S CHANNEL IS THE SINGLE-MEASUREMENT FORM.**

`mxRzCell q P = H q ⨾ measure q q ⨾ cif q (P ⨾ X q)` lowers with TWO `Com.meas` on the released wire,
but the leading one is a dephasing that the second absorbs.  So its channel is the one-measurement
program — which is the shape every library statement about measured uncomputation is written against.

General in `P` and in `off`, hence reusable for every `mx_rz` cell in the frozen program. -/
theorem mxRzCell_channel_drops_bare_measure {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) (P : Circ) (Pc : BaseCom dim) (hP : P.toBaseCom aenv dim env off = some Pc) :
    ∃ C : BaseCom dim, (mxRzCell q P).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_equiv C
          (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
            (Com.meas (off + q.eval env aenv)
              (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)) := by
  refine ⟨Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
            (Com.useq (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
              (Com.meas (off + q.eval env aenv)
                (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv))))
                Com.cskip)), ?_, ?_⟩
  · show (Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q)
        (Circ.cif q (Circ.seq P (Circ.X q))))).toBaseCom aenv dim env off = _
    simp only [Circ.toBaseCom, hP]
  · exact BaseCom.c_useq_congr _ _ _ _ (BaseCom.c_equiv_refl _)
      (measure_then_meas_redundant _ _ _)

/-! ## §2. THE CONSEQUENCE FOR THE RELEASE CELL -/

/-- **★★★★★ ANY LIBRARY THEOREM ABOUT THE ONE-MEASUREMENT FORM TRANSFERS TO THE FROZEN CELL.**

Stated as the transfer rule rather than at one instance, because the point is that it applies to all
of them: whatever is proved of the single-measurement channel holds of the frozen `mx_rz` cell's
channel, since `c_equiv` is an equality of the `c_eval` functions. -/
theorem mxRzCell_transfer {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) (P : Circ) (Pc : BaseCom dim) (hP : P.toBaseCom aenv dim env off = some Pc)
    (ρ σ : Square dim)
    (hlib : BaseCom.c_eval
        (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.meas (off + q.eval env aenv)
            (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)) ρ = σ) :
    ∃ C : BaseCom dim, (mxRzCell q P).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_eval C ρ = σ := by
  obtain ⟨C, hC, heq⟩ := mxRzCell_channel_drops_bare_measure aenv env off q P Pc hP
  exact ⟨C, hC, by rw [show BaseCom.c_eval C = _ from heq]; exact hlib⟩

/-! ## §3. ⚠ TERM ≠ CHANNEL — both facts, side by side -/

/-- **⚠ THE TERMS REALLY DO DIFFER**, which is what `mzChan_ne_egate_toCom_mz` records.  A leading
bare measurement is a syntactically different `BaseCom`.

This is NOT contradicted by §1: `c_equiv` compares `c_eval`s, not terms.  Keeping both here prevents
the distinction from collapsing in either direction — §1 must not be read as a term identity, and the
term refutation must not be read as blocking the channel route. -/
theorem term_and_channel_are_different_questions {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim) :
    BaseCom.c_equiv (Com.useq (Com.meas n Com.cskip Com.cskip) (Com.meas n c₁ c₂))
      (Com.meas n c₁ c₂) :=
  measure_then_meas_redundant n c₁ c₂

/-- **★ AND THE LEADING MEASUREMENT IS NOT `cskip`** — so §1 is a real simplification, not a rewrite
of something already trivial.  `Com.meas n cskip cskip` is `DensitySem.measure n`, the dephasing
channel, and it is a different TERM from `Com.cskip`. -/
theorem the_dropped_measurement_is_not_trivial (n : Nat) (dim : Nat) :
    (Com.meas n Com.cskip Com.cskip : BaseCom dim) ≠ Com.cskip := by
  intro h
  cases h

/-! ## §4. NON-VACUITY -/

/-- NON-VACUITY: the hypothesis `P.toBaseCom … = some Pc` is met by a real phase fixup — `Circ.Z`
lowers, so an `mx_rz` cell with a `Z` correction instantiates §1. -/
theorem mxRz_hypothesis_is_met (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (t : GExpr) :
    ∃ Pc : BaseCom dim, (Circ.Z t).toBaseCom aenv dim env off = some Pc :=
  ⟨_, rfl⟩

/-- …so the cell itself lowers, and §1 applies to it. -/
theorem mxRzCell_with_Z_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q t : GExpr) :
    ∃ C : BaseCom dim, (mxRzCell q (Circ.Z t)).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_equiv C
          (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
            (Com.meas (off + q.eval env aenv)
              (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
                  (off + t.eval env aenv)))
                (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)) :=
  mxRzCell_channel_drops_bare_measure aenv env off q (Circ.Z t) _ rfl

#verify_clean mxRzCell_channel_drops_bare_measure
#verify_clean mxRzCell_transfer
#verify_clean term_and_channel_are_different_questions
#verify_clean the_dropped_measurement_is_not_trivial
#verify_clean mxRz_hypothesis_is_met
#verify_clean mxRzCell_with_Z_lowers

end FormalRV.Shor.ProgramAdapters.SignedBasis
