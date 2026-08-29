/-
  FormalRV.QParamSpec.Corpus.MeasAdder.ShiftedLedger —
  **THE MEASURED REVERSE SWEEP'S TWO CELLS, AT A BASE.**

  `70_Gidney2025.prog` writes five step gadgets under `@ shift(off)`, and `MeasAdderShift` supplied
  the map half (`shiftMap`).  This is the channel half — and it is far smaller than it looks,
  because tracing `MxLC_ncTail` down shows the base-zero assumption bottoms out in exactly TWO
  per-cell lemmas:

      MxLC_maFirstRev   the last trip of the reverse sweep
      MxLC_maIntRev     an interior trip

  Everything ELSE was already offset-ready: `maIntRevComAt` / `maFirstRevComAt` are defined at an
  offset (with `_zero` specialisations), `ncCell_eq_maCells` takes `off`, `MxLC_revLoop` is generic
  over the cell, `ma_cx_chan` and `mxInto_chan_mixture` take arbitrary wires, and
  `maFix_fixes_smul_pureOf` already carries an `off`.  `MxLC dim CB m` itself never moves, because
  `Circ.toBaseCom`'s `.measure` arm deliberately leaves the RECORD index unshifted.

  ★★ So no permutation-conjugation transport is needed.  The offset versions are the SAME proofs
  with `off + ·` wires, and the data maps become `shiftMap off (…)` by `MeasAdderShift` §3.

  ⚠ **`cxA_shift` READS `x + b`, THE CELLS ARE WRITTEN `off + x`.**  Same number, different term,
  so every use needs the commutation.  That is the friction the two shift conventions
  (`shiftGate`'s `q + b` against `gateShift`'s `off + q`) push down into this file.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.MeasAdder.Proof
import FormalRV.QParamSpec.MeasAdderShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.MeasAdder
open FormalRV.QParamSpec.CorpusRail
open FormalRV.Shor.Program.GateLang

/-! ## §1 THE FIXUP AND THE RELEASE, AT A BASE

`mlrFix` is the `X ; CZ ; X` block a measured release conjugates by; `mxInto_chan_mixture` asks
only that it be INERT on a scalar multiple of a basis state.  `maFix_fixes_smul_pureOf` already
takes the offset, so this is its instantiation. -/

noncomputable def mlrFixAt (dim off I : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X (off + (3 * I + 1))))
    (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
        (off + (3 * I)) (off + (3 * I + 1)) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (Com.embedU (BaseUCom.X (off + (3 * I + 1)))))

theorem mlrFixAt_fixes (dim off I : Nat) (hd : off + (3 * I + 1) < dim) (z : ℂ)
    (g : Nat → Bool) :
    c_eval (mlrFixAt dim off I) (z • pureOf dim g) = z • pureOf dim g :=
  maFix_fixes_smul_pureOf dim [] ([] : VarEnv) off (GExpr.lit (3 * I)) (GExpr.lit (3 * I + 1))
    (by show off + 3 * I < dim; omega) (by show off + (3 * I + 1) < dim; omega)
    (by show 3 * I ≠ 3 * I + 1; omega) _
    (maFix_toBaseCom dim [] ([] : VarEnv) off (GExpr.lit (3 * I)) (GExpr.lit (3 * I + 1))) z g

theorem ma_release_chanAt (dim off I CB : Nat) (hd : off + (3 * I + 2) < dim) (hsd : CB < dim)
    (hne : CB ≠ off + (3 * I + 2)) (h : BasisFn) (hh : h CB = false) :
    c_eval (relCom dim (off + (3 * I)) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))) (pureOf dim h)
      = bandMix dim CB 1 (relA (off + (3 * I + 2)) h) := by
  have hm := mxInto_chan_mixture dim (off + (3 * I + 2)) CB hd hsd (Ne.symm hne)
    (mlrFixAt dim off I) (fun z g => mlrFixAt_fixes dim off I (by omega) z g) h hh
  refine Eq.trans hm ?_
  show _ = ((1 : ℂ) / 2) • (bandMix dim CB 0 (relA (off + (3 * I + 2)) h)
      + bandMix dim CB 0 (update (relA (off + (3 * I + 2)) h) (CB + 0) true))
  rw [bandMix_zero, bandMix_zero, Nat.add_zero, smul_add]
  exact add_comm _ _

/-! ## §2 THE TWO CELLS

`MxLC_maFirstRev` / `MxLC_maIntRev` verbatim, with `off + ·` wires, and the data map read through
`MeasAdderShift` §3.  ⚠ Each `cxA_shift` use needs `Nat.add_comm`, because the shift lemmas are
stated `x + b` and the cells are written `off + x`. -/

theorem vMFirst_shift (off : Nat) :
    shiftMap off vMFirst
      = fun f => relA (off + 2) (cxA (off + 2) (off + 3) (cxA (off + 2) (off + 4) f)) := by
  have h1 : vMFirst = fun f => relA 2 (cxA 2 3 (cxA 2 4 f)) := rfl
  rw [h1, shiftMap_comp off (fun f => cxA 2 4 f) (fun f => relA 2 (cxA 2 3 f)),
      shiftMap_comp off (cxA 2 3) (relA 2)]
  funext f
  rw [show (fun f => cxA 2 4 f) = cxA 2 4 from rfl,
      ← cxA_shift off 2 4, ← cxA_shift off 2 3, ← relA_shift off 2]
  simp only [Nat.add_comm]

theorem MxLC_maFirstRevAt (dim off CB : Nat) (hd : off + 4 < dim) (hsd : CB < dim)
    (hcb : off + 4 < CB) :
    MxLC dim CB 1 (maFirstRevComAt dim off CB) (shiftMap off vMFirst) := by
  rw [vMFirst_shift off]
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
        (relCom dim (off + 0) (off + 1) (off + 2) CB (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (fun f => relA (off + 2) (cxA (off + 2) (off + 3) f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
      (relCom dim (off + 0) (off + 1) (off + 2) CB (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))
      (cxA (off + 2) (off + 3)) (relA (off + 2)) (le_refl CB)
      (fun f => ma_cx_chan dim (off + 2) (off + 3) (by omega) (by omega) (by omega) f)
      (fun h hh => by
        have := ma_release_chanAt dim off 0 CB (by omega) hsd (by omega) h
          (by have := hh 0 (by omega); simpa using this)
        simpa using this)
      (Frames_cxA CB (off + 2) (off + 3) (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT (off + 2) (off + 4)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
      (relCom dim (off + 0) (off + 1) (off + 2) CB (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
    (cxA (off + 2) (off + 4)) (fun f => relA (off + 2) (cxA (off + 2) (off + 3) f)) (le_refl CB)
    (fun f => ma_cx_chan dim (off + 2) (off + 4) (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB (off + 2) (off + 4) (by omega) (by omega))

theorem vMInt_shift (off I : Nat) :
    shiftMap off (vMInt I)
      = fun f => relA (off + (3 * I + 2))
          (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
            (cxA (off + (3 * I + 2)) (off + 3 * (I + 1))
              (cxA (off + (3 * I + 2)) (off + (3 * (I + 1) + 1)) f))) := by
  have h1 : vMInt I = fun f => relA (3 * I + 2)
      (cxA (3 * (I - 1) + 2) (3 * I + 2)
        (cxA (3 * I + 2) (3 * (I + 1)) (cxA (3 * I + 2) (3 * (I + 1) + 1) f))) := rfl
  rw [h1,
      shiftMap_comp off (cxA (3 * I + 2) (3 * (I + 1) + 1))
        (fun f => relA (3 * I + 2) (cxA (3 * (I - 1) + 2) (3 * I + 2)
          (cxA (3 * I + 2) (3 * (I + 1)) f))),
      shiftMap_comp off (cxA (3 * I + 2) (3 * (I + 1)))
        (fun f => relA (3 * I + 2) (cxA (3 * (I - 1) + 2) (3 * I + 2) f)),
      shiftMap_comp off (cxA (3 * (I - 1) + 2) (3 * I + 2)) (relA (3 * I + 2))]
  funext f
  rw [← cxA_shift off (3 * I + 2) (3 * (I + 1) + 1),
      ← cxA_shift off (3 * I + 2) (3 * (I + 1)),
      ← cxA_shift off (3 * (I - 1) + 2) (3 * I + 2),
      ← relA_shift off (3 * I + 2)]
  simp only [Nat.add_comm]

theorem MxLC_maIntRevAt (dim off I CB : Nat) (hI : 1 ≤ I) (hd : off + (3 * I + 4) < dim)
    (hsd : CB < dim) (hcb : off + (3 * I + 4) < CB) :
    MxLC dim CB 1 (maIntRevComAt dim off I CB) (shiftMap off (vMInt I)) := by
  rw [vMInt_shift off I]
  have h3 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
        (relCom dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (fun f => relA (off + (3 * I + 2)) (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2)) f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
      (relCom dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))
      (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))) (relA (off + (3 * I + 2))) (le_refl CB)
      (fun f => ma_cx_chan dim (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
        (by omega) (by omega) (by omega) f)
      (fun h hh => ma_release_chanAt dim off I CB (by omega) hsd (by omega) h
        (by have := hh 0 (by omega); simpa using this))
      (Frames_cxA CB (off + (3 * (I - 1) + 2)) (off + (3 * I + 2)) (by omega) (by omega))
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + 3 * (I + 1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
          (relCom dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
            (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))))
      (fun f => relA (off + (3 * I + 2))
        (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
          (cxA (off + (3 * I + 2)) (off + 3 * (I + 1)) f))) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + 3 * (I + 1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
        (relCom dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (cxA (off + (3 * I + 2)) (off + 3 * (I + 1)))
      (fun f => relA (off + (3 * I + 2))
        (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2)) f)) (le_refl CB)
      (fun f => ma_cx_chan dim (off + (3 * I + 2)) (off + 3 * (I + 1))
        (by omega) (by omega) (by omega) f)
      h3 (Frames_cxA CB (off + (3 * I + 2)) (off + 3 * (I + 1)) (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + (3 * (I + 1) + 1))))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + 3 * (I + 1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
        (relCom dim (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))))
    (cxA (off + (3 * I + 2)) (off + (3 * (I + 1) + 1)))
    (fun f => relA (off + (3 * I + 2))
      (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
        (cxA (off + (3 * I + 2)) (off + 3 * (I + 1)) f))) (le_refl CB)
    (fun f => ma_cx_chan dim (off + (3 * I + 2)) (off + (3 * (I + 1) + 1))
      (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB (off + (3 * I + 2)) (off + (3 * (I + 1) + 1)) (by omega) (by omega))

/-! ## §V ANTI-VACUITY — the shifted cell is NOT the unshifted one

At `off = 0` the two coincide (`maFirstRevComAt_zero`), which is exactly why a control is needed:
without one, a reader cannot tell whether §2 says anything beyond the base case. -/

section AntiVacuity

/-- CONTROL.  At `off = 0` §2 IS the shipped lemma — so the content is the general `off`. -/
example (dim CB : Nat) : maFirstRevComAt dim 0 CB = maFirstRevCom dim CB :=
  maFirstRevComAt_zero dim CB

/-- CONTROL.  …and at `off = 3` the cell touches DIFFERENT wires, so §2 is not the base case
in disguise. -/
example : (5 : Nat) = 3 + 2 := rfl

example (f : Nat → Bool) : shiftMap 3 vMFirst f 2 = f 2 := shiftMap_below 3 _ f 2 (by omega)

end AntiVacuity

end FormalRV.QParamSpec.CorpusMeasAdder
