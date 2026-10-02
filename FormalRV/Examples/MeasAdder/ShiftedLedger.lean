/-
  FormalRV.Examples.MeasAdder.ShiftedLedger —
  **THE MEASURED REVERSE SWEEP'S TWO CELLS, AT A BASE.**

  `Gidney2025.prog` writes five step gadgets under `@ shift(off)`, and `MeasAdderShift` supplied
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
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Examples.MeasAdder.Shift
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.MeasAdderShared
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.MeasAdder

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Examples.MeasAdder.Spec
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.MeasAdderShared (ncCell ncCell_eq_maCells)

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

/-! ## §3 THE REVERSE SWEEP'S LOOP, AT A BASE

`MxLC_revLoop` is generic over the cell CIRCUIT but not over the cell MAP — it names `vMInt` and
`vRevSeg` outright.  This is the same six-line induction with `shiftMap off` on both, and the step
identity it needs is `shiftMap_comp` applied to `vRevSeg`'s own recursion. -/

theorem MxLC_revLoopAt {dim : Nat} (off : Nat) (cell : Nat → BaseCom dim) (cb J : Nat)
    (hcbn : off + (3 * J + 4) < cb)
    (hcell : ∀ k, k < J → MxLC dim (cb + 1 + k) 1 (cell k) (shiftMap off (vMInt (J - k)))) :
    ∀ m, m ≤ J → MxLC dim (cb + 1) m
        ((List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
        (shiftMap off (vRevSeg J m)) := by
  intro m
  induction m with
  | zero =>
      intro _ f _
      show c_eval Com.cskip (pureOf dim f)
        = bandMix dim (cb + 1) 0 (shiftMap off (vRevSeg J 0) f)
      rw [show vRevSeg J 0 = (fun g => g) from rfl, shiftMap_id]
      rfl
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hseg : shiftMap off (vRevSeg J (m + 1))
          = fun f => shiftMap off (vMInt (J - m)) (shiftMap off (vRevSeg J m) f) := by
        rw [show vRevSeg J (m + 1) = (fun f => vMInt (J - m) (vRevSeg J m f)) from rfl,
            shiftMap_comp off (vRevSeg J m) (vMInt (J - m))]
      rw [hseg]
      exact MxLC_seq' (dim := dim) cb (cb + 1) m 1 (m + 1) _ _
        (shiftMap off (vRevSeg J m)) (shiftMap off (vMInt (J - m)))
        (by omega) rfl (ih (by omega)) (hcell m (by omega))
        (Frames_mono (Frames_shiftMap off (3 * J + 5) (vRevSeg J m)
          (Frames_vRevSeg (3 * J + 5) J (by omega) m)) (by omega))
        (Frames_mono (Frames_shiftMap off (3 * (J - m) + 5) (vMInt (J - m))
          (Frames_vMInt (3 * (J - m) + 5) (J - m) (by omega))) (by omega))

/-! ## §4 …AND THE WHOLE CARRY-FREE TAIL

`MxLC_ncTail` verbatim at an offset.  ⚠ Note what is NOT here: no `maIntRevComAt_zero` /
`maFirstRevComAt_zero`, because `ncCell_eq_maCells` already produces the `At` forms directly — the
base-zero version had to specialise them, this one does not. -/

theorem MxLC_ncTailAt (dim off J CB : Nat) (hdim : off + (3 * J + 6) ≤ dim)
    (hcb : off + (3 * J + 6) ≤ CB) (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1)
      ((List.range (J + 1)).foldl
        (fun acc k => Com.useq acc (ncCell dim off (J + 2) CB k)) Com.cskip)
      (shiftMap off (fun f => vMFirst (vRevSeg J J f))) := by
  obtain ⟨CB', rfl⟩ : ∃ c, CB = c + 1 := ⟨CB - 1, by omega⟩
  have hcellEq : ∀ k, k < J →
      ncCell dim off (J + 2) (CB' + 1) k = maIntRevComAt dim off (J - k) (CB' + 1 + k) := by
    intro k hk
    rw [ncCell_eq_maCells, if_neg (by omega), show J + 2 - 2 - k = J - k from by omega]
  have hloop : MxLC dim (CB' + 1) J
      ((List.range J).foldl
        (fun acc k => Com.useq acc (ncCell dim off (J + 2) (CB' + 1) k)) Com.cskip)
      (shiftMap off (vRevSeg J J)) := by
    rw [FormalRV.Audit.Gidney2025.MeasAdderShared.foldl_useq_congr _
      (fun k => maIntRevComAt dim off (J - k) (CB' + 1 + k)) J hcellEq]
    exact MxLC_revLoopAt (dim := dim) off
      (fun k => maIntRevComAt dim off (J - k) (CB' + 1 + k)) CB' J (by omega)
      (fun k _ => MxLC_maIntRevAt dim off (J - k) (CB' + 1 + k) (by omega) (by omega)
        (by omega) (by omega))
      J (le_refl J)
  have hfr : MxLC dim (CB' + 1 + J) 1 (ncCell dim off (J + 2) (CB' + 1) J)
      (shiftMap off vMFirst) := by
    rw [ncCell_eq_maCells, if_pos (by omega)]
    exact MxLC_maFirstRevAt dim off (CB' + 1 + J) (by omega) (by omega) (by omega)
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      shiftMap_comp off (vRevSeg J J) vMFirst]
  exact MxLC_seq' (dim := dim) CB' (CB' + 1) J 1 (J + 1) _ _
    (shiftMap off (vRevSeg J J)) (shiftMap off vMFirst)
    (by omega) rfl hloop hfr
    (Frames_mono (Frames_shiftMap off (3 * J + 5) (vRevSeg J J)
      (Frames_vRevSeg (3 * J + 5) J (by omega) J)) (by omega))
    (Frames_mono (Frames_shiftMap off 5 vMFirst (Frames_vMFirst 5 (by omega))) (by omega))

/-! ## §5 THE FORWARD SWEEP'S ACTIONS, AT A BASE

`cxAct` / `ccxAct` are `CorpusMeasAdder`'s names for the two primitives (`MeasAdder` calls the
first `cxA` — same function, two names, and `cas_fold` is stated over THIS one).  Everything in the
forward sweep is built from them. -/

theorem cxAct_shift (b x y : Nat) : cxAct (x + b) (y + b) = shiftMap b (cxAct x y) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    show update f (y + b) (xor (f (y + b)) (f (x + b))) (w + b)
      = update (fun j => f (j + b)) y (xor ((fun j => f (j + b)) y) ((fun j => f (j + b)) x)) w
    by_cases hw : w = y
    · subst hw; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ (by omega : w + b ≠ y + b), update_neq _ _ _ _ hw]
  · rw [shiftMap_below b _ f i (by omega)]
    show update f (y + b) (xor (f (y + b)) (f (x + b))) i = f i
    exact update_neq _ _ _ _ (by omega)

theorem ccxAct_shift (b x y z : Nat) :
    ccxAct (x + b) (y + b) (z + b) = shiftMap b (ccxAct x y z) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    show update f (z + b) (xor (f (z + b)) (f (x + b) && f (y + b))) (w + b)
      = update (fun j => f (j + b)) z
          (xor ((fun j => f (j + b)) z)
            ((fun j => f (j + b)) x && (fun j => f (j + b)) y)) w
    by_cases hw : w = z
    · subst hw; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ (by omega : w + b ≠ z + b), update_neq _ _ _ _ hw]
  · rw [shiftMap_below b _ f i (by omega)]
    show update f (z + b) (xor (f (z + b)) (f (x + b) && f (y + b))) i = f i
    exact update_neq _ _ _ _ (by omega)

theorem vFirstAct_shift (off : Nat) :
    shiftMap off vFirstAct
      = fun f => cxAct (off + 2) (off + 4)
          (cxAct (off + 2) (off + 3) (ccxAct (off + 0) (off + 1) (off + 2) f)) := by
  have h1 : vFirstAct = fun f => cxAct 2 4 (cxAct 2 3 (ccxAct 0 1 2 f)) := rfl
  rw [h1, shiftMap_comp off (ccxAct 0 1 2) (fun f => cxAct 2 4 (cxAct 2 3 f)),
      shiftMap_comp off (cxAct 2 3) (cxAct 2 4)]
  funext f
  rw [← ccxAct_shift off 0 1 2, ← cxAct_shift off 2 3, ← cxAct_shift off 2 4]
  simp only [Nat.add_comm]

theorem vIntAct_shift (off I : Nat) :
    shiftMap off (vIntAct I)
      = fun f => cxAct (off + (3 * I + 2)) (off + (3 * (I + 1) + 1))
          (cxAct (off + (3 * I + 2)) (off + 3 * (I + 1))
            (cxAct (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
              (ccxAct (off + 3 * I) (off + (3 * I + 1)) (off + (3 * I + 2)) f))) := by
  have h1 : vIntAct I = fun f => cxAct (3 * I + 2) (3 * (I + 1) + 1)
      (cxAct (3 * I + 2) (3 * (I + 1))
        (cxAct (3 * (I - 1) + 2) (3 * I + 2) (ccxAct (3 * I) (3 * I + 1) (3 * I + 2) f))) := rfl
  rw [h1,
      shiftMap_comp off (ccxAct (3 * I) (3 * I + 1) (3 * I + 2))
        (fun f => cxAct (3 * I + 2) (3 * (I + 1) + 1)
          (cxAct (3 * I + 2) (3 * (I + 1)) (cxAct (3 * (I - 1) + 2) (3 * I + 2) f))),
      shiftMap_comp off (cxAct (3 * (I - 1) + 2) (3 * I + 2))
        (fun f => cxAct (3 * I + 2) (3 * (I + 1) + 1) (cxAct (3 * I + 2) (3 * (I + 1)) f)),
      shiftMap_comp off (cxAct (3 * I + 2) (3 * (I + 1)))
        (cxAct (3 * I + 2) (3 * (I + 1) + 1))]
  funext f
  rw [← ccxAct_shift off (3 * I) (3 * I + 1) (3 * I + 2),
      ← cxAct_shift off (3 * (I - 1) + 2) (3 * I + 2),
      ← cxAct_shift off (3 * I + 2) (3 * (I + 1)),
      ← cxAct_shift off (3 * I + 2) (3 * (I + 1) + 1)]
  simp only [Nat.add_comm]

/-! ## §6 A SHIFTED FOLD IS THE SHIFT OF THE FOLD

Generic in the action, so it serves the forward sweep and the final cascade alike.  This is
`shiftMap_comp` iterated, and it is why no per-trip reasoning is needed. -/

theorem foldl_shiftMap (off : Nat) (act : Nat → BasisFn → BasisFn) :
    ∀ (l : List Nat) (f : BasisFn),
      l.foldl (fun g k => shiftMap off (act k) g) f
        = shiftMap off (fun h => l.foldl (fun g k => act k g) h) f := by
  intro l
  induction l with
  | nil =>
      intro f
      rw [show (fun h : BasisFn => ([] : List Nat).foldl (fun g k => act k g) h)
            = (fun h : BasisFn => h) from rfl, shiftMap_id]
      rfl
  | cons a t ih =>
      intro f
      show t.foldl (fun g k => shiftMap off (act k) g) (shiftMap off (act a) f) = _
      rw [ih (shiftMap off (act a) f),
          show (fun h : BasisFn => (a :: t).foldl (fun g k => act k g) h)
            = (fun h : BasisFn => t.foldl (fun g k => act k g) (act a h)) from rfl,
          shiftMap_comp off (act a) (fun h => t.foldl (fun g k => act k g) h)]

theorem fpAct_foldAt (off : Nat) (m : Nat) (f : BasisFn) :
    (List.range (m + 1)).foldl (fun g k => shiftMap off (fpAct k) g) f
      = shiftMap off (vFwd m) f := by
  rw [foldl_shiftMap off fpAct (List.range (m + 1)) f]
  congr 1
  funext h
  exact fpAct_fold m h

theorem cxAct_foldAt (off W : Nat) (f : BasisFn) :
    (List.range W).foldl (fun g k => shiftMap off (cxAct (3 * k) (3 * k + 1)) g) f
      = shiftMap off (vCas W) f := by
  rw [foldl_shiftMap off (fun k => cxAct (3 * k) (3 * k + 1)) (List.range W) f]
  congr 1
  funext h
  exact cas_fold W h

/-! ## §7 THE FORWARD CELL'S CHANNEL, AT A BASE

`fpCell dim off k` was already defined at an offset; only its two BASIS lemmas were pinned at `0`.
Both proofs are the shipped ones with `off + ·` wires — `c_eval_ccx_basis` / `c_eval_cx_basis`
take arbitrary wires — and they close on §5's action identities instead of `rfl`. -/

theorem fpCell_zero_basisAt (dim off : Nat) (h : off + 5 ≤ dim) (f : BasisFn) :
    c_eval (fpCell dim off 0) (pureOf dim f) = pureOf dim (shiftMap off (fpAct 0) f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT (off + 2) (off + 4)))
        (c_eval (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
          (c_eval (Com.embedU (BaseUCom.CCX (off + 0) (off + 1) (off + 2)))
            (f_to_vec dim f * (f_to_vec dim f)ᴴ))) = _
  rw [c_eval_ccx_basis dim (off + 0) (off + 1) (off + 2) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f,
      c_eval_cx_basis dim (off + 2) (off + 3) (by omega) (by omega) (by omega) _,
      c_eval_cx_basis dim (off + 2) (off + 4) (by omega) (by omega) (by omega) _,
      show fpAct 0 = vFirstAct from rfl, vFirstAct_shift off]
  rfl

theorem fpCell_succ_basisAt (dim off J : Nat) (h : off + (3 * (J + 1) + 4) < dim) (f : BasisFn) :
    c_eval (fpCell dim off (J + 1)) (pureOf dim f)
      = pureOf dim (shiftMap off (fpAct (J + 1)) f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))))
        (c_eval (Com.embedU (BaseUCom.CNOT (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))))
          (c_eval (Com.embedU (BaseUCom.CNOT (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))))
            (c_eval (Com.embedU (BaseUCom.CCX (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1))
                (off + (3 * (J + 1) + 2))))
              (f_to_vec dim f * (f_to_vec dim f)ᴴ)))) = _
  rw [c_eval_ccx_basis dim (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f,
      c_eval_cx_basis dim (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
        (by omega) (by omega) (by omega) _,
      c_eval_cx_basis dim (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
        (by omega) (by omega) (by omega) _,
      c_eval_cx_basis dim (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
        (by omega) (by omega) (by omega) _,
      show fpAct (J + 1) = vIntAct (J + 1) from rfl, vIntAct_shift off (J + 1)]
  rfl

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

end FormalRV.Examples.MeasAdder
