import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecGates

/-!
# Decoded lookup: `decQROMWrite`, one table row per flag

This module treats `decQROMWrite`, which XORs each table row into the position wires under its flag.
It defines the parsed write cell `wrCell`, proves that one table row lowers to GE2021's leaf cells
under its flag (`wrRow_lower`) and that the parsed call lowers to `wrCom` (`wr_lower`), and shows
that the lowered write acts as the fold of its rows' word maps `wrStep` (`wr_pairAction`). On the
states it proves `wr_state`: after the levels, the write leaves the address's entry under the
control.
-/

set_option autoImplicit false

/-! ## `decQROMWrite`: the table, one row per flag

Row `l` of the table is XORed into the position wires under flag `l`: one CNOT per set bit of
the entry, the same cell as GE2021's table leaf with the flag as its control. After the levels
only the address's flag can be set, so the rows write the address's entry under the lookup's
control and nothing else. This module lowers the parsed call, gives the loop its word map, and
follows the lookup's states through it. -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt eval_idx toBaseCom_CX)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (leafCell leaf_pairAction bitN_mul_bit)
open Matrix

/-! ### The lowering -/

/-- the write's cell, as parsed: bit `W - 1 - j` of table row `l`, onto its position wire -/
def wrCell (W fB pb ps sl ss base tOff : Nat) : Circ :=
  Circ.ite
    (GPred.testBit (.idx "T" (((GExpr.lit tOff).add (.lit base)).add (.var "l")))
      (((GExpr.lit W).sub (.lit 1)).sub (.var "j")))
    (Circ.CX ((GExpr.lit fB).add (.var "l"))
      (((GExpr.lit pb).add
          ((GExpr.lit ss).mul ((((GExpr.lit W).sub (.lit 1)).sub (.var "j")).div (.lit sl)))).add
        ((GExpr.lit ps).mul ((((GExpr.lit W).sub (.lit 1)).sub (.var "j")).mod (.lit sl)))))
    Circ.skip

theorem wrCell_elab (W fB pb ps sl ss base tOff : Nat) (env : VarEnv) (aenv : ArrEnv)
    (f l k t : Nat) (ht : arrAt aenv "T" (tOff + base + l) = t) :
    elabAt cxGadgets aenv (f + 2) (("j", 0 + k) :: ("l", 0 + l) :: env)
        (wrCell W fB pb ps sl ss base tOff) =
      if t.testBit (W - 1 - k) then
        Circ.CX (.lit (fB + l)) (.lit (posWireN pb ps sl ss (W - 1 - k)))
      else Circ.skip := by
  have hbit : GExpr.eval (("j", 0 + k) :: ("l", 0 + l) :: env) aenv
      (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j")) = W - 1 - k := by
    show W - 1 - (0 + k) = W - 1 - k
    omega
  have hrow : GExpr.eval (("j", 0 + k) :: ("l", 0 + l) :: env) aenv
      (GExpr.idx "T" (((GExpr.lit tOff).add (GExpr.lit base)).add (GExpr.var "l"))) = t := by
    rw [eval_idx]
    show arrAt aenv "T" (tOff + base + (0 + l)) = t
    rw [Nat.zero_add]; exact ht
  have hp : GPred.eval (("j", 0 + k) :: ("l", 0 + l) :: env) aenv
      (GPred.testBit (.idx "T" (((GExpr.lit tOff).add (.lit base)).add (.var "l")))
        (((GExpr.lit W).sub (.lit 1)).sub (.var "j"))) = t.testBit (W - 1 - k) := by
    show Nat.testBit (GExpr.eval (("j", 0 + k) :: ("l", 0 + l) :: env) aenv
      (GExpr.idx "T" (((GExpr.lit tOff).add (GExpr.lit base)).add (GExpr.var "l"))))
      (GExpr.eval (("j", 0 + k) :: ("l", 0 + l) :: env) aenv
        (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j"))) = _
    rw [hrow, hbit]
  cases hb : t.testBit (W - 1 - k)
  · rw [wrCell, FormalRV.QParam.elab_ite_false _ _ _ _ (hp.trans hb), FormalRV.QParam.elab_skip]
    rfl
  · rw [wrCell, FormalRV.QParam.elab_ite_true _ _ _ _ (hp.trans hb), FormalRV.QParam.elab_CX]
    show Circ.CX (GExpr.lit (fB + (0 + l)))
        (GExpr.lit ((pb + ss * ((W - 1 - (0 + k)) / sl)) + ps * ((W - 1 - (0 + k)) % sl))) =
      Circ.CX (GExpr.lit (fB + l)) (GExpr.lit (posWireN pb ps sl ss (W - 1 - k)))
    rw [Nat.zero_add, Nat.zero_add]
    rfl

/-- one table row lowers to GE2021's leaf cells under flag `l` -/
theorem wrRow_lower (dim W fB pb ps sl ss base tOff f : Nat) (env venv : VarEnv)
    (aenv : ArrEnv) (l t : Nat) (ht : arrAt aenv "T" (tOff + base + l) = t) :
    (elabAt cxGadgets aenv (f + 3) (("l", 0 + l) :: env)
      (Circ.forRange "j" (.lit 0) (.lit W)
        (wrCell W fB pb ps sl ss base tOff))).toBaseCom aenv dim venv 0 =
      some ((List.range W).foldl
        (fun acc k ↦ Com.useq acc (leafCell dim W pb ps sl ss (fB + l) t k)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  show (unrollAsc (fun k ↦ elabAt cxGadgets aenv (f + 2) (("j", 0 + k) :: ("l", 0 + l) :: env)
    (wrCell W fB pb ps sl ss base tOff)) (W - 0)).toBaseCom aenv dim venv 0 = _
  rw [Nat.sub_zero, FormalRV.QParam.unrollAsc_congr W
    (fun k _ ↦ wrCell_elab W fB pb ps sl ss base tOff env aenv f l k t ht)]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun k ↦ by
    unfold leafCell
    cases hb : t.testBit (W - 1 - k)
    · rfl
    · exact toBaseCom_CX aenv dim venv _ _) W

/-- the lowered write: every row's cells, row after row -/
noncomputable def wrCom (dim W fB pb ps sl ss base tOff d : Nat) (T : Nat → Nat) : BaseCom dim :=
  (List.range (2 ^ d)).foldl (fun acc l ↦ Com.useq acc
    ((List.range W).foldl (fun acc k ↦ Com.useq acc
      (leafCell dim W pb ps sl ss (fB + l) (T (tOff + base + l)) k)) Com.cskip)) Com.cskip

/-- the parsed `decQROMWrite` call lowers to `wrCom` -/
theorem wr_lower (dim d W fB pb ps sl ss base tOff F : Nat) (T : Nat → Nat) (aenv : ArrEnv)
    (hT : ∀ n, arrAt aenv "T" n = T n) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (F + 5) env
        (Circ.call "decQROMWrite" [GExpr.lit d, GExpr.lit W, GExpr.lit fB, GExpr.lit pb,
          GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit base, GExpr.lit tOff]
          MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (wrCom dim W fB pb ps sl ss base tOff d T) := by
  have hel : elabAt cxGadgets aenv (F + 5) env
      (Circ.call "decQROMWrite" [GExpr.lit d, GExpr.lit W, GExpr.lit fB, GExpr.lit pb,
        GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit base, GExpr.lit tOff]
        MapExpr.idM) =
      unrollAsc (fun l ↦ elabAt cxGadgets aenv (F + 3) (("l", 0 + l) :: env)
        (Circ.forRange "j" (.lit 0) (.lit W) (wrCell W fB pb ps sl ss base tOff)))
        (2 ^ d - 0) := rfl
  rw [hel, Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _
    (fun l ↦ wrRow_lower dim W fB pb ps sl ss base tOff F env venv aenv l _ (hT _)) (2 ^ d)

/-! ### The word map -/

/-- one table row: the row's entry XORed into the positions under its flag -/
def wrStep (W fB pb ps sl ss base tOff : Nat) (T : Nat → Nat) (l x : Nat) : Nat :=
  posXorN pb ps sl ss x (bitN x (fB + l) * T (tOff + base + l)) W

/-- the lowered write acts as the fold of its rows' word maps -/
theorem wr_pairAction {dim d W fB pb ps sl ss base tOff : Nat} {T : Nat → Nat}
    (hinj : PosInj pb ps sl ss W)
    (hfl : ∀ m, m < W → ∀ l, l < 2 ^ d → posWireN pb ps sl ss m ≠ fB + l)
    (hfd : fB + 2 ^ d ≤ dim) (hpd : ∀ m, m < W → posWireN pb ps sl ss m < dim) :
    PairAction (wrCom dim W fB pb ps sl ss base tOff d T) id
      (fun z ↦ word dim (foldWord (wrStep W fB pb ps sl ss base tOff T) (2 ^ d) z)) := by
  unfold wrCom
  exact PairAction.range _ (wrStep W fB pb ps sl ss base tOff T) (2 ^ d)
    (fun l hl ↦ leaf_pairAction (dim := dim) (t := T (tOff + base + l)) hinj
      (fun m hm ↦ hfl m hm l hl) (by omega) hpd)
    (fun l z _ hz ↦ posXorN_lt hz hpd)

/-! ### On the states -/

/-- the entry written after `n` rows: the address's row, once passed -/
def wrPv (ab ctl d base tOff : Nat) (T : Nat → Nat) (n z : Nat) : Nat :=
  if getRegN z ab d < n then bitN z ctl * T (tOff + base + getRegN z ab d) else 0

section States

variable {dim W pb ps sl ss d ab fB ctl cb : Nat}

/-- row `n` on the state after `n` rows -/
theorem wrStep_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (base tOff : Nat)
    (T : Nat → Nat) (cv z : Nat) {n : Nat} (hn : n < 2 ^ d) :
    wrStep W fB pb ps sl ss base tOff T n
        (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv (wrPv ab ctl d base tOff T n z) z) =
      dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv (wrPv ab ctl d base tOff T (n + 1) z) z := by
  have hpsd := Nat.pow_succ 2 d
  have hS : (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv
      (wrPv ab ctl d base tOff T n z) z).testBit (fB + n) =
      (z.testBit ctl && decide (getRegN z ab d = n)) := by
    rw [dqSt_flag G _ _ _ _ hn]
    exact testBit_fwN d _ hn
  refine eq_dqSt G (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun m hm ↦ ?_) (fun q hq hpos ↦ ?_)
  · unfold wrStep
    rw [testBit_posXorN_off _ _ _ _ _ _ W _ (fun m hm he ↦ G.hfl m hm i (by omega) he.symm),
      dqSt_flag G _ _ _ _ hi]
  · unfold wrStep
    rw [testBit_posXorN_off _ _ _ _ _ _ W _
        (fun m hm he ↦ G.hfl m hm (2 ^ d + p) (by omega) (by omega)),
      dqSt_copy G _ _ _ _ hp]
  · unfold wrStep
    rw [testBit_posXorN_at _ _ _ _ _ _ W m G.hinj hm, dqSt_pos G _ _ _ _ hm, bitN_mul_bit, hS]
    unfold wrPv
    by_cases he : getRegN z ab d = n
    · rw [ite_eq_right (show ¬ getRegN z ab d < n by omega),
        ite_eq_left (show getRegN z ab d < n + 1 by omega), decide_eq_true he, Bool.and_true,
        Nat.zero_testBit, Bool.xor_false, he, bitN_mul_bit]
    · rw [decide_eq_false he, Bool.and_false, Bool.and_false, Bool.xor_false]
      by_cases hlt : getRegN z ab d < n
      · rw [ite_eq_left hlt, ite_eq_left (show getRegN z ab d < n + 1 by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬ getRegN z ab d < n + 1 by omega)]
  · unfold wrStep
    rw [testBit_posXorN_off _ _ _ _ _ _ W q hpos, dqSt_other _ _ _ _ hq hpos]

/-- **the write, on the state after the levels**: the address's entry under the control -/
theorem wr_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (base tOff : Nat)
    (T : Nat → Nat) (cv z : Nat) :
    foldWord (wrStep W fB pb ps sl ss base tOff T) (2 ^ d)
        (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv 0 z) =
      dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv
        (bitN z ctl * T (tOff + base + getRegN z ab d)) z := by
  have key : ∀ n, n ≤ 2 ^ d →
      foldWord (wrStep W fB pb ps sl ss base tOff T) n
          (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv 0 z) =
        dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) cv (wrPv ab ctl d base tOff T n z) z := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : wrPv ab ctl d base tOff T 0 z = 0 := by
        unfold wrPv; rw [ite_eq_right (Nat.not_lt_zero _)]
      rw [h0]
      rfl
    | succ n ih =>
      intro hn
      rw [foldWord_succ, ih (by omega), wrStep_state G base tOff T cv z (by omega)]
  have hfin : wrPv ab ctl d base tOff T (2 ^ d) z =
      bitN z ctl * T (tOff + base + getRegN z ab d) := by
    unfold wrPv; rw [ite_eq_left (getRegN_lt z ab d)]
  rw [key (2 ^ d) le_rfl, hfin]

end States

#verify_clean wr_lower
#verify_clean wr_pairAction
#verify_clean wr_state

end FormalRV.Audit.CainXu2026.CxDQ
