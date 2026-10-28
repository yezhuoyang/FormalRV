import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecUnlevel

/-!
# Decoded lookup: the lowered command `dqCom`

This module lowers the parsed calls of Cain–Xu's decoded lookup. It gives the copy trees as ground circuits
(`cpRoundC`, `cpFirstC`) and proves that the parsed `decQROMCopies` and `decQROMCopiesInv` calls lower to
the copy tree and its inverse (`cp_lower`, `cpInv_lower`). It defines the whole lookup's lowered command
`dqCom` and proves `dq_lower`: the parsed `decodedQROMSegCoh` call lowers to `dqCom` at fuel 17 or more.
`DecodedQromRow` builds on it.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## `decodedQROMSegCoh`: the lowered command

The parsed call, elaborated at fuel 17 or more, lowers to `dqCom`: the control's CNOT, the copy
tree, the levels, the table rows, the un-levels with their measured cells, the copy tree undone
and the control's CNOT again. The copy trees are lowered here; the level, the write and the
un-level by their own modules. -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_CX)

/-! ### The copy trees -/

/-- doubling round `r`, as a ground circuit -/
def cpRoundC (d cB r : Nat) : Circ :=
  unrollAsc (fun j ↦ unrollAsc (fun i ↦
    Circ.CX (GExpr.lit (cB + 2 ^ (r + 1 + j) - 1 + i))
      (GExpr.lit (cB + 2 ^ (r + 1 + j) - 1 + 2 ^ r + i))) (2 ^ r)) (d - 1 - r)

theorem cpRoundC_lower (dim d cB r : Nat) (aenv : ArrEnv) (venv : VarEnv) :
    (cpRoundC d cB r).toBaseCom aenv dim venv 0 = some (gateCom dim (cpRound d cB r)) :=
  toBaseCom_unrollAsc_gate aenv venv 0 _ (fun j ↦ cpDbl cB r (r + 1 + j)) (fun j ↦
    toBaseCom_unrollAsc_gate aenv venv 0 _
      (fun i ↦ Gate.CX (cB + 2 ^ (r + 1 + j) - 1 + i) (cB + 2 ^ (r + 1 + j) - 1 + 2 ^ r + i))
      (fun i ↦ toBaseCom_CX aenv dim venv _ _) (2 ^ r)) (d - 1 - r)

/-- the first copies, as a ground circuit -/
def cpFirstC (d ab cB : Nat) : Circ :=
  unrollAsc (fun j ↦ Circ.CX (GExpr.lit (ab + j)) (GExpr.lit (cB + 2 ^ j - 1))) d

theorem cpFirstC_lower (dim d ab cB : Nat) (aenv : ArrEnv) (venv : VarEnv) :
    (cpFirstC d ab cB).toBaseCom aenv dim venv 0 = some (gateCom dim (cpFirst d ab cB)) :=
  toBaseCom_unrollAsc_gate aenv venv 0 _ (fun j ↦ Gate.CX (ab + j) (cB + 2 ^ j - 1))
    (fun j ↦ toBaseCom_CX aenv dim venv _ _) d

/-- the parsed `decQROMCopies` call lowers to the copy tree -/
theorem cp_lower (dim d ab cB F : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (F + 6) env
        (Circ.call "decQROMCopies" [GExpr.lit d, GExpr.lit ab, GExpr.lit cB]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some (gateCom dim (cpGate d ab cB)) := by
  have hel : elabAt cxGadgets aenv (F + 6) env
      (Circ.call "decQROMCopies" [GExpr.lit d, GExpr.lit ab, GExpr.lit cB] MapExpr.idM) =
      Circ.seq
        (unrollAsc (fun j ↦ Circ.CX (GExpr.lit (ab + (0 + j)))
          (GExpr.lit (cB + 2 ^ (0 + j) - 1))) (d - 0))
        (unrollAsc (fun k ↦ unrollAsc (fun j ↦ unrollAsc (fun i ↦
          Circ.CX (GExpr.lit (cB + 2 ^ (0 + k + 1 + (0 + j)) - 1 + (0 + i)))
            (GExpr.lit (cB + 2 ^ (0 + k + 1 + (0 + j)) - 1 + 2 ^ (0 + k) + (0 + i))))
          (2 ^ (0 + k) - 0)) (d - 1 - (0 + k) - 0)) (d - 1 - 0)) := rfl
  rw [hel]
  simp only [Nat.zero_add, Nat.sub_zero]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (cpFirstC_lower dim d ab cB aenv venv)
    (toBaseCom_unrollAsc_gate aenv venv 0 _ (cpRound d cB)
      (fun k ↦ cpRoundC_lower dim d cB k aenv venv) (d - 1))

/-- the parsed `decQROMCopiesInv` call lowers to the copy tree undone -/
theorem cpInv_lower (dim d ab cB F : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (F + 6) env
        (Circ.call "decQROMCopiesInv" [GExpr.lit d, GExpr.lit ab, GExpr.lit cB]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some (gateCom dim (cpInvGate d ab cB)) := by
  have hel : elabAt cxGadgets aenv (F + 6) env
      (Circ.call "decQROMCopiesInv" [GExpr.lit d, GExpr.lit ab, GExpr.lit cB] MapExpr.idM) =
      Circ.seq
        (unrollAsc (fun t ↦ unrollAsc (fun j ↦ unrollAsc (fun i ↦
          Circ.CX (GExpr.lit (cB + 2 ^ (d - 1 - (0 + t) + (0 + j)) - 1 + (0 + i)))
            (GExpr.lit (cB + 2 ^ (d - 1 - (0 + t) + (0 + j)) - 1 + 2 ^ (d - 2 - (0 + t)) +
              (0 + i))))
          (2 ^ (d - 2 - (0 + t)) - 0)) (0 + t + 1 - 0)) (d - 1 - 0))
        (unrollAsc (fun j ↦ Circ.CX (GExpr.lit (ab + (0 + j)))
          (GExpr.lit (cB + 2 ^ (0 + j) - 1))) (d - 0)) := rfl
  rw [hel]
  simp only [Nat.zero_add, Nat.sub_zero]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ (cpFirstC_lower dim d ab cB aenv venv)
  rw [FormalRV.QParam.unrollAsc_congr (d - 1) (h := fun t ↦ cpRoundC d cB (d - 2 - t)) ?_]
  · exact toBaseCom_unrollAsc_gate aenv venv 0 _ (fun t ↦ cpRound d cB (d - 2 - t))
      (fun t ↦ cpRoundC_lower dim d cB (d - 2 - t) aenv venv) (d - 1)
  · intro t ht
    beta_reduce
    unfold cpRoundC
    rw [show d - 1 - t = d - 2 - t + 1 by omega, show t + 1 = d - 1 - (d - 2 - t) by omega]

/-! ### The whole lookup -/

/-- the lowered lookup -/
noncomputable def dqCom (dim W pb ps sl ss ab fB ctl base tOff cb d : Nat) (T : Nat → Nat) :
    BaseCom dim :=
  Com.useq (gateCom dim (Gate.CX ctl fB))
    (Com.useq (gateCom dim (cpGate d ab (fB + 2 ^ d)))
      (Com.useq (gateCom dim (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d))
        (Com.useq (wrCom dim W fB pb ps sl ss base tOff d T)
          (Com.useq ((List.range d).foldl (fun acc t ↦ Com.useq acc
              (ulCom dim (d - 1 - t) fB (fB + 2 ^ d) (cb + (2 ^ t - 1) * 2 ^ (d - t)))) Com.cskip)
            (Com.useq (gateCom dim (cpInvGate d ab (fB + 2 ^ d)))
              (gateCom dim (Gate.CX ctl fB)))))))

/-- **the parsed `decodedQROMSegCoh` call lowers to `dqCom`**, at fuel 17 or more -/
theorem dq_lower (f dim d W ab fB pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n) (eenv venv : VarEnv) :
    (elabAt cxGadgets aenv (f + 17) eenv
        (Circ.call "decodedQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit fB, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (dqCom dim W pb ps sl ss ab fB ctl base tOff cb d T) := by
  have hel : elabAt cxGadgets aenv (f + 17) eenv
      (Circ.call "decodedQROMSegCoh"
        [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit fB, GExpr.lit pb, GExpr.lit ps,
          GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
          GExpr.lit cb] MapExpr.idM) =
      Circ.seq (Circ.CX (GExpr.lit ctl) (GExpr.lit fB))
        (Circ.seq (elabAt cxGadgets aenv (f + 14) eenv
            (Circ.call "decQROMCopies" [GExpr.lit d, GExpr.lit ab, GExpr.lit (fB + 2 ^ d)]
              MapExpr.idM))
          (Circ.seq (unrollAsc (fun k ↦ elabAt cxGadgets aenv (f + 12) (("j", 0 + k) :: eenv)
              (Circ.call "decQROMLevel" [GExpr.lit (0 + k), GExpr.lit fB,
                GExpr.lit (fB + 2 ^ d)] MapExpr.idM)) (d - 0))
            (Circ.seq (elabAt cxGadgets aenv (f + 12) eenv
                (Circ.call "decQROMWrite" [GExpr.lit d, GExpr.lit W, GExpr.lit fB,
                  GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit base,
                  GExpr.lit tOff] MapExpr.idM))
              (Circ.seq (unrollAsc (fun k ↦ elabAt cxGadgets aenv (f + 10)
                  (("t", 0 + k) :: eenv)
                  (Circ.call "decQROMUnlevel" [GExpr.lit (d - 1 - (0 + k)), GExpr.lit fB,
                    GExpr.lit (fB + 2 ^ d),
                    GExpr.lit (cb + (2 ^ (0 + k) - 1) * 2 ^ (d - (0 + k)))] MapExpr.idM))
                  (d - 0))
                (Circ.seq (elabAt cxGadgets aenv (f + 10) eenv
                    (Circ.call "decQROMCopiesInv" [GExpr.lit d, GExpr.lit ab,
                      GExpr.lit (fB + 2 ^ d)] MapExpr.idM))
                  (Circ.CX (GExpr.lit ctl) (GExpr.lit fB))))))) := rfl
  rw [hel]
  have l2 := cp_lower dim d ab (fB + 2 ^ d) (f + 8) aenv eenv venv
  have l4 := wr_lower dim d W fB pb ps sl ss base tOff (f + 7) T aenv hT eenv venv
  have l6 := cpInv_lower dim d ab (fB + 2 ^ d) (f + 4) aenv eenv venv
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_CX aenv dim venv _ _) ?_
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ l2 ?_
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · rw [Nat.sub_zero]
    exact toBaseCom_unrollAsc_gate aenv venv 0 _ (fun j ↦ lvGate j fB (fB + 2 ^ d)) (fun k ↦ by
      rw [Nat.zero_add]
      exact lv_lower dim k fB (fB + 2 ^ d) (f + 8) aenv _ venv) d
  · refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ l4 ?_
    refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
      (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ l6 (toBaseCom_CX aenv dim venv _ _))
    rw [Nat.sub_zero]
    exact toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun k ↦ by
      simp only [Nat.zero_add]
      exact ul_lower dim (d - 1 - k) fB (fB + 2 ^ d) (cb + (2 ^ k - 1) * 2 ^ (d - k)) f aenv _
        venv) d

#verify_clean cp_lower
#verify_clean cpInv_lower
#verify_clean dq_lower

end FormalRV.Audit.CainXu2026.CxDQ
