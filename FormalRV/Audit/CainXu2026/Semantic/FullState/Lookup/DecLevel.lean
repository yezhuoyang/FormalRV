import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecWords
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MajChain

/-!
# Decoded lookup: `decQROMLevel` and its parsed row

This module proves the parsed row of `decQROMLevel`, one level of Cain–Xu's decoded lookup, which
moves the flags up by `2^j` places when the copied address bit is set. It defines the level's input
and output words (`lvPreN`, `lvQN`), its two gate loops `lvGate` and their word `lvWN`, and the
geometry `LVGeom` read from the parsed `requires`. It proves the loops' word and pair action
(`lv_word`, `lv_bits`, `lv_pairAction`), the lowering `lv_lower`, the parsed row's binders,
assertions and values, the `requires` in both directions (`lv_geom`, `lv_req`), and the row:
`lv_blockG` at GE2021's table and `lv_parsedCall`, the parsed call and its row.
-/

set_option autoImplicit false

/-! ## `decQROMLevel`: one level of the decoded lookup

Level `j` reads the level's `2^j` copies of address bit `j` (all equal, at `cBase + 2^j - 1`) and
doubles the flag register: `2^j` Toffolis put `flag_i ∧ bit` into the upper half, `2^j` CNOTs
clear it from the lower half. The `2^j` flags move up by `2^j` places when the bit is set and stay
when it is not. This module lowers the parsed call to the two gate loops, proves the word identity
they implement, and gives the gadget its full-state row. -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs new_setReg_lookup new_getReg_lookup
  new_bit_lookup)
open FormalRV.Audit.CainXu2026.CxFullLeaves (cxWN_at cxWN_off ccxWN_at ccxWN_off)
open FormalRV.Audit.CainXu2026.CxFixup (pfDefs pf_agree pf_closed)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)
open Matrix

qparmspec_def sLVx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "decQROMLevel"

/-! ### The words -/

/-- the level's input: the upper flag half clear, the level's copies all equal to their first -/
def lvPreN (j fB cB z : Nat) : Nat :=
  setRegN (setRegN z (fB + 2 ^ j) (2 ^ j) 0) (cB + 2 ^ j - 1) (2 ^ j)
    (bitN z (cB + 2 ^ j - 1) * (2 ^ 2 ^ j - 1))

/-- the level's output: the flags moved up by `2^j` places when the copied bit is set -/
def lvQN (j fB cB z : Nat) : Nat :=
  setRegN (setRegN z fB (2 ^ (j + 1))
      (getRegN z fB (2 ^ j) * 2 ^ (2 ^ j * bitN z (cB + 2 ^ j - 1))))
    (cB + 2 ^ j - 1) (2 ^ j) (bitN z (cB + 2 ^ j - 1) * (2 ^ 2 ^ j - 1))

/-- the level's two gate loops -/
def lvGate (j fB cB : Nat) : Gate :=
  .seq (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j))
    (cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j))

/-- the word the two loops compute -/
def lvWN (j fB cB z : Nat) : Nat :=
  cxWN (2 ^ j) (ccxWN (2 ^ j) z fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1) (fB + 2 ^ j) 1 fB 1

/-- the parsed `requires`, as numbers -/
structure LVGeom (dim j fB cB : Nat) : Prop where
  hsep : fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB
  hf : fB + 2 ^ (j + 1) ≤ dim
  hc : cB + 2 ^ (j + 1) - 1 ≤ dim

/-- the two loops move the flags as the row says -/
theorem lv_word {j fB cB : Nat}
    (hsep : fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB) (z : Nat) :
    lvWN j fB cB (lvPreN j fB cB z) = lvQN j fB cB z := by
  have hm0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  apply Nat.eq_of_testBit_eq
  intro q
  unfold lvWN lvPreN lvQN
  by_cases hA : fB ≤ q ∧ q < fB + 2 ^ j
  · -- a lower flag
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ^ j ∧ q = fB + 1 * k := ⟨q - fB, by omega, by omega⟩
    rw [cxWN_at (by decide) hk, ccxWN_off (by decide) (fun k' _ ↦ by omega),
      ccxWN_at (by decide) hk]
    simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
      testBit_bitMask, Bool.false_xor]
    rw [show cB + 2 ^ j - 1 + 1 * k - (cB + 2 ^ j - 1) = k by omega,
      show fB + 1 * k - fB = k by omega, decide_eq_true hk, Bool.and_true]
    by_cases hb : z.testBit (cB + 2 ^ j - 1)
    · have hbn : bitN z (cB + 2 ^ j - 1) = 1 := by unfold bitN; rw [ite_eq_left hb]
      rw [hbn, Nat.mul_one, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, hb,
        decide_eq_false (by omega : ¬(k ≥ 2 ^ j))]
      simp
    · have hbn : bitN z (cB + 2 ^ j - 1) = 0 := by unfold bitN; rw [ite_eq_right hb]
      rw [hbn, Nat.mul_zero, pow_zero, Nat.mul_one, testBit_getRegN, decide_eq_true hk]
      simp [hb]
  · by_cases hB : fB + 2 ^ j ≤ q ∧ q < fB + 2 ^ (j + 1)
    · -- an upper flag
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ^ j ∧ q = fB + 2 ^ j + 1 * k :=
        ⟨q - (fB + 2 ^ j), by omega, by omega⟩
      rw [cxWN_off (by decide) (fun k' _ ↦ by omega), ccxWN_at (by decide) hk]
      simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_bitMask, Bool.false_xor]
      rw [show cB + 2 ^ j - 1 + 1 * k - (cB + 2 ^ j - 1) = k by omega,
        show fB + 2 ^ j + 1 * k - fB = 2 ^ j + k by omega, decide_eq_true hk, Bool.and_true]
      by_cases hb : z.testBit (cB + 2 ^ j - 1)
      · have hbn : bitN z (cB + 2 ^ j - 1) = 1 := by unfold bitN; rw [ite_eq_left hb]
        rw [hbn, Nat.mul_one, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, hb,
          decide_eq_true (by omega : 2 ^ j + k ≥ 2 ^ j), Nat.add_sub_cancel_left,
          testBit_getRegN, decide_eq_true hk]
        simp
      · have hbn : bitN z (cB + 2 ^ j - 1) = 0 := by unfold bitN; rw [ite_eq_right hb]
        rw [hbn, Nat.mul_zero, pow_zero, Nat.mul_one, testBit_getRegN,
          decide_eq_false (by omega : ¬(2 ^ j + k < 2 ^ j))]
        simp [hb]
    · -- a copy, or a wire outside the level
      rw [cxWN_off (by decide) (fun k' _ ↦ by omega), ccxWN_off (by decide) (fun k' _ ↦ by omega)]
      by_cases hC : cB + 2 ^ j - 1 ≤ q ∧ q < cB + 2 ^ j - 1 + 2 ^ j
      · simp (disch := omega) only [testBit_setRegN_in]
      · simp (disch := omega) only [testBit_setRegN_out]

/-- the loops' word, bit by bit as the gate computes it -/
theorem lv_bits {j fB cB : Nat}
    (hsep : fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB) (z q : Nat) :
    (lvWN j fB cB z).testBit q = Gate.applyNat (lvGate j fB cB) (Nat.testBit z) q := by
  have hm0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  show (cxWN (2 ^ j) _ (fB + 2 ^ j) 1 fB 1).testBit q =
    Gate.applyNat (cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j))
      (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) (Nat.testBit z)) q
  rw [cxWN_bits _ _ _ _ _ _ (by decide) (fun i hi k hk ↦ by omega) q]
  congr 1
  funext q'
  exact ccxWN_bits _ _ _ _ _ _ _ _ (by decide) (fun i hi k hk ↦ by omega)
    (fun i hi k hk ↦ by omega) q'

theorem lv_wellTyped {dim j fB cB : Nat} (G : LVGeom dim j fB cB) :
    Gate.WellTyped dim (lvGate j fB cB) := by
  have ⟨hsep, hf, hc⟩ := G
  have hm0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  exact ⟨ccxLevel_wellTyped dim _ _ _ _ _ _ (by omega) _
      (fun k hk ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩),
    cxLevel_wellTyped dim _ _ _ _ (by omega) _ (fun k hk ↦ ⟨by omega, by omega, by omega⟩)⟩

/-- the level's pair action on the row's input words -/
theorem lv_pairAction {dim j fB cB : Nat} (G : LVGeom dim j fB cB) :
    PairAction (gateCom dim (lvGate j fB cB)) (lvPreN j fB cB)
      (fun z ↦ word dim (lvQN j fB cB z)) := by
  have hm0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have base := gate_pairAction dim (lvGate j fB cB) (lv_wellTyped G) (lvWN j fB cB)
    (fun z q _ ↦ (lv_bits G.hsep z q).symm)
  refine (base.pre (lvPreN j fB cB) (fun z hz ↦ ?_)).congr (fun z _ ↦ by rw [lv_word G.hsep z])
  have := G.hf
  have := G.hc
  exact setRegN_lt (setRegN_lt hz (by omega)) (by omega)

/-! ### The lowering -/

theorem lv_lower (dim j fB cB F : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (F + 4) env
        (Circ.call "decQROMLevel" [GExpr.lit j, GExpr.lit fB, GExpr.lit cB]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some (gateCom dim (lvGate j fB cB)) := by
  have hel : elabAt cxGadgets aenv (F + 4) env
      (Circ.call "decQROMLevel" [GExpr.lit j, GExpr.lit fB, GExpr.lit cB] MapExpr.idM) =
      Circ.seq
        (FormalRV.QParam.unrollAsc (fun k ↦ Circ.CCX (GExpr.lit (fB + (0 + k)))
          (GExpr.lit (cB + 2 ^ j - 1 + (0 + k))) (GExpr.lit (fB + 2 ^ j + (0 + k)))) (2 ^ j - 0))
        (FormalRV.QParam.unrollAsc (fun k ↦ Circ.CX (GExpr.lit (fB + 2 ^ j + (0 + k)))
          (GExpr.lit (fB + (0 + k)))) (2 ^ j - 0)) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · refine toBaseCom_ccxLevel aenv venv 0 _ fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (fun k ↦ ?_) _
    rw [show fB + (0 + k) = fB + 1 * k from by ring,
      show cB + 2 ^ j - 1 + (0 + k) = cB + 2 ^ j - 1 + 1 * k from by ring,
      show fB + 2 ^ j + (0 + k) = fB + 2 ^ j + 1 * k from by ring]
    show some (Com.embedU (BaseUCom.CCX (0 + (fB + 1 * k)) (0 + (cB + 2 ^ j - 1 + 1 * k))
      (0 + (fB + 2 ^ j + 1 * k)))) = _
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    rfl
  · refine toBaseCom_cxLevel aenv venv 0 _ (fB + 2 ^ j) 1 fB 1 (fun k ↦ ?_) _
    rw [show fB + 2 ^ j + (0 + k) = fB + 2 ^ j + 1 * k from by ring,
      show fB + (0 + k) = fB + 1 * k from by ring]
    show some (Com.embedU (BaseUCom.CNOT (0 + (fB + 2 ^ j + 1 * k)) (0 + (fB + 1 * k)))) = _
    rw [Nat.zero_add, Nat.zero_add]
    rfl

/-! ### The parsed row -/

/-- `2^j` -/
def lvM : SExpr := (SExpr.lit 2).pow (.var "j")
/-- `2^(j+1)` -/
def lvM2 : SExpr := (SExpr.lit 2).pow ((SExpr.var "j").add (.lit 1))
/-- `cBase + 2^j - 1`, the level's first copy -/
def lvCopE : SExpr := ((SExpr.var "cBase").add lvM).sub (.lit 1)
/-- the copied bit -/
def lvBitE : SExpr := .app "bit" [.var "z", lvCopE]
/-- the copies' word: the bit in every place -/
def lvOnesE : SExpr := lvBitE.mul (((SExpr.lit 2).pow lvM).sub (.lit 1))

def lvPreE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", (SExpr.var "fBase").add lvM, lvM, .lit 0],
    lvCopE, lvM, lvOnesE]

def lvQE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "fBase", lvM2,
      (SExpr.app "getReg" [.var "z", .var "fBase", lvM]).mul ((SExpr.lit 2).pow (lvM.mul lvBitE))],
    lvCopE, lvM, lvOnesE]

def lvReqE : SProp' :=
  ((SProp'.cmp .le ((SExpr.var "fBase").add lvM2) lvCopE).or
    (SProp'.cmp .le (((SExpr.var "cBase").add lvM2).sub (.lit 1)) (.var "fBase"))).and
  ((SProp'.cmp .le ((SExpr.var "fBase").add lvM2) (.var "dim")).and
  (SProp'.cmp .le (((SExpr.var "cBase").add lvM2).sub (.lit 1)) (.var "dim")))

theorem lv_binders : sLVx.binders = [("α", none)] := rfl
theorem lv_assumes : sLVx.assumes = some { ket := fullKet lvPreE } := rfl
theorem lv_ensures : sLVx.ensures = some { ket := fullKet lvQE } := rfl
theorem lv_requires : sLVx.requires = lvReqE := rfl

abbrev lvBinds (dim j fB cB : Nat) : List (String × Nat) :=
  [("dim", dim), ("j", j), ("fBase", fB), ("cBase", cB)]

section Values

variable {dim j fB cB : Nat}

theorem lvM_value (fu : Nat) (cc : Ctx) (h : Binds cc (lvBinds dim j fB cB)) :
    SExpr.evalF newDefs fu cc lvM = ((2 ^ j : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 j (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (h.get "j" j))

theorem lvM2_value (fu : Nat) (cc : Ctx) (h : Binds cc (lvBinds dim j fB cB)) :
    SExpr.evalF newDefs fu cc lvM2 = ((2 ^ (j + 1) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (j + 1) (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "j" j)) (evalF_lit_any _ _ _ _))

theorem lvCopE_value (fu : Nat) (cc : Ctx) (h : Binds cc (lvBinds dim j fB cB)) :
    SExpr.evalF newDefs fu cc lvCopE = ((cB + 2 ^ j - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (cB + 2 ^ j) 1 (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (h.get "cBase" cB)) (lvM_value fu cc h)) (evalF_lit_any _ _ _ _)
    (by have := Nat.two_pow_pos j; omega)

theorem lvOnesE_value (F : Nat) (cc : Ctx) {z : Nat} (h : Binds cc (lvBinds dim j fB cB))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc lvOnesE =
      ((bitN z (cB + 2 ^ j - 1) * (2 ^ 2 ^ j - 1) : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _
    (bit_value_gen newDefs new_bit_lookup F cc _ _ z (cB + 2 ^ j - 1) (valN_var _ _ _ _ _ hz)
      (lvCopE_value F cc h))
    (valN_sub _ _ _ _ _ (2 ^ 2 ^ j) 1 (valN_pow _ _ _ _ _ 2 (2 ^ j) (evalF_lit_any _ _ _ _)
      (lvM_value _ cc h)) (evalF_lit_any _ _ _ _) Nat.one_le_two_pow)

theorem lvPreE_value (F : Nat) (cc : Ctx) {z : Nat} (h : Binds cc (lvBinds dim j fB cB))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc lvPreE = (lvPreN j fB cB z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ _ (cB + 2 ^ j - 1) (2 ^ j) _
    (setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ z (fB + 2 ^ j) (2 ^ j) 0
      (valN_var _ _ _ _ _ hz)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "fBase" fB)) (lvM_value _ cc h))
      (lvM_value _ cc h) (evalF_lit_any _ _ _ _))
    (lvCopE_value _ cc h) (lvM_value _ cc h) (lvOnesE_value (F + 1) cc h hz)

theorem lvQE_value (F : Nat) (cc : Ctx) {z : Nat} (h : Binds cc (lvBinds dim j fB cB))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc lvQE = (lvQN j fB cB z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ _ (cB + 2 ^ j - 1) (2 ^ j) _
    (setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ z fB (2 ^ (j + 1)) _
      (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ (h.get "fBase" fB)) (lvM2_value _ cc h)
      (evalF_mul_nat _ _ _ _ _ _ _
        (getReg_value newDefs new_getReg_lookup F cc _ _ _ z fB (2 ^ j) (valN_var _ _ _ _ _ hz)
          (valN_var _ _ _ _ _ (h.get "fBase" fB)) (lvM_value _ cc h))
        (valN_pow _ _ _ _ _ 2 (2 ^ j * bitN z (cB + 2 ^ j - 1)) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat _ _ _ _ _ _ _ (lvM_value _ cc h)
            (bit_value_gen newDefs new_bit_lookup F cc _ _ z (cB + 2 ^ j - 1)
              (valN_var _ _ _ _ _ hz) (lvCopE_value F cc h))))))
    (lvCopE_value _ cc h) (lvM_value _ cc h) (lvOnesE_value (F + 1) cc h hz)

/-! ### The requires, both ways -/

theorem lv_geom (fu : Nat) (c : Ctx) (hc : Binds c (lvBinds dim j fB cB))
    (hr : SProp'.holds newDefs fu c lvReqE) : LVGeom dim j fB cB := by
  obtain ⟨h1, h2, h3⟩ := hr
  have vf := evalF_add_nat newDefs fu c _ _ _ _ (valN_var _ _ _ _ _ (hc.get "fBase" fB))
    (lvM2_value fu c hc)
  have vc := valN_sub newDefs fu c _ _ (cB + 2 ^ (j + 1)) 1 (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hc.get "cBase" cB)) (lvM2_value fu c hc)) (evalF_lit_any _ _ _ _)
    (by have := Nat.two_pow_pos (j + 1); omega)
  exact ⟨h1.imp (le_of_holds _ _ _ _ _ _ _ vf (lvCopE_value fu c hc))
      (le_of_holds _ _ _ _ _ _ _ vc (valN_var _ _ _ _ _ (hc.get "fBase" fB))),
    le_of_holds _ _ _ _ _ _ _ vf (valN_var _ _ _ _ _ (hc.get "dim" dim)) h2,
    le_of_holds _ _ _ _ _ _ _ vc (valN_var _ _ _ _ _ (hc.get "dim" dim)) h3⟩

theorem lv_req (fu : Nat) (c : Ctx) (hc : Binds c (lvBinds dim j fB cB))
    (G : LVGeom dim j fB cB) : SProp'.holds newDefs fu c lvReqE := by
  have vf := evalF_add_nat newDefs fu c _ _ _ _ (valN_var _ _ _ _ _ (hc.get "fBase" fB))
    (lvM2_value fu c hc)
  have vc := valN_sub newDefs fu c _ _ (cB + 2 ^ (j + 1)) 1 (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hc.get "cBase" cB)) (lvM2_value fu c hc)) (evalF_lit_any _ _ _ _)
    (by have := Nat.two_pow_pos (j + 1); omega)
  exact ⟨G.hsep.imp (holds_le _ _ _ _ _ _ _ vf (lvCopE_value fu c hc))
      (holds_le _ _ _ _ _ _ _ vc (valN_var _ _ _ _ _ (hc.get "fBase" fB))),
    holds_le _ _ _ _ _ _ _ vf (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hf,
    holds_le _ _ _ _ _ _ _ vc (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hc⟩

end Values

/-! ### The row -/

/-- the row at GE2021's table, whose defines the spec reads -/
theorem lv_blockG (F dim j fB cB : Nat) (c : Ctx) (hc : Binds c (lvBinds dim j fB cB)) :
    Block sLVx newDefs (F + 3) c dim (gateCom dim (lvGate j fB cB)) := by
  apply block_of_pairAction sLVx newDefs (F + 3) dim c _ lvPreE lvQE (lvPreN j fB cB)
    (lvQN j fB cB) lv_binders lv_assumes lv_ensures (hc.get "dim" dim)
    (fun g z ↦ lvPreE_value F _ (hc.word (by simp) g z) (wordVar c g z))
    (fun g z ↦ lvQE_value F _ (hc.word (by simp) g z) (wordVar c g z))
  intro g hreq
  exact lv_pairAction (lv_geom _ _ (hc.amp g) (lv_requires ▸ hreq))

/-- **`decQROMLevel`, the parsed call and its row** -/
theorem lv_parsedCall (F G dim j fB cB : Nat) (c : Ctx) (hc : Binds c (lvBinds dim j fB cB))
    (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 4) env
        (Circ.call "decQROMLevel" [GExpr.lit j, GExpr.lit fB, GExpr.lit cB]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sLVx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c dim C :=
  ⟨_, lv_lower dim j fB cB G aenv env venv,
    (block_defEnv_congr newDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 3) sLVx
      (by delta sLVx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
        Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
      (by delta sLVx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim _ c).mp
      (lv_blockG F dim j fB cB c hc)⟩

#verify_clean lv_word
#verify_clean lv_pairAction
#verify_clean lv_lower
#verify_clean lv_parsedCall

end FormalRV.Audit.CainXu2026.CxDQ
