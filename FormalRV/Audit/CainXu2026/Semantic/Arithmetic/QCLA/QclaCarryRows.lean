import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaGCRoundsRow
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.ChainQcla

/-!
# QCLA carry rows from their rounds rows: seam words and layout

This module serves the proof of the parsed `qclaCarry` and `qclaCarryInv` rows by sequencing the parsed
rounds rows (`qclaPRounds ⨾ qclaGRounds ⨾ qclaCRounds ⨾ qclaPRoundsInv`, and the inverse order). It proves
the words at the seams (`bitWord_ext`, `cTreeWordN_top`, `cTreeWordN_bottom`) and defines the carry rows'
layout `CarryLayout` with `CarryLayout.rounds` and `RGCtx.rounds`. The cell-step reading, the propagate
rounds' locality and the two carry rows themselves (§1, §3, §4, §6, §7) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaCarryRows

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs cxGadgets cxCarryReq cxCarryInvReq pLevelGate
  pInvLevelGate gLevelGate gInvLevelGate cLevelGate carryGate carryInvGate qclaCarry_lower
  qclaCarryInv_lower pLevelGate_wellTyped pLevelGate_gIn pBase)
open FormalRV.Audit.CainXu2026.QclaTreeWords
open FormalRV.Audit.CainXu2026.QclaPLevelRow
open FormalRV.Audit.CainXu2026.QclaPRoundsRow (RoundsCtx RoundsLayout zero_cells)
open FormalRV.Audit.CainXu2026.QclaGLevelRow (gTreeBitB_wire0 gTreeBitB_init)
open FormalRV.Audit.CainXu2026.QclaCLevelRow (lowPowN_ge lowPowN_odd cTreeBitB_wire0
  cTreeBitB_tree cTreeBitB_final gTreeBitB_at lt_two_pow)
open FormalRV.Audit.CainXu2026.QclaGCRoundsRow (RGCtx)

/-! ## §1 A cell step read pointwise on a basis input -/

/-! ## §2 The words at the seams -/

theorem bitWord_ext (b b' : Nat → Bool) :
    ∀ w, (∀ j, j < w → b j = b' j) → bitWord b w = bitWord b' w
  | 0, _ => rfl
  | w + 1, h => by
    show bitWord b w + (if b w then 2 ^ w else 0) = bitWord b' w + (if b' w then 2 ^ w else 0)
    rw [bitWord_ext b b' w (fun j hj => h j (by omega)), h w (by omega)]

/-- the last generate level leaves the carry word the carry levels start from -/
theorem cTreeWordN_top (n lg p g : Nat) (hhi : n < 2 * 2 ^ lg) :
    cTreeWordN lg n p g = gTreeWordN lg n p g := by
  unfold cTreeWordN gTreeWordN
  apply bitWord_ext
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [cTreeBitB_wire0, gTreeBitB_wire0]
  have hvn : lowPowN j n ≤ n := lowPowN_le j n
  have hdv := two_pow_lowPowN_dvd j n
  by_cases hv : lowPowN j n + 1 ≤ lg
  · rw [cTreeBitB_tree _ _ _ _ _ hj0 hv, gTreeBitB_at _ _ _ _ hj0]
    unfold gTreeBitB
    rw [if_neg hj0]
    have hle : lowPowN j lg = lowPowN j n := by
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        have hd' : 2 ^ (lowPowN j n + 1) ∣ j :=
          dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)) (two_pow_lowPowN_dvd j lg)
        have hvn' : lowPowN j n + 1 ≤ n := by
          have := lt_two_pow (lowPowN j n + 1)
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd'
          omega
        have := lowPowN_ge j n (lowPowN j n + 1) hvn' hd'
        omega
      · exact lowPowN_ge j lg _ (by omega) hdv
    rw [hle]
  · push_neg at hv
    have hd : 2 ^ lg ∣ j := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdv
    obtain ⟨u, hu⟩ := hd
    have hu1 : u = 1 := by
      rcases u with _ | _ | u
      · rw [Nat.mul_zero] at hu; exact absurd hu hj0
      · rfl
      · exfalso
        have : 2 ^ lg * 2 ≤ 2 ^ lg * (u + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    subst hu1
    rw [Nat.mul_one] at hu
    subst hu
    have hll : lowPowN (2 ^ lg) lg = lg :=
      le_antisymm (lowPowN_le _ _) (lowPowN_ge _ lg lg le_rfl (Nat.dvd_refl _))
    rw [cTreeBitB_final _ _ _ _ _ hj0 (by omega)]
    unfold gTreeBitB
    rw [if_neg hj0, hll, Nat.sub_self]

/-- once every carry level has run the `qz` band is the carry word the row states -/
theorem cTreeWordN_bottom (n p g : Nat) : cTreeWordN 0 n p g = bitWord (cPG p g) (n + 1) := by
  unfold cTreeWordN
  apply bitWord_ext
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [cTreeBitB_wire0]; rfl
  · rw [cTreeBitB_final _ _ _ _ _ hj0 (by omega)]; rfl

/-! ## §3 The propagate rounds ride the `qz` band -/

/-! ## §4 The propagate rounds gates are pair channels local to their two bands -/

/-! ## §5 The carry rows' context and layout -/

structure CarryLayout (dim n lg st qb qz qx : Nat) : Prop where
  positive : 0 < n
  stride : 0 < st
  logLower : 2 ^ lg ≤ n
  logUpper : n < 2 * 2 ^ lg
  bz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j
  bx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w
  zx : ∀ j, j ≤ n → ∀ w, w < n → qz + j ≠ qx + w
  bBound : qb + st * n ≤ dim
  zBound : qz + n + 1 ≤ dim
  xBound : qx + n ≤ dim

theorem CarryLayout.rounds {dim n lg st qb qz qx : Nat} (L : CarryLayout dim n lg st qb qz qx) :
    RoundsLayout dim n st qb qx := ⟨L.positive, L.stride, L.bx, L.bBound, L.xBound⟩

theorem _root_.FormalRV.Audit.CainXu2026.QclaGCRoundsRow.RGCtx.rounds {c : Ctx}
    {dim n lg st qb qz qx : Nat} (h : RGCtx c dim n lg st qb qz qx) :
    RoundsCtx c dim n lg st qb qx := ⟨h.dim, h.n, h.lg, h.st, h.qb, h.qx⟩

/-! ## §5b The rounds rows, read as cell steps at the carry's binder values.
Each rounds step below is the parsed rounds row's `Block`, instantiated at the carry's `p`, `g`
(and the propagate depth `lg - 1`), its guard discharged from the carry's layout, and read as a
cell step through `cellStep_of_blockAt`. -/

/-! ## §6 The two carry gates as sequences of the rounds rows' cell steps -/

/-! ## §7 The two carry rows, from the rounds rows -/

end FormalRV.Audit.CainXu2026.QclaCarryRows
