import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.MeasAdderShared
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareRelClassCore
import FormalRV.Arithmetic.GateShift
import FormalRV.QParamSpec.Hoare.PlacedRow
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Machine words at a placement

This module describes machine words at a placement. A placed full-register row writes
`z % 2^base + 2^base * e(z >> base)` (`placeW base e z`): the wires below the placement keep `z`, the rest
carry the unplaced word map `e` of the word above it. A leaf's gate tree shifted by the placement acts on
words as `placeW` of its word map (`shift_bits`), placed words compose as their maps do (`placeW_comp`), and
the placed expression `placedE` evaluates to `placeW` under the MeasAdder define table (`placed_value`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.PlacedWords

open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder (maDefs)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_at shiftMap_below)
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate shiftGate_wellTyped)
open GEWordContract (ampCtx)

/-- The placed word of a word map `e`: the wires below `off` keep `z`, the rest carry `e`. -/
def placeW (off : Nat) (e : Nat → Nat) (z : Nat) : Nat := z % 2 ^ off + 2 ^ off * e (z / 2 ^ off)

theorem testBit_placeW (off : Nat) (e : Nat → Nat) (z q : Nat) :
    (placeW off e z).testBit q =
      if q < off then z.testBit q else (e (z / 2 ^ off)).testBit (q - off) := by
  unfold placeW
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow]; simp [h]
  · rfl

theorem placeW_zero (e : Nat → Nat) (z : Nat) : placeW 0 e z = e z := by
  simp [placeW, Nat.mod_one]

theorem placeW_div (off : Nat) (e : Nat → Nat) (z : Nat) :
    placeW off e z / 2 ^ off = e (z / 2 ^ off) := by
  unfold placeW
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos off),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]

theorem placeW_mod (off : Nat) (e : Nat → Nat) (z : Nat) :
    placeW off e z % 2 ^ off = z % 2 ^ off := by
  unfold placeW
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Placed words compose as their word maps do. -/
theorem placeW_comp (off : Nat) (e e' : Nat → Nat) (z : Nat) :
    placeW off e (placeW off e' z) = placeW off (fun w ↦ e (e' w)) z := by
  show placeW off e' z % 2 ^ off + 2 ^ off * e (placeW off e' z / 2 ^ off) = _
  rw [placeW_mod, placeW_div]
  rfl

theorem placeW_lt (dim off : Nat) (e : Nat → Nat) (z : Nat) (hoff : off ≤ dim)
    (he : e (z / 2 ^ off) < 2 ^ (dim - off)) : placeW off e z < 2 ^ dim := by
  unfold placeW
  have h1 := Nat.mod_lt z (Nat.two_pow_pos off)
  have h2 : 2 ^ off * (e (z / 2 ^ off) + 1) ≤ 2 ^ off * 2 ^ (dim - off) :=
    Nat.mul_le_mul_left _ he
  rw [← Nat.pow_add, Nat.add_sub_cancel' hoff, Nat.mul_succ] at h2
  omega

theorem div_lt_of_lt (dim off z : Nat) (hoff : off ≤ dim) (hz : z < 2 ^ dim) :
    z / 2 ^ off < 2 ^ (dim - off) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hoff]
  exact hz

/-- The bits of a placed word are the shifted bit map. -/
theorem testBit_placeW_shift (off : Nat) (e : Nat → Nat) (E : (Nat → Bool) → Nat → Bool)
    (hE : ∀ y, Nat.testBit (e y) = E (Nat.testBit y)) (x : Nat) :
    Nat.testBit (placeW off e x) = shiftMap off E (Nat.testBit x) := by
  funext q
  rw [testBit_placeW]
  by_cases hq : off ≤ q
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + off := ⟨q - off, by omega⟩
    rw [ite_eq_right (by omega), shiftMap_at, Nat.add_sub_cancel, hE]
    congr 1
    funext i
    rw [Nat.testBit_div_two_pow]
  · rw [ite_eq_left (by omega), shiftMap_below _ _ _ q (by omega)]

/-! ### Shifted gate trees -/

/-- A shifted gate acts on a word as its word map on the word above the shift. -/
theorem shift_bits (off : Nat) (g : Gate) (e : Nat → Nat)
    (he : ∀ w, Nat.testBit (e w) = Gate.applyNat g (Nat.testBit w)) (z q : Nat) :
    Gate.applyNat (shiftGate off g) (Nat.testBit z) q = (placeW off e z).testBit q := by
  rw [applyNat_shiftGate, testBit_placeW]
  by_cases h : off ≤ q
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    have hf : (fun j ↦ z.testBit (j + off)) = Nat.testBit (z / 2 ^ off) := by
      funext j; rw [Nat.testBit_div_two_pow]
    rw [hf, he]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

/-- A leaf's shifted gate tree is well typed wherever the unshifted one fits above `off`. -/
theorem shift_wellTyped (off dim W : Nat) (g : Gate) (hW : off + W ≤ dim)
    (hg : Gate.WellTyped W g) : Gate.WellTyped dim (shiftGate off g) := by
  have h := shiftGate_wellTyped off W g hg
  generalize shiftGate off g = g' at h
  induction g' with
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | _ => simp_all only [Gate.WellTyped] <;> omega

/-! ### The placed expression -/

theorem base_value (c : Ctx) (off : Nat) :
    (c.withVar "base" (off : ℂ)).lookupVar "base" = (off : ℂ) := by
  simp [Ctx.withVar, Ctx.lookupVar]

theorem dim_value (c : Ctx) (off dim : Nat) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    (c.withVar "base" (off : ℂ)).lookupVar "dim" = (dim : ℂ) := by
  simpa [Ctx.withVar, Ctx.lookupVar] using! hdim

/-- `z % 2^base + 2^base * app(args, z >> base)` -/
def placedE (app : String) (args : List SExpr) : SExpr :=
  ((SExpr.var "z").mod ((SExpr.lit 2).pow (.var "base"))).add
    (((SExpr.lit 2).pow (.var "base")).mul
      (.app app (args ++ [(SExpr.var "z").shr (.var "base")])))

theorem shr_value (f : Nat) (c : Ctx) (a : Nat → ℂ) (off z : Nat)
    (hbase : c.lookupVar "base" = (off : ℂ)) :
    SExpr.evalF maDefs f ((ampCtx c a).withVar "z" (z : ℂ)) ((SExpr.var "z").shr (.var "base")) =
      ((z / 2 ^ off : Nat) : ℂ) :=
  valN_shr maDefs f _ _ _ z off (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
    (valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hbase))

/-- The placed word's value, from the placed expression. -/
theorem placed_value (G : Nat) (c : Ctx) (a : Nat → ℂ) (off z : Nat) (app : String)
    (args : List SExpr) (e : Nat → Nat) (hbase : c.lookupVar "base" = (off : ℂ))
    (happ : SExpr.evalF maDefs G ((ampCtx c a).withVar "z" (z : ℂ))
      (.app app (args ++ [(SExpr.var "z").shr (.var "base")])) = (e (z / 2 ^ off) : ℂ)) :
    SExpr.evalF maDefs G ((ampCtx c a).withVar "z" (z : ℂ)) (placedE app args) =
      (placeW off e z : ℂ) := by
  have h2 : SExpr.evalF maDefs G ((ampCtx c a).withVar "z" (z : ℂ))
      ((SExpr.lit 2).pow (.var "base")) = ((2 ^ off : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 off (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hbase))
  unfold placedE placeW
  rw [evalF_add_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) h2 (Nat.two_pow_pos _))
    (evalF_mul_nat _ _ _ _ _ _ _ h2 happ)]

#verify_clean testBit_placeW
#verify_clean placeW_comp
#verify_clean placeW_lt
#verify_clean testBit_placeW_shift
#verify_clean shift_bits
#verify_clean placed_value

end FormalRV.Audit.Gidney2025.PlacedWords
