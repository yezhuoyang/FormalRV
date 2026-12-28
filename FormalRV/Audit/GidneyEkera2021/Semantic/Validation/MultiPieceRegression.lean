import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-!
# GE2021 runway source: a two-piece point where the top `requires` holds

This module exhibits a two-piece point of the runway source at which the parsed top `requires`
holds, so the runway top row `Runway.rw_top_semantic` is not vacuous where the carry runways are
inserted: `bits = 52`, `gSep = 26`, `cm = 24`, hence `pieceCount = 2` (`rwP_eq`) and
`2^(gSep + cm + 1) ≤ N`. Its main results are `req : RwTopReq v T tb` and `requires_holds`, the
parsed requirement at the point's `context`.

## The point

`N = 53654387 · 61972717`, and `g = 2` has order `17139732091404` modulo `N` (`order_two`),
certified from that number's prime factors (`prime_dvd_order`); `period_guard` follows. Ekerå's
offset reduction reads `p + q = 2(ehD + 2^ehM + 1)`: at `ehM = 25` the short logarithm is
`ehD = 24259119 < 2^25`. The two arrays `T` and `tb` are the closed forms the proved decoders read
back; `Runway.rw_requires_of_req` checks them, and every other number, against the parsed clauses.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.MultiPieceRegression

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.SharedGadgets.Runway (RwTopReq rwP tableRwN)
open FormalRV.Audit.GidneyEkera2021.Runway (rw_requires_of_req)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs newTop)

/-- every parameter of `ge2021Ideal` that its `requires` reads -/
def params : List (String × Nat) :=
  [("dim", 246713), ("bits", 52), ("cm", 24), ("N", 3325108141359479),
    ("Ninv", 64017563428087246891079), ("g", 2), ("gInv", 1662554070679740), ("pBase", 0),
    ("wBase", 102), ("outBase", 204), ("addBase", 280), ("wExp", 1), ("wMul", 1),
    ("W", 52), ("gSep", 26), ("pieceLen", 50), ("addrZone", 306), ("expWire", 922),
    ("numMults", 29), ("numWinMul", 77), ("tSize", 4), ("ctrl", 951),
    ("nA", 27), ("ehM", 25), ("ehL", 2), ("ehD", 24259119), ("recSlots", 245761),
    ("ehA", 1), ("ehR0", 2), ("ehB", 4)]

def v (s : String) : Nat := ((params.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0

/-- the lookup table the table clause asks for, entry by entry -/
def T (j : Nat) : Nat :=
  tableRwN (rwP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep") (v "pieceLen")
    (v "nA") (v "nA" + v "ehL") (j / v "tSize" / v "numWinMul" / 2)
    (j / v "tSize" / v "numWinMul" % 2) (j / v "tSize" % v "numWinMul") (j % v "tSize")

/-- the packed phase words the phase clause asks for: block `e / 416`, bit `e % 416 / 2` -/
def tb (e : Nat) : Nat :=
  SharedGadgets.HoarePhaseTablePacking.phaseWordN 1 1 (fun a ↦ bitN (T (e / 416 * 4 + a))
    (e % 416 / 2)) (e % 2)

noncomputable def context : Ctx :=
  { vars := natEnv params, arrs := [("T", fun j ↦ (T j : ℂ)), ("Tbar", fun j ↦ (tb j : ℂ))] }

theorem context_var (s : String) : context.lookupVar s = (v s : ℂ) := by
  simp only [context, Ctx.lookupVar, natEnv, v, List.find?_map, Option.map_map]
  cases h : params.find? (fun p ↦ p.1 == s) <;> simp [h, Function.comp_def]

theorem context_T (j : Nat) : context.lookupArr "T" j = (T j : ℂ) := rfl

theorem context_Tbar (j : Nat) : context.lookupArr "Tbar" j = (tb j : ℂ) := rfl

theorem v_eq : v "dim" = 246713 ∧ v "bits" = 52 ∧ v "cm" = 24 ∧ v "N" = 3325108141359479 ∧
    v "Ninv" = 64017563428087246891079 ∧ v "g" = 2 ∧ v "gInv" = 1662554070679740 ∧
    v "pBase" = 0 ∧ v "wBase" = 102 ∧ v "outBase" = 204 ∧ v "addBase" = 280 ∧
    v "wExp" = 1 ∧ v "wMul" = 1 ∧ v "W" = 52 ∧ v "gSep" = 26 ∧ v "pieceLen" = 50 ∧
    v "addrZone" = 306 ∧ v "expWire" = 922 ∧ v "numMults" = 29 ∧
    v "numWinMul" = 77 ∧ v "tSize" = 4 ∧ v "ctrl" = 951 ∧ v "nA" = 27 ∧ v "ehM" = 25 ∧
    v "ehL" = 2 ∧ v "ehD" = 24259119 ∧ v "recSlots" = 245761 ∧ v "ehA" = 1 ∧ v "ehR0" = 2 ∧
    v "ehB" = 4 := by
  simp [v, params]

theorem rwP_eq : rwP v = 2 := by
  simp only [rwP, v_eq]

/-! ### The order of `2` modulo `N` -/

theorem prime_dvd_order {p : Nat} (hp : p.Prime) (h : p ∣ 17139732091404) :
    p = 2 ∨ p = 3 ∨ p = 13 ∨ p = 193 ∨ p = 601 ∨ p = 661 ∨ p = 1433 := by
  rw [show 17139732091404 = 2 * 2 * 3 * 13 * 193 * 601 * 661 * 1433 by norm_num] at h
  have eq (q : Nat) (hq : q.Prime) (hd : p ∣ q) : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
              · exact Or.inl (eq 2 (by norm_num) h)
              · exact Or.inl (eq 2 (by norm_num) h)
            · exact Or.inr (Or.inl (eq 3 (by norm_num) h))
          · exact Or.inr (Or.inr (Or.inl (eq 13 (by norm_num) h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (eq 193 (by norm_num) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 601 (by norm_num) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 661 (by norm_num) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq 1433 (by norm_num) h))))))

theorem order_two : orderOf (2 : ZMod 3325108141359479) = 17139732091404 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · reduce_mod_char
  · intro p hp hd
    rcases prime_dvd_order hp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num <;> reduce_mod_char <;> decide

/-- no power of `2` below its order is `1` modulo `N` -/
theorem period_guard (t : Nat) (ht : t < 17139732091404) :
    t = 0 ∨ 2 ^ t % 3325108141359479 ≠ 1 := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · exact Or.inl h0
  · refine Or.inr fun h1 ↦ ?_
    have hc : ((2 ^ t : Nat) : ZMod 3325108141359479) = ((1 : Nat) : ZMod 3325108141359479) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [h1])
    push_cast at hc
    have hd := orderOf_dvd_of_pow_eq_one hc
    rw [order_two] at hd
    have := Nat.le_of_dvd h0 hd
    omega

/-! ### The point meets the decoded `requires` -/

theorem req : RwTopReq v T tb := by
  obtain ⟨vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE, vwM, vW, vG, vL,
    vaz, vxw, vnM, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vrs, vehA, vehR0, vehB⟩ := v_eq
  have hP := rwP_eq
  refine
    { wE := ?_, nM := ?_, nA := ?_, cm := ?_, cmG := ?_, piece := ?_,
      budget := ?_, wrap := ?_, odd := ?_, Nbits := ?_, inv := ?_, Ninv := ?_, g1 := ?_,
      gN := ?_, ginv := ?_, wM := ?_, ts := ?_, nW := ?_, tbound := ?tbound, table := ?table,
      phase := ?phase, nWc := ?_, ehL := ?_, ehM := ?_, ehD := ?_, nA5 := ?_, ehA := ?_,
      ehR0 := ?_, ehR0M := ?_, nAeq := ?_, nMc := ?_,
      guard := ?guard, factors := ?factors, recS := ?_, fitR := ?_, pw := ?_, wo := ?_,
      oz := ?_, zx := ?_, xc := ?_, oa := ?_, ac := ?_, cd := ?_, bits := ?_, W0 := ?_,
      WP := ?_ }
  all_goals simp only [vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE,
    vwM, vW, vG, vL, vaz, vxw, vnM, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vrs, vehA, vehR0,
    vehB, hP]
  case tbound =>
    intro j _
    unfold T
    rw [hP, vN]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
  case table =>
    intro m hm pass hpass k hk a ha
    unfold T
    simp only [hP, vN, vg, vgInv, vwE, vwM, vG, vL, vnA, vehL, vnW, vts]
    congr 1 <;> omega
  case phase =>
    intro b hb i hi lo hlo
    simp only [show (1 + 1) / 2 = 1 from rfl, show 1 + 1 - 1 = 1 from rfl, pow_one] at hlo ⊢
    unfold tb
    have e1 : (b * 4 * (52 * 2) + i * 2 + lo) / 416 = b := by omega
    have e2 : (b * 4 * (52 * 2) + i * 2 + lo) % 416 / 2 = i := by omega
    have e3 : (b * 4 * (52 * 2) + i * 2 + lo) % 2 = lo := by omega
    rw [e1, e2, e3]
  case guard =>
    intro t ht
    exact period_guard t (by omega)
  case factors =>
    exact ⟨53654387, 61972717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  all_goals decide

/-- the parsed top `requires` of the runway source holds at the two-piece point -/
theorem requires_holds (F : Nat) : SProp'.holds newDefs (F + 6) context newTop.requires := by
  obtain ⟨-, -, -, vN, -, -, vgInv, -, -, -, -, -, -, vW, -⟩ := v_eq
  exact rw_requires_of_req F context v T tb context_var context_T context_Tbar req
    (by rw [vgInv]; norm_num) (by rw [vgInv, vN]; norm_num) (by rw [vN, vW]; norm_num)

end FormalRV.Audit.GidneyEkera2021.MultiPieceRegression

#verify_clean FormalRV.Audit.GidneyEkera2021.MultiPieceRegression.order_two
#verify_clean FormalRV.Audit.GidneyEkera2021.MultiPieceRegression.requires_holds
