import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# GE2021 input contract: a one-piece table fixture

This module is a constructive fixture for the parsed GE2021 input contract at a one-piece point of the
runway source (`pieceCount = 1`, runway width `cm = 20`). It defines the multiplication coefficients
`factors`, the truth table `truthAt`, the phase words `phaseAt`, the arrays `arrays` and the context
`context`, and proves `requires_holds`: `geTopReq.requires` holds at `context` under `geDefs`. The arrays are
untrusted data under Ekerå's offset reduction (second base `g^{f(N)}`, `f(N) = (N − 1)/2 − 2^ehM = 202`
here); the proof checks them against `geTopReq` and `geDefs`. No arithmetic contract is mirrored.
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 512

namespace FormalRV.Audit.GidneyEkera2021.TableContractRegression

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.ResourceProof

/-- Generated multiplication coefficients, ordered by exponent window and arithmetic pass. -/
def factors : Array Nat :=
  #[196, 136, 423, 281, 256, 268, 16, 355, 4, 109, 2, 218, 169, 181, 82, 421]

/-- Constructive truth-table input; its equality to the parsed modular contract is checked below. -/
def truthAt (j : Nat) : Nat :=
  let b := j / 4
  let a := j % 4
  if a < 2 then 0 else
    ((if a % 2 = 0 then (if b / 48 % 2 = 0 then 1 else 436)
      else factors[2 * (b / 96) + b / 48 % 2]!) * 2 ^ (b % 48)) % 437

/-- One truth-table column bit, using the language's division-and-remainder convention. -/
def columnBit (b i a : Nat) : Nat := truthAt (b * 4 + a) / 2 ^ i % 2

/-- The two-bit Boolean ANF, using the zero source word at addresses zero and one. -/
def phaseWord (b i lo : Nat) : Nat :=
  if lo = 0 then 2 * columnBit b i 2
  else 2 * ((columnBit b i 2 + columnBit b i 3) % 2)

/-- Source phase blocks occupy eighteen words at stride seventy-two. -/
def phaseAt (j : Nat) : Nat :=
  if j % 72 < 18 then phaseWord (j / 72) (j % 72 / 2) (j % 2) else 0

def arrays : ArrEnv := [("T", truthAt), ("Tbar", phaseAt)]

private theorem truth_words_fit (j : Nat) : truthAt j < 512 := by
  unfold truthAt
  dsimp only
  split
  · omega
  · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 437)) (by decide : 437 < 512)

private theorem truthAt_zero_source (b a : Nat) (ha : a < 2) :
    truthAt (b * 4 + a) = 0 := by
  have hm : (b * 4 + a) % 4 = a := by omega
  simp [truthAt, hm, ha]

private theorem phaseAt_word (b i lo : Nat) (hi : i < 9) (hlo : lo < 2) :
    phaseAt (b * 72 + i * 2 + lo) = phaseWord b i lo := by
  unfold phaseAt
  rw [show (b * 72 + i * 2 + lo) % 72 = i * 2 + lo by omega,
    ite_eq_left (by omega), show (b * 72 + i * 2 + lo) / 72 = b by omega,
    show (i * 2 + lo) / 2 = i by omega,
    show (b * 72 + i * 2 + lo) % 2 = lo by omega]

private theorem integer_column_bit (n i : Nat) :
    ((n : Int).fdiv (2 ^ i)).emod 2 = ((n / 2 ^ i % 2 : Nat) : Int) := by
  have hpow : (2 : Int) ^ i = ((2 ^ i : Nat) : Int) := by norm_cast
  rw [hpow, ← Int.ofNat_fdiv]
  exact (Int.natCast_mod (n / 2 ^ i) 2).symm

/-- Project a conjunction from the actual parsed syntax; an absent clause is false. -/
private def clause : Nat → SProp' → SProp'
  | 0, .and p _ => p
  | 0, p => p
  | n + 1, .and _ q => clause n q
  | _, _ => .ff

def dim : Nat := 9813

def params : VarEnv :=
  [("dim", dim), ("bits", 28), ("cm", 20), ("N", 437), ("Ninv", 154585799566493),
    ("g", 2), ("gInv", 219), ("pBase", 0), ("wBase", 49), ("outBase", 98),
    ("addBase", 146), ("wExp", 1), ("wMul", 1), ("W", 9), ("w", 2), ("gSep", 28),
    ("pieceLen", 48), ("addrZone", 147), ("expWire", 531),
    ("numMults", 8), ("numWin", 1), ("numWinMul", 48), ("tSize", 4), ("ctrl", 539),
    ("cb", 0), ("nA", 6), ("ehM", 4), ("ehL", 2), ("ehD", 4), ("recSlots", 9273),
    ("ehA", 1), ("ehR0", 2), ("ehB", 4)]

noncomputable def context : Ctx :=
  { ctxOf geTopReq dim params with
    arrs := arrays.map (fun p ↦ (p.1, fun i ↦ ((p.2 i : Nat) : ℂ))) }

private theorem modular_holds :
    SProp'.holds geDefs 64 context (clause 22 geTopReq.requires) := by
  simp [clause, geTopReq, geDefs, SProp'.holds, SExpr.evalF, context, params, dim,
    arrays, ctxOf, natEnv, Ctx.lookupVar, Ctx.lookupArr, Ctx.withVar, CmpOp.rel,
    cmpHolds, toN]
  norm_num
  intro m hm pass hp k hk a ha
  norm_num [toI] at hm hp hk ha
  have hidx : toI (((2 * (m : ℂ) + pass) * 48 + k) * 4 + a) =
      (((2 * m + pass) * 48 + k) * 4 + a : Nat) := by
    have he : ((2 * (m : ℂ) + pass) * 48 + k) * 4 + a =
        ((((2 * m + pass) * 48 + k) * 4 + a : Nat) : ℂ) := by push_cast; ring
    rw [he, toI_natCast]
  rw [hidx]
  simp only [Int.toNat_natCast]
  have hT : truthAt (((2 * m + pass) * 48 + k) * 4 + a) =
      (if a < 2 then 0 else
        ((if a % 2 = 0 then (if pass = 0 then 1 else 436)
          else factors[2 * m + pass]!) * 2 ^ k) % 437) := by
    have h4 : (((2 * m + pass) * 48 + k) * 4 + a) / 4 =
        (2 * m + pass) * 48 + k := by omega
    have hr4 : (((2 * m + pass) * 48 + k) * 4 + a) % 4 = a := by omega
    have h28 : ((2 * m + pass) * 48 + k) / 48 = 2 * m + pass := by omega
    have h56 : ((2 * m + pass) * 48 + k) / 96 = m := by omega
    have hr28 : ((2 * m + pass) * 48 + k) % 48 = k := by omega
    have hr2 : (2 * m + pass) % 2 = pass := by omega
    simp only [truthAt, h4, hr4, h28, h56, hr28, hr2]
  rw [hT]
  have hkR : (k : ℝ) < 48 := by exact_mod_cast hk
  have hkF : (⌊(k : ℝ)⌋ : Int) = k := Int.floor_natCast k
  have hfloor (f : Nat) : (⌊(f : ℝ) * ((2 : ℂ) ^ k).re⌋ : Int) =
      (f * 2 ^ k : Nat) := by
    have hz : (2 : ℂ) ^ k = ((2 ^ k : Nat) : ℂ) := by norm_num [Nat.cast_pow]
    rw [hz, Complex.natCast_re, ← Nat.cast_mul, Int.floor_natCast]
  have h437 (n : Nat) : (n : Int).emod 437 = (n % 437 : Nat) := by
    have h := (Int.natCast_mod n 437).symm
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hcast (f : Nat) : ((f * 2 ^ k % 437 : Nat) : Int) =
      (⌊(f : ℝ) * ((2 : ℂ) ^ k).re⌋ : Int).emod 437 := by rw [hfloor, h437]
  have h219a : (⌊((219 : ℂ) ^ (404 : Int)).re⌋ : Int).emod 437 = 169 := by
    have hz : (219 : ℂ) ^ 404 = ((219 ^ 404 : Nat) : ℂ) := by norm_num [Nat.cast_pow]
    rw [zpow_ofNat _ 404, hz, Complex.natCast_re, Int.floor_natCast]
    decide
  have h219b : (⌊((219 : ℂ) ^ (202 : Int)).re⌋ : Int).emod 437 = 82 := by
    have hz : (219 : ℂ) ^ 202 = ((219 ^ 202 : Nat) : ℂ) := by norm_num [Nat.cast_pow]
    rw [zpow_ofNat _ 202, hz, Complex.natCast_re, Int.floor_natCast]
    decide
  have h2a : (⌊((2 : ℂ) ^ (404 : Int)).re⌋ : Int).emod 437 = 256 := by
    have hz : (2 : ℂ) ^ 404 = ((2 ^ 404 : Nat) : ℂ) := by norm_num [Nat.cast_pow]
    rw [zpow_ofNat _ 404, hz, Complex.natCast_re, Int.floor_natCast]
    decide
  have h2b : (⌊((2 : ℂ) ^ (202 : Int)).re⌋ : Int).emod 437 = 16 := by
    have hz : (2 : ℂ) ^ 202 = ((2 ^ 202 : Nat) : ℂ) := by norm_num [Nat.cast_pow]
    rw [zpow_ofNat _ 202, hz, Complex.natCast_re, Int.floor_natCast]
    decide
  interval_cases m <;> interval_cases pass <;> interval_cases a <;>
    norm_num [toI, List.range_succ, hk, hkR, hkF, factors, h219a, h219b, h2a, h2b,
      show Int.fdiv 55 28 = 1 from rfl, show Int.fdiv 1 2 = 0 from rfl,
      show Int.fdiv 3 2 = 1 from rfl, show Int.fdiv 436 2 = 218 from rfl]
  all_goals first
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 1
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 436
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 196
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 136
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 423
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 281
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 256
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 268
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 16
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 355
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 4
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 109
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 2
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 218
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 169
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 181
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 82
    | simpa only [Nat.cast_ofNat, Nat.cast_one, Int.natCast_mod,
        Nat.cast_mul, Nat.cast_pow, one_mul, zpow_natCast] using! hcast 421


private theorem phase_holds :
    SProp'.holds geDefs 64 context (clause 23 geTopReq.requires) := by
  simp [clause, geTopReq, geDefs, SProp'.holds, SExpr.evalF, context, params, dim,
    arrays, ctxOf, natEnv, Ctx.lookupVar, Ctx.lookupArr, Ctx.withVar, CmpOp.rel,
    toN, toI]
  norm_num
  intro b hb i hi lo hlo
  interval_cases lo <;>
    norm_num [List.range_succ, show (4 : Int).toNat = 4 from rfl]
  all_goals
    have hb4 : (⌊(b : ℝ) * 4⌋ : Int) = (b * 4 : Nat) := by
      have he : (b : ℝ) * 4 = ((b * 4 : Nat) : ℝ) := by push_cast; rfl
      rw [he, Int.floor_natCast]
    have hpbase : (⌊(b : ℝ) * 4 * 18 + (i : ℝ) * 2⌋ : Int) =
        (b * 72 + i * 2 : Nat) := by
      have he : (b : ℝ) * 4 * 18 + (i : ℝ) * 2 =
          ((b * 72 + i * 2 : Nat) : ℝ) := by push_cast; ring
      rw [he, Int.floor_natCast]
    simp only [hb4, hpbase, Int.toNat_natCast]
    have hti1 : (((b * 4 : Nat) : Int) + 1).toNat = b * 4 + 1 := by omega
    have hti2 : (((b * 4 : Nat) : Int) + 2).toNat = b * 4 + 2 := by omega
    have hti3 : (((b * 4 : Nat) : Int) + 3).toNat = b * 4 + 3 := by omega
    have hpi1 : (((b * 72 + i * 2 : Nat) : Int) + 1).toNat =
        b * 72 + i * 2 + 1 := by omega
    try rw [hti1]
    rw [hti2]
    try rw [hti3]
    try rw [hpi1]
    have hphase0 := phaseAt_word b i 0 hi (by decide)
    simp only [Nat.add_zero] at hphase0
    first
    | rw [hphase0]
    | rw [phaseAt_word b i 1 hi (by decide)]
    have hz0 := truthAt_zero_source b 0 (by decide)
    simp only [Nat.add_zero] at hz0
    rw [hz0]
    try rw [truthAt_zero_source b 1 (by decide)]
    simp only [integer_column_bit]
    norm_num [phaseWord, columnBit, Int.fdiv]
    have hfloor (z : Int) : (⌊(z : ℝ) * 2⌋ : Int) = z * 2 := by
      have he : (z : ℝ) * 2 = ((z * 2 : Int) : ℝ) := by push_cast; rfl
      rw [he, Int.floor_intCast]
    have hmodmod (x : Int) : (x % 2).emod 2 = x % 2 := Int.emod_emod x 2
    have haddmod (x y : Int) : (x % 2 + y % 2).emod 2 = (x + y) % 2 :=
      (Int.add_emod x y 2).symm
    simp only [hfloor, hmodmod, haddmod]
    ring

private theorem order_guard :
    ∀ t : Nat, t < 76 → (t : Int) = 0 ∨
      (⌊((2 : ℂ) ^ (t : Int)).re⌋ : Int).emod 437 ≠ 1 := by
  have hfin : ∀ t : Fin 76, t.val = 0 ∨ 2 ^ t.val % 437 ≠ 1 := by decide
  intro t ht
  have hp : (⌊((2 : ℂ) ^ (t : Int)).re⌋ : Int) = (2 ^ t : Nat) := by
    have he : (2 : ℂ) ^ (t : Int) = ((2 ^ t : Nat) : ℂ) := by
      rw [zpow_natCast]
      norm_cast
    rw [he, Complex.natCast_re, Int.floor_natCast]
  rw [hp]
  have he : ((2 ^ t : Nat) : Int).emod 437 = ((2 ^ t % 437 : Nat) : Int) :=
    (Int.natCast_mod (2 ^ t) 437).symm
  rw [he]
  have hb : t = 0 ∨ 2 ^ t % 437 ≠ 1 := hfin ⟨t, ht⟩
  exact_mod_cast hb

private theorem requires_of_modular
    (hm : SProp'.holds geDefs 64 context (clause 22 geTopReq.requires)) :
    SProp'.holds geDefs 64 context geTopReq.requires := by
  repeat' apply And.intro
  all_goals first | exact hm | exact phase_holds | skip
  all_goals
    simp [geTopReq, geDefs, SProp'.holds, SExpr.evalF, context, params, dim,
      arrays, ctxOf, natEnv, Ctx.lookupVar, Ctx.lookupArr, Ctx.withVar, CmpOp.rel,
      toN, toI]
  all_goals norm_num [Int.fdiv, Int.toNat]
  · intro k hk
    exact truth_words_fit k
  · simpa only [Int.natCast_eq_zero, zpow_natCast] using! order_guard
  · intro k hk
    interval_cases k <;> norm_num [Int.emod]
  · intro k hk
    interval_cases k <;> norm_num [Int.emod]

/-- The generated N437 input satisfies every clause of the actual parsed top contract. -/
theorem requires_holds : SProp'.holds geDefs 64 context geTopReq.requires :=
  requires_of_modular modular_holds

#verify_clean requires_holds

end FormalRV.Audit.GidneyEkera2021.TableContractRegression
