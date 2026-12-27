import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareExponentTableValue
import FormalRV.Shor.EkeraHastad.OffsetReduction
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder

/-!
# Straddled exponent windows and their public modular label

This module treats exponent windows whose bits carry per-bit logical weights: a window may straddle the
boundary between the two exponent registers, and windows past the end of the second register carry
weight zero. It proves that the product of the selected factors is the public modular label
(`straddled_register_product`, `straddled_register_product_signed`), that the factor is invertible and
the second pass clears (`factorS_inverse`, `second_pass_clears_S`), and evaluates the source defines
of the straddled factor (`StraddleDefs`, `e1_value`, `e2_value`, `offset_value`, `factorS_value`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent

open Finset
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QftInv
open FormalRV.Shor.WindowedArith
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.GidneyEkera2021.HoareWindowValue
open FormalRV.Audit.GidneyEkera2021.HoareExponentTableValue

/-- The first register's weight carried by window `m`'s address `e`: address bit `i` is
exponent wire `m*w+i`, which weighs `2^(nA-1-p)` when `p < nA`. -/
def e1WordN (w nA m e : Nat) : Nat :=
  ∑ i ∈ range w, if m * w + i < nA then bitN e i * 2 ^ (nA - 1 - (m * w + i)) else 0

/-- The second register's weight: wire `p` with `nA ≤ p < nE` weighs `2^(nE-1-p)`. -/
def e2WordN (w nA nE m e : Nat) : Nat :=
  ∑ i ∈ range w, if m * w + i < nA then 0
    else if m * w + i < nE then bitN e i * 2 ^ (nE - 1 - (m * w + i)) else 0

/-- Ekerå's offset exponent `f(N) = (N − 1)/2 − 2^(2·nA − nE)` (ePrint 2017/1122, App. A.2):
the second base is `g^{f(N)}`, and `2·nA − nE = ehM` for registers of widths `nA = ehL + ehM`
and `nE − nA = ehL`. -/
def offsetExpN (N nA nE : Nat) : Nat := (N - 1) / 2 - 2 ^ (2 * nA - nE)

/-- The parsed `geFactor`: `g` to the first-register weight times `gInv^{f(N)}` to the second. -/
def factorSN (N g gInv w nA nE m e : Nat) : Nat :=
  g ^ e1WordN w nA m e * gInv ^ (offsetExpN N nA nE * e2WordN w nA nE m e) % N

theorem bitN_div (x i : Nat) : bitN x i = x / 2 ^ i % 2 := by
  unfold bitN
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

/-- A number below `2^n` is the sum of its bits. -/
theorem sum_bits (n x : Nat) : ∑ q ∈ range n, bitN x q * 2 ^ q = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, bitN_div, Nat.mul_comm (2 ^ n)]

/-- The same sum read high-first. -/
theorem sum_bits_rev (n x : Nat) :
    ∑ p ∈ range n, bitN x (n - 1 - p) * 2 ^ (n - 1 - p) = x % 2 ^ n := by
  rw [← sum_bits n x]
  exact sum_range_reflect (fun q ↦ bitN x q * 2 ^ q) n

/-- A double sum over windows and their bits is one sum over the wires. -/
theorem sum_windows (w M : Nat) (f : Nat → Nat) :
    ∑ j ∈ range M, ∑ i ∈ range w, f (j * w + i) = ∑ p ∈ range (M * w), f p := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem window_bit (w X j i : Nat) (hi : i < w) :
    bitN (window w X j) i = bitN X (j * w + i) := by
  unfold bitN
  rw [Shor.WindowedCircuit.window_testBit w X j i hi]

/-- The first-register weights of all windows add to the first register's reversed value. -/
theorem sum_e1 (w nA M X : Nat) (hnA : nA ≤ M * w) :
    ∑ j ∈ range M, e1WordN w nA j (window w X j) =
      ∑ p ∈ range nA, bitN X p * 2 ^ (nA - 1 - p) := by
  have h1 : ∀ j ∈ range M, e1WordN w nA j (window w X j) =
      ∑ i ∈ range w, (fun p ↦ if p < nA then bitN X p * 2 ^ (nA - 1 - p) else 0)
        (j * w + i) := by
    intro j _
    apply sum_congr rfl
    intro i hi
    rw [window_bit w X j i (mem_range.mp hi)]
  rw [sum_congr rfl h1,
    sum_windows w M (fun p ↦ if p < nA then bitN X p * 2 ^ (nA - 1 - p) else 0),
    ← Nat.add_sub_cancel' hnA, sum_range_add,
    sum_congr rfl (fun p hp ↦ ite_eq_left (mem_range.mp hp))]
  have hz : ∀ r ∈ range (M * w - nA), (if nA + r < nA then bitN X (nA + r) *
      2 ^ (nA - 1 - (nA + r)) else 0) = 0 := fun r _ ↦ ite_eq_right (by omega)
  rw [sum_congr rfl hz]
  simp

/-- The second-register weights of all windows add to the second register's reversed value. -/
theorem sum_e2 (w nA nb M X : Nat) (hn : nA + nb ≤ M * w) :
    ∑ j ∈ range M, e2WordN w nA (nA + nb) j (window w X j) =
      ∑ q ∈ range nb, bitN X (nA + q) * 2 ^ (nb - 1 - q) := by
  have h1 : ∀ j ∈ range M, e2WordN w nA (nA + nb) j (window w X j) =
      ∑ i ∈ range w, (fun p ↦ if p < nA then 0 else if p < nA + nb then
        bitN X p * 2 ^ (nA + nb - 1 - p) else 0) (j * w + i) := by
    intro j _
    apply sum_congr rfl
    intro i hi
    rw [window_bit w X j i (mem_range.mp hi)]
  rw [sum_congr rfl h1,
    sum_windows w M (fun p ↦ if p < nA then 0 else if p < nA + nb then
      bitN X p * 2 ^ (nA + nb - 1 - p) else 0),
    ← Nat.add_sub_cancel' hn, sum_range_add, sum_range_add]
  have hlow : ∀ p ∈ range nA, (if p < nA then 0 else if p < nA + nb then
      bitN X p * 2 ^ (nA + nb - 1 - p) else 0) = 0 := fun p hp ↦
    ite_eq_left (mem_range.mp hp)
  have hmid : ∀ q ∈ range nb, (if nA + q < nA then 0 else if nA + q < nA + nb then
      bitN X (nA + q) * 2 ^ (nA + nb - 1 - (nA + q)) else 0) =
      bitN X (nA + q) * 2 ^ (nb - 1 - q) := by
    intro q hq
    have := mem_range.mp hq
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2
    omega
  have hhigh : ∀ r ∈ range (M * w - (nA + nb)), (if nA + nb + r < nA then 0
      else if nA + nb + r < nA + nb then
        bitN X (nA + nb + r) * 2 ^ (nA + nb - 1 - (nA + nb + r)) else 0) = 0 := by
    intro r _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [sum_congr rfl hlow, sum_congr rfl hmid, sum_congr rfl hhigh]
  simp

/-- The packed physical exponent word: the reversed first register, then the reversed second. -/
theorem packed_e1 (nA nb a b : Nat) (ha : a < 2 ^ nA) :
    ∑ p ∈ range nA, bitN (revN nA a + 2 ^ nA * revN nb b) p * 2 ^ (nA - 1 - p) = a := by
  have hbit : ∀ p ∈ range nA, bitN (revN nA a + 2 ^ nA * revN nb b) p * 2 ^ (nA - 1 - p) =
      bitN a (nA - 1 - p) * 2 ^ (nA - 1 - p) := by
    intro p hp
    have hp' := mem_range.mp hp
    unfold bitN
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (revN_lt nA a), ite_eq_left hp',
      testBit_revN nA a p hp']
  rw [sum_congr rfl hbit, sum_bits_rev, Nat.mod_eq_of_lt ha]

theorem packed_e2 (nA nb a b : Nat) (hb : b < 2 ^ nb) :
    ∑ q ∈ range nb, bitN (revN nA a + 2 ^ nA * revN nb b) (nA + q) * 2 ^ (nb - 1 - q) = b := by
  have hbit : ∀ q ∈ range nb, bitN (revN nA a + 2 ^ nA * revN nb b) (nA + q) *
      2 ^ (nb - 1 - q) = bitN b (nb - 1 - q) * 2 ^ (nb - 1 - q) := by
    intro q hq
    have hq' := mem_range.mp hq
    unfold bitN
    rw [Nat.add_comm (revN nA a), Nat.testBit_two_pow_mul_add _ (revN_lt nA a),
      ite_eq_right (show ¬ nA + q < nA by omega), show nA + q - nA = q by omega,
      testBit_revN nb b q hq']
  rw [sum_congr rfl hbit, sum_bits_rev, Nat.mod_eq_of_lt hb]

/-- The factors selected by all windows of the packed word multiply to the public label
`g^a · gInv^{f(N)·b}`, for any window count covering both registers. -/
theorem straddled_register_product (N g gInv w nA nb M a b : Nat)
    (hcover : nA + nb ≤ M * w) (ha : a < 2 ^ nA) (hb : b < 2 ^ nb) :
    (∏ j ∈ range M, factorSN N g gInv w nA (nA + nb) j
      (window w (revN nA a + 2 ^ nA * revN nb b) j)) % N =
      (g ^ a * gInv ^ (offsetExpN N nA (nA + nb) * b)) % N := by
  set X := revN nA a + 2 ^ nA * revN nb b
  have hprod : (∏ j ∈ range M, factorSN N g gInv w nA (nA + nb) j (window w X j)) % N =
      (∏ j ∈ range M, g ^ e1WordN w nA j (window w X j) *
        gInv ^ (offsetExpN N nA (nA + nb) * e2WordN w nA (nA + nb) j (window w X j))) % N := by
    unfold factorSN
    exact (Finset.prod_nat_mod _ _ _).symm
  rw [hprod, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← mul_sum,
    sum_e1 w nA M X (by omega), sum_e2 w nA nb M X hcover,
    packed_e1 nA nb a b ha, packed_e2 nA nb a b hb]

/-- The public label of the offset base: `g^a · gInv^{((pq−1)/2 − s)·b}` is `u^{a − d·b}`, `d` the
short logarithm `(p − 1)/2 + (q − 1)/2 − s`. -/
theorem public_offset_label_cast (g gInv p q s a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hs : s ≤ (p - 1) / 2 + (q - 1) / 2) :
    (((g ^ a * gInv ^ (((p * q - 1) / 2 - s) * b)) % (p * q) : Nat) : ZMod (p * q)) =
      ((ZMod.unitOfCoprime g hg ^
        ((a : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - s : Nat) : ℤ) * b) : (ZMod (p * q))ˣ) :
          ZMod (p * q)) := by
  let u := ZMod.unitOfCoprime g hg
  have hu : (u : ZMod (p * q)) = (g : ZMod (p * q)) := by simp [u]
  have hi : (gInv : ZMod (p * q)) = ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) :=
    natural_inverse_eq_unit_inverse (p * q) g gInv hg hInv
  have he := congrArg (fun v : (ZMod (p * q))ˣ ↦ (v : ZMod (p * q)))
    (FormalRV.Shor.EkeraHastad.OffsetReduction.public_offset_product_eq_integer_power
      g p q s a b hp hq hpq hp2 hq2 hg hs)
  calc
    (((g ^ a * gInv ^ (((p * q - 1) / 2 - s) * b)) % (p * q) : Nat) : ZMod (p * q)) =
        (g : ZMod (p * q)) ^ a * (gInv : ZMod (p * q)) ^ (((p * q - 1) / 2 - s) * b) := by simp
    _ = ((u ^ a * (u ^ ((p * q - 1) / 2 - s))⁻¹ ^ b : (ZMod (p * q))ˣ) : ZMod (p * q)) := by
      simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, hu, ← hi, pow_mul]
    _ = _ := he

/-- Capstone: the straddled windows select exactly the EH signed label, `d` Ekerå's short
logarithm `(p − 1)/2 + (q − 1)/2 − 2^(nA − nb)`. -/
theorem straddled_register_product_signed (g gInv p q w nA nb M a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hs : 2 ^ (nA - nb) ≤ (p - 1) / 2 + (q - 1) / 2)
    (hcover : nA + nb ≤ M * w) (ha : a < 2 ^ nA) (hb : b < 2 ^ nb) :
    (((∏ j ∈ range M, factorSN (p * q) g gInv w nA (nA + nb) j
      (window w (revN nA a + 2 ^ nA * revN nb b) j)) % (p * q) : Nat) : ZMod (p * q)) =
      ((ZMod.unitOfCoprime g hg ^
        ((a : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - 2 ^ (nA - nb) : Nat) : ℤ) * b) :
          (ZMod (p * q))ˣ) : ZMod (p * q)) := by
  rw [straddled_register_product (p * q) g gInv w nA nb M a b hcover ha hb,
    show offsetExpN (p * q) nA (nA + nb) = (p * q - 1) / 2 - 2 ^ (nA - nb) by
      unfold offsetExpN; rw [show 2 * nA - (nA + nb) = nA - nb by omega]]
  exact public_offset_label_cast g gInv p q (2 ^ (nA - nb)) a b hp hq hpq hp2 hq2 hg hInv hs

theorem factorS_lt (N g gInv w nA nE m e : Nat) (hN : 0 < N) :
    factorSN N g gInv w nA nE m e < N := Nat.mod_lt _ hN

/-- Swapping the public multiplier and its inverse inverts the factor. -/
theorem factorS_inverse (N g gInv w nA nE m e : Nat) (hInv : (g * gInv) % N = 1 % N) :
    (factorSN N g gInv w nA nE m e * factorSN N gInv g w nA nE m e) % N = 1 % N := by
  have hu : (g : ZMod N) * (gInv : ZMod N) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using! (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hInv
  apply (ZMod.natCast_eq_natCast_iff' _ _ N).mp
  simp only [factorSN, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_one]
  calc (g : ZMod N) ^ e1WordN w nA m e * (gInv : ZMod N) ^ (offsetExpN N nA nE * e2WordN w nA nE m e) *
        ((gInv : ZMod N) ^ e1WordN w nA m e * (g : ZMod N) ^ (offsetExpN N nA nE * e2WordN w nA nE m e)) =
        ((g : ZMod N) * gInv) ^ e1WordN w nA m e *
          ((g : ZMod N) * gInv) ^ (offsetExpN N nA nE * e2WordN w nA nE m e) := by ring
    _ = 1 := by rw [hu, one_pow, one_pow, one_mul]

/-- The second source pass clears the old logical value: it adds the negated inverse. -/
theorem second_pass_clears_S (N g gInv w nA nE m e x : Nat) (hN : 0 < N)
    (hInv : (g * gInv) % N = 1 % N) :
    (x + (N - factorSN N gInv g w nA nE m e) * (factorSN N g gInv w nA nE m e * x % N)) % N =
      0 := by
  have hinv : (factorSN N g gInv w nA nE m e : ZMod N) *
      (factorSN N gInv g w nA nE m e : ZMod N) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using!
      (ZMod.natCast_eq_natCast_iff' _ _ N).mpr (factorS_inverse N g gInv w nA nE m e hInv)
  have hz : ((x + (N - factorSN N gInv g w nA nE m e) *
      (factorSN N g gInv w nA nE m e * x % N) : Nat) : ZMod N) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (factorS_lt _ _ _ _ _ _ _ _ hN).le,
      ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_mul, zero_sub]
    calc
      (x : ZMod N) + -(factorSN N gInv g w nA nE m e : ZMod N) *
          ((factorSN N g gInv w nA nE m e : ZMod N) * x) =
          x - ((factorSN N g gInv w nA nE m e : ZMod N) *
            (factorSN N gInv g w nA nE m e : ZMod N)) * x := by ring
      _ = 0 := by rw [hinv, one_mul, sub_self]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ N).mp hz)

/-! ### The parsed defines, evaluated over any table holding their bodies -/

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (valN_var valN_sub valN_pow valN_mod valN_sum foldl_range_add_eq_sum bit_value_gen valN_fdiv valN_if_lt)

def bitBody : SExpr := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)

def wirePos : SExpr := ((SExpr.var "m").mul (.var "wExp")).add (.var "i")

def e1Body : SExpr :=
  .sum "i" (.var "wExp") (.iteCmp .lt wirePos (.var "nA")
    ((SExpr.app "bit" [.var "e", .var "i"]).mul
      ((SExpr.lit 2).pow (((SExpr.var "nA").sub (.lit 1)).sub wirePos))) (.lit 0))

def e2Body : SExpr :=
  .sum "i" (.var "wExp") (.iteCmp .lt wirePos (.var "nA") (.lit 0)
    (.iteCmp .lt wirePos (.var "nE")
      ((SExpr.app "bit" [.var "e", .var "i"]).mul
        ((SExpr.lit 2).pow (((SExpr.var "nE").sub (.lit 1)).sub wirePos))) (.lit 0)))

def e1Call : SExpr := .app "geE1Word" [.var "wExp", .var "nA", .var "m", .var "e"]
def e2Call : SExpr := .app "geE2Word" [.var "wExp", .var "nA", .var "nE", .var "m", .var "e"]

/-- The parsed body of `define ehOffsetExp(N, m) = (N - 1)//2 - 2^m`. -/
def offsetBody : SExpr :=
  .sub (.fdiv (.sub (.var "N") (.lit 1)) (.lit 2)) (.pow (.lit 2) (.var "m"))

def offsetCall : SExpr :=
  .app "ehOffsetExp" [.var "N", .sub (.mul (.lit 2) (.var "nA")) (.var "nE")]

def factorSBody : SExpr :=
  .mod (((SExpr.var "g").pow e1Call).mul
    ((SExpr.var "gInv").pow (offsetCall.mul e2Call))) (.var "N")

def factorSParams : List String := ["N", "g", "gInv", "wExp", "nA", "nE", "m", "e"]

/-- The lookups a define table must answer to evaluate the straddled factor. -/
structure StraddleDefs (de : DefEnv) : Prop where
  bit : de.find? (fun p => p.1 == "bit") = some ("bit", { params := ["e", "k"], body := bitBody })
  e1 : de.find? (fun p => p.1 == "geE1Word") =
    some ("geE1Word", { params := ["wExp", "nA", "m", "e"], body := e1Body })
  e2 : de.find? (fun p => p.1 == "geE2Word") =
    some ("geE2Word", { params := ["wExp", "nA", "nE", "m", "e"], body := e2Body })
  factor : de.find? (fun p => p.1 == "geFactor") =
    some ("geFactor", { params := factorSParams, body := factorSBody })
  offset : de.find? (fun p => p.1 == "ehOffsetExp") =
    some ("ehOffsetExp", { params := ["N", "m"], body := offsetBody })

theorem e1_value (de : DefEnv) (hd : StraddleDefs de) (F : Nat) (c : Ctx) (args : List SExpr)
    (w nA m e : Nat)
    (hargs : args.map (SExpr.evalF de (F + 2) c) = [(w : ℂ), (nA : ℂ), (m : ℂ), (e : ℂ)]) :
    SExpr.evalF de (F + 3) c (.app "geE1Word" args) = (e1WordN w nA m e : ℂ) := by
  rw [evalF_app_any de (F + 2) c _ _ _ _ hd.e1, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := [("wExp", (w : ℂ)), ("nA", (nA : ℂ)), ("m", (m : ℂ)),
    ("e", (e : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 2) c' e1Body = _
  unfold e1Body
  rw [valN_sum de (F + 2) c' "i" _ _ w (fun i ↦
      if m * w + i < nA then bitN e i * 2 ^ (nA - 1 - (m * w + i)) else 0)
    (valN_var _ _ _ _ _ rfl) ?_, foldl_range_add_eq_sum]
  · rfl
  intro i _
  beta_reduce
  set ci : Ctx := c'.withVar "i" (i : ℂ)
  have x := fun (s : String) (v : Nat) (h : ci.lookupVar s = (v : ℂ)) (fu : Nat) ↦
    valN_var de fu ci s v h
  have hp : ∀ fu, SExpr.evalF de fu ci wirePos = ((m * w + i : Nat) : ℂ) := fun fu ↦
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x "m" m rfl fu) (x "wExp" w rfl fu))
      (x "i" i rfl fu)
  refine valN_if_lt _ _ _ _ _ _ _ (m * w + i) nA _ (hp _) (x "nA" nA rfl _) (fun h ↦ ?_)
    (fun h ↦ ?_)
  · rw [ite_eq_left h]
    exact evalF_mul_nat _ _ _ _ _ _ _
      (bit_value_gen de hd.bit (F + 1) ci _ _ e i (x "e" e rfl _) (x "i" i rfl _))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (x "nA" nA rfl _) (evalF_lit_any _ _ _ _)
          (by omega)) (hp _) (by omega)))
  · rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _

theorem e2_value (de : DefEnv) (hd : StraddleDefs de) (F : Nat) (c : Ctx) (args : List SExpr)
    (w nA nE m e : Nat)
    (hargs : args.map (SExpr.evalF de (F + 2) c) =
      [(w : ℂ), (nA : ℂ), (nE : ℂ), (m : ℂ), (e : ℂ)]) :
    SExpr.evalF de (F + 3) c (.app "geE2Word" args) = (e2WordN w nA nE m e : ℂ) := by
  rw [evalF_app_any de (F + 2) c _ _ _ _ hd.e2, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := [("wExp", (w : ℂ)), ("nA", (nA : ℂ)), ("nE", (nE : ℂ)),
    ("m", (m : ℂ)), ("e", (e : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 2) c' e2Body = _
  unfold e2Body
  rw [valN_sum de (F + 2) c' "i" _ _ w (fun i ↦ if m * w + i < nA then 0
      else if m * w + i < nE then bitN e i * 2 ^ (nE - 1 - (m * w + i)) else 0)
    (valN_var _ _ _ _ _ rfl) ?_, foldl_range_add_eq_sum]
  · rfl
  intro i _
  beta_reduce
  set ci : Ctx := c'.withVar "i" (i : ℂ)
  have x := fun (s : String) (v : Nat) (h : ci.lookupVar s = (v : ℂ)) (fu : Nat) ↦
    valN_var de fu ci s v h
  have hp : ∀ fu, SExpr.evalF de fu ci wirePos = ((m * w + i : Nat) : ℂ) := fun fu ↦
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x "m" m rfl fu) (x "wExp" w rfl fu))
      (x "i" i rfl fu)
  refine valN_if_lt _ _ _ _ _ _ _ (m * w + i) nA _ (hp _) (x "nA" nA rfl _) (fun h ↦ ?_)
    (fun h ↦ ?_)
  · rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _
  · rw [ite_eq_right h]
    refine valN_if_lt _ _ _ _ _ _ _ (m * w + i) nE _ (hp _) (x "nE" nE rfl _) (fun h' ↦ ?_)
      (fun h' ↦ ?_)
    · rw [ite_eq_left h']
      exact evalF_mul_nat _ _ _ _ _ _ _
        (bit_value_gen de hd.bit (F + 1) ci _ _ e i (x "e" e rfl _) (x "i" i rfl _))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (x "nE" nE rfl _) (evalF_lit_any _ _ _ _)
            (by omega)) (hp _) (by omega)))
    · rw [ite_eq_right h']; exact evalF_lit_any _ _ _ _

/-- The parsed offset exponent, when `2·nA − nE` and `(N − 1)/2 − 2^(2·nA − nE)` do not truncate. -/
theorem offset_value (de : DefEnv) (hd : StraddleDefs de) (F : Nat) (c : Ctx) (N nA nE : Nat)
    (hN : 0 < N) (hnE : nE ≤ 2 * nA) (hoff : 2 ^ (2 * nA - nE) ≤ (N - 1) / 2)
    (hNv : c.lookupVar "N" = (N : ℂ)) (hAv : c.lookupVar "nA" = (nA : ℂ))
    (hEv : c.lookupVar "nE" = (nE : ℂ)) :
    SExpr.evalF de (F + 3) c offsetCall = (offsetExpN N nA nE : ℂ) := by
  unfold offsetCall
  rw [evalF_app_any de (F + 2) c _ _ _ _ hd.offset]
  have hm : SExpr.evalF de (F + 2) c (.sub (.mul (.lit 2) (.var "nA")) (.var "nE")) =
      ((2 * nA - nE : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ 2 nA (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hAv))
      (valN_var _ _ _ _ _ hEv) hnE
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, evalF_var_any, hNv, hm]
  set c' : Ctx := { c with vars := [("N", (N : ℂ)), ("m", ((2 * nA - nE : Nat) : ℂ))] ++ c.vars }
  have x := fun (s : String) (v : Nat) (h : c'.lookupVar s = (v : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s v h
  unfold offsetBody offsetExpN
  exact valN_sub _ _ _ _ _ _ _
    (valN_fdiv _ _ _ _ _ _ 2 (valN_sub _ _ _ _ _ _ _ (x "N" N rfl _) (evalF_lit_any _ _ _ _)
      (by omega)) (evalF_lit_any _ _ _ _) (by decide))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x "m" (2 * nA - nE) rfl _)) hoff

theorem factorS_value (de : DefEnv) (hd : StraddleDefs de) (F : Nat) (c : Ctx)
    (args : List SExpr) (N g gInv w nA nE m e : Nat) (hN : 0 < N)
    (hnE : nE ≤ 2 * nA) (hoff : 2 ^ (2 * nA - nE) ≤ (N - 1) / 2)
    (hargs : args.map (SExpr.evalF de (F + 3) c) =
      [(N : ℂ), (g : ℂ), (gInv : ℂ), (w : ℂ), (nA : ℂ), (nE : ℂ), (m : ℂ), (e : ℂ)]) :
    SExpr.evalF de (F + 4) c (.app "geFactor" args) = (factorSN N g gInv w nA nE m e : ℂ) := by
  rw [evalF_app_any de (F + 3) c _ _ _ _ hd.factor, hargs]
  set c' : Ctx := { c with vars := [("N", (N : ℂ)), ("g", (g : ℂ)), ("gInv", (gInv : ℂ)),
    ("wExp", (w : ℂ)), ("nA", (nA : ℂ)), ("nE", (nE : ℂ)), ("m", (m : ℂ)),
    ("e", (e : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 3) c' factorSBody = _
  have hv (name : String) (n : Nat) (hn : c'.lookupVar name = (n : ℂ)) (fu : Nat) :
      SExpr.evalF de fu c' (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
  have h1 : SExpr.evalF de (F + 3) c' e1Call = (e1WordN w nA m e : ℂ) :=
    e1_value de hd F c' _ w nA m e (by simp [c', SExpr.evalF, Ctx.lookupVar])
  have h2 : SExpr.evalF de (F + 3) c' e2Call = (e2WordN w nA nE m e : ℂ) :=
    e2_value de hd F c' _ w nA nE m e (by simp [c', SExpr.evalF, Ctx.lookupVar])
  have h3 : SExpr.evalF de (F + 3) c' offsetCall = (offsetExpN N nA nE : ℂ) :=
    offset_value de hd F c' N nA nE hN hnE hoff (by simp [c', Ctx.lookupVar])
      (by simp [c', Ctx.lookupVar]) (by simp [c', Ctx.lookupVar])
  unfold factorSBody factorSN
  exact valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ _ _ (hv "g" g rfl _) h1)
    (valN_pow _ _ _ _ _ _ _ (hv "gInv" gInv rfl _) (evalF_mul_nat _ _ _ _ _ _ _ h3 h2)))
    (hv "N" N rfl _) hN

#verify_clean sum_bits
#verify_clean sum_bits_rev
#verify_clean sum_windows
#verify_clean window_bit
#verify_clean sum_e1
#verify_clean sum_e2
#verify_clean packed_e1
#verify_clean packed_e2
#verify_clean straddled_register_product
#verify_clean public_offset_label_cast
#verify_clean straddled_register_product_signed
#verify_clean factorS_lt
#verify_clean factorS_inverse
#verify_clean second_pass_clears_S
#verify_clean e1_value
#verify_clean e2_value
#verify_clean offset_value
#verify_clean factorS_value
#verify_clean bitN_div

end FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent
