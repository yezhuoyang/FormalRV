/-
  FormalRV.Shor.CFS.SelectTruncEHModexpSplit — split decoders for the concatenated exponent window of
  the welded two-register EH gate, and per-SUBREGISTER preservation.

  The gate `selectTruncEHModexpOf` carries the two coherent registers `x` (low `nx` bits) and `y` (high
  `ny` bits) in ONE contiguous `(nx+ny)`-bit exponent window `[gidney25Dim, gidney25Dim+nx+ny)`.  The
  two-register IQFT needs to read the two halves SEPARATELY, so we split `decodeExp` into low/high parts
  and prove that BOTH subregisters (not just the combined `decodeExp`) survive the oracle.

  Contents:
    • `decodeExp_split`      — `decodeExp eBase (nx+ny) f = decodeExp eBase nx f + 2^nx · decodeExp
      (eBase+nx) ny f` (little-endian concatenation).
    • `decodeExp_low_eq_mod` / `decodeExp_high_eq_div` — low half `= combined % 2^nx`, high `= /2^nx`.
    • `encode_lt`           — `x < 2^nx`, `y < 2^ny ⇒ x + 2^nx·y < 2^(nx+ny)`.
    • `selectTruncEHModexpOf_x_preserved` / `_y_preserved` — the low `x` and high `y` subregisters of
      the `(x,y)`-seed survive `selectTruncEHModexpOf` (via `_exp_preserved` + the split).

  Reuses `selectTruncEHModexpOf_exp_preserved`, `decodeExp`, `decodeExp_lt`.  No `sorry`/`admit`/
  `native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexp

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-- **Little-endian split of `decodeExp`.**  The concatenated `(nx+ny)`-bit register decodes to the low
    `nx` bits plus `2^nx` times the high `ny` bits. -/
theorem decodeExp_split (eBase nx : Nat) :
    ∀ (ny : Nat) (f : Nat → Bool),
      decodeExp eBase (nx + ny) f
        = decodeExp eBase nx f + 2 ^ nx * decodeExp (eBase + nx) ny f := by
  intro ny
  induction ny with
  | zero =>
      intro f
      rw [Nat.add_zero, show decodeExp (eBase + nx) 0 f = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  | succ p ih =>
      intro f
      rw [show nx + (p + 1) = (nx + p) + 1 by omega]
      simp only [decodeExp]
      rw [ih, show eBase + (nx + p) = (eBase + nx) + p by omega, pow_add]
      split_ifs <;> ring

/-- The low half of the concatenated register: `decodeExp eBase nx f = combined % 2^nx`. -/
theorem decodeExp_low_eq_mod (eBase nx ny : Nat) (f : Nat → Bool) :
    decodeExp eBase nx f = decodeExp eBase (nx + ny) f % 2 ^ nx := by
  rw [decodeExp_split eBase nx ny f, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (decodeExp_lt eBase nx f)]

/-- The high half of the concatenated register: `decodeExp (eBase+nx) ny f = combined / 2^nx`. -/
theorem decodeExp_high_eq_div (eBase nx ny : Nat) (f : Nat → Bool) :
    decodeExp (eBase + nx) ny f = decodeExp eBase (nx + ny) f / 2 ^ nx := by
  rw [decodeExp_split eBase nx ny f, Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx),
      Nat.div_eq_of_lt (decodeExp_lt eBase nx f), Nat.zero_add]

/-- The `(x,y)` encoding `e = x + 2^nx·y` fits the concatenated `(nx+ny)`-bit register. -/
theorem encode_lt (nx ny x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    x + 2 ^ nx * y < 2 ^ (nx + ny) := by
  have hy1 : 1 + y ≤ 2 ^ ny := by omega
  calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
    _ = 2 ^ nx * (1 + y) := by ring
    _ ≤ 2 ^ nx * 2 ^ ny := by gcongr
    _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm

/-- **★ LOW `x`-SUBREGISTER PRESERVED ★.**  The low `nx` bits of the concatenated exponent register —
    the `x` register — survive `selectTruncEHModexpOf` on the `(x,y)`-seed input. -/
theorem selectTruncEHModexpOf_x_preserved (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    decodeExp (gidney25Dim accBits w bits numWin numP) nx
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) = x := by
  rw [decodeExp_low_eq_mod (gidney25Dim accBits w bits numWin numP) nx ny,
      selectTruncEHModexpOf_exp_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t (x + 2 ^ nx * y) s (encode_lt nx ny x y hx hy),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- **★ HIGH `y`-SUBREGISTER PRESERVED ★.**  The high `ny` bits of the concatenated exponent register —
    the `y` register — survive `selectTruncEHModexpOf` on the `(x,y)`-seed input. -/
theorem selectTruncEHModexpOf_y_preserved (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    decodeExp (gidney25Dim accBits w bits numWin numP + nx) ny
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) = y := by
  rw [decodeExp_high_eq_div (gidney25Dim accBits w bits numWin numP) nx ny,
      selectTruncEHModexpOf_exp_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t (x + 2 ^ nx * y) s (encode_lt nx ny x y hx hy),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx, Nat.zero_add]

#verify_clean decodeExp_split
#verify_clean decodeExp_low_eq_mod
#verify_clean decodeExp_high_eq_div
#verify_clean encode_lt
#verify_clean selectTruncEHModexpOf_x_preserved
#verify_clean selectTruncEHModexpOf_y_preserved

end FormalRV.CFS
