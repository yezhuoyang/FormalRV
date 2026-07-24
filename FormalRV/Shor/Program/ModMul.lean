/-
  FormalRV.Shor.Program.ModMul — the detailed (gate-level) controlled-modular-multiplication.

  This is the DECOMPOSITION of the high-level `cmul i` op used by `orderFindingProgram`:
  `controlled-U^(2^i)` multiplies the `n`-qubit data register by `a^(2^i) mod N`, controlled by
  phase qubit `i`, via shift-and-add controlled modular additions (accumulate, swap, uncompute).
  Parametric in `n` and `i` (symbolic).

  Auditability layer: this shows *what `cmul i` means* as modular-arithmetic gates. Proving
  `ctrlModMulProgram n i` denotes the repo's verified `f_modmult_circuit_verified_bits …` is the
  next refinement (not done here — the correctness in `Shor.Verification` rides that verified
  family directly).
-/
import FormalRV.ShorLanguage.Syntax

namespace FormalRV.Shor.Program

open FormalRV.ShorLanguage NatExpr

/-- Controlled-`U^(2^i)` = `× a^(2^i) mod N` on the `n`-qubit data register, controlled by phase
    qubit `i` (detailed). Shift-and-add: controlled modular additions of `a^(2^i)·2^j mod N` for
    each data bit `j`, register swap, then uncompute with the modular inverse. Renders as:

        controlled by qubit i:
          // |x⟩|0⟩ → |x⟩|a^(2^i)·x mod N⟩   (shift-and-add):
          for j in 0 ..< n do
            cAddModN(ctrl=j, += a^(2^i)·2^j mod N)
          swap(data, acc)
          // uncompute  ×(a^(2^i))⁻¹ mod N :
          for j in 0 ..< n do
            cAddModN(ctrl=j, += ainv^(2^i)·2^j mod N)
-/
def ctrlModMulProgram (n i : NatExpr) : ShorProg :=
  .ctrlBy i
    (.note "|x⟩|0⟩ → |x⟩|a^(2^i)·x mod N⟩   (shift-and-add):" ⨾
     .forRange "j" (lit 0) n
        (.cAddModN (var "j")
          (mod (mul (pow (var "a") (pow (lit 2) i)) (pow (lit 2) (var "j"))) (var "N"))) ⨾
     .swap (var "data") (var "acc") ⨾
     .note "uncompute  ×(a^(2^i))⁻¹ mod N :" ⨾
     .forRange "j" (lit 0) n
        (.cAddModN (var "j")
          (mod (mul (pow (var "ainv") (pow (lit 2) i)) (pow (lit 2) (var "j"))) (var "N"))))

end FormalRV.Shor.Program
