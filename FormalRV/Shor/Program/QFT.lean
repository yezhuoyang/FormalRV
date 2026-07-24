/-
  FormalRV.Shor.Program.QFT — the detailed (gate-level) inverse-QFT sub-program.

  This is the DECOMPOSITION of the high-level `iqft` op used by `orderFindingProgram`: the
  standard inverse-QFT circuit on `m` qubits — a Hadamard on each qubit interleaved with
  controlled phase rotations, followed by bit-reversal swaps. Parametric in `m` (symbolic).

  Auditability layer: this shows *what `iqft` means* as gates. Proving `iqftProgram m` denotes
  the same unitary as the repo's verified QFT is the next refinement (not done here).
-/
import FormalRV.ShorLanguage.Syntax

namespace FormalRV.Shor.Program

open FormalRV.ShorLanguage NatExpr

/-- Inverse QFT on `m` qubits (detailed): for each qubit `j`, a Hadamard then controlled phase
    rotations `R_{k-j+1}` from every higher qubit `k`; then bit-reversal swaps. Renders as:

        for j in 0 ..< m do
          H(j)
          for k in j + 1 ..< m do
            cR(ctrl=k, targ=j, 2π/2^(k - j + 1))
        // bit-reversal:
        for j in 0 ..< m/2 do
          swap(j, m - 1 - j)
-/
def iqftProgram (m : NatExpr) : ShorProg :=
  (.forRange "j" (lit 0) m
      (.h (var "j") ⨾
       .forRange "k" (add (var "j") (lit 1)) m
         (.cRot (var "k") (var "j") (add (sub (var "k") (var "j")) (lit 1)))))
  ⨾ .note "bit-reversal:"
  ⨾ .forRange "j" (lit 0) (div m (lit 2)) (.swap (var "j") (sub (sub m (lit 1)) (var "j")))

end FormalRV.Shor.Program
