import FormalRV.QEC.Codes.LiftedProduct.LPChain

/-!
# Lifted-product codes LP(A, A†) for arbitrary lift size and seed

This module exposes the lifted-product generator `code l A rA nA` for any circulant size `l` and
any `rA × nA` polynomial seed `A`, with its check matrices, stabilizers, compiled extraction round
and Stim text (`checkMatrixX`, `checkMatrixZ`, `stabilizers`, `extractionRound`,
`extractionStim`). It proves `code_n`, `n = (rA² + nA²)·l`, and `family_extraction_measures`: for
every parameter choice whose code is well shaped, the compiled round measures exactly the code's
stabilizers. A second member, `lp25` with lift size 5, is checked valid and its extraction verified
(`lp25_valid`, `lp25_extraction_measures`).
-/

set_option maxRecDepth 16384

namespace FormalRV.QEC.Codes.LP

open FormalRV.QEC FormalRV.QEC.Circuit FormalRV.QEC.Algebraic
open FormalRV.Framework.LDPC FormalRV.Framework.PauliSem

/-! ## The arbitrary-parameter generator and its review artifacts -/

/-- The lifted product LP(A, A†) for ARBITRARY lift size `l` and `rA × nA`
    polynomial seed `A` (entries are exponent-support lists in
    F₂[x]/(xˡ+1)). -/
abbrev code (l : Nat) (A : List (List Circ)) (rA nA : Nat) : FormalRV.QEC.CSSCode :=
  liftedProduct l A rA nA

abbrev checkMatrixX (l : Nat) (A : List (List Circ)) (rA nA : Nat) : BoolMat :=
  (code l A rA nA).hx
abbrev checkMatrixZ (l : Nat) (A : List (List Circ)) (rA nA : Nat) : BoolMat :=
  (code l A rA nA).hz

/-- The detailed stabilizer generators for ANY parameters. -/
abbrev stabilizers (l : Nat) (A : List (List Circ)) (rA nA : Nat) : List PauliString :=
  (code l A rA nA).toStabilizers

/-- The compiled extraction round for ANY parameters. -/
abbrev extractionRound (l : Nat) (A : List (List Circ)) (rA nA : Nat) : Round :=
  FormalRV.QEC.CSSCode.extractionRound (code l A rA nA)

/-- Its Stim text. -/
abbrev extractionStim (l : Nat) (A : List (List Circ)) (rA nA : Nat) : String :=
  toStim (Round.ops (extractionRound l A rA nA))

/-- `n = (rA² + nA²)·l` for every parameter choice (definitional). -/
theorem code_n (l : Nat) (A : List (List Circ)) (rA nA : Nat) :
    (code l A rA nA).n = (rA * rA + nA * nA) * l := rfl

/-! ## Semantics for EVERY parameter choice -/

theorem family_extraction_measures (l : Nat) (A : List (List Circ)) (rA nA : Nat)
    (h : (code l A rA nA).well_shaped = true) :
    Round.measuredDataObs
        ((code l A rA nA).n + (code l A rA nA).hx.length
          + (code l A rA nA).hz.length)
        (code l A rA nA).n (extractionRound l A rA nA)
      = (code l A rA nA).toStabilizers :=
  extractionRound_measures_code (code l A rA nA) h

/-! ## A second parameter set (genuine arbitrariness) -/

/-- A different LP member: lift size 5, seed `A = [x⁰, x²]` — `[[25, ·, ·]]`. -/
def lp25 : FormalRV.QEC.CSSCode := code 5 [[[0], [2]]] 1 2

theorem lp25_n : lp25.n = 25 := by decide
theorem lp25_valid : lp25.valid = true := by decide

theorem lp25_extraction_measures :
    Round.measuredDataObs
        (lp25.n + lp25.hx.length + lp25.hz.length)
        lp25.n (FormalRV.QEC.CSSCode.extractionRound lp25)
      = lp25.toStabilizers :=
  extractionRound_measures_code lp25 (by decide)

end FormalRV.QEC.Codes.LP
