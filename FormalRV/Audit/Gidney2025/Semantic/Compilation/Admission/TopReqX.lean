import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopReq

/-!
# Gidney2025 admission: the layout facts of the top `requires` beyond `TopNum`

`TopNum` (`TopReq.lean`) decodes the numeric layout the `gidney2025` row states.  Admission also
needs the third and fourth loops' fit: their windows inside the dlog and residue registers, their
addresses and phase products below `top`, and `2 ≤ ell`, `2 ≤ w4`.  Each is one conjunct of the
parsed `requires`, read here the way `top_num` reads its own.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (holds_conj)
open FormalRV.Audit.Gidney2025.TopFramed (trow)

/-- **The loop-fit facts the row's `requires` states.** -/
structure TopNumX (u : String → Nat) : Prop where
  W3aD : u "W3a" * u "w3" ≤ u "D"
  resHelp3 : u "resBase" + 3 * (u "W3b" * u "w3") ≤ u "helpBase"
  w4 : 2 ≤ u "w4"
  ell : 2 ≤ u "ell"
  addrPP3 : u "addrBase" + 2 * u "w3" ≤ u "ppBase"
  addrPP4 : u "addrBase" + u "w4" ≤ u "ppBase"
  ppTop3 : u "ppBase" + 2 ^ (2 * u "w3") ≤ u "top"
  ppTop4 : u "ppBase" + 2 ^ u "w4" ≤ u "top"
  resAddr4 : u "resBase" + 3 * (u "W4" * u "w4") ≤ u "addrBase"

theorem top_numX (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs FL c trow.requires) : TopNumX u := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have H (j : Nat) := holds_conj gDefs FL c j _ hr
  exact
  { W3aD := le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (VC "W3a") (VC "w3")) (VC "D") (H 7)
    resHelp3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_mul_nat _ _ _ _ _ _ _ (VC "W3b") (VC "w3"))))
      (VC "helpBase") (H 8)
    w4 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w4") (H 21)
    ell := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "ell") (H 22)
    addrPP3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 2) (VC "w3"))) (VC "ppBase") (H 41)
    addrPP4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase") (VC "w4"))
      (VC "ppBase") (H 42)
    ppTop3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (evalF_mul_nat _ _ _ _ _ _ _ (L 2) (VC "w3")))) (VC "top") (H 44)
    ppTop4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w4"))) (VC "top") (H 45)
    resAddr4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_mul_nat _ _ _ _ _ _ _ (VC "W4") (VC "w4"))))
      (VC "addrBase") (H 54) }

#verify_clean top_numX

end FormalRV.Audit.Gidney2025.Compilation.Admission
