import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqVal
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeValues

/-!
# Source values of the words the `abOnePrime` body computes

This module identifies the residue the third loop writes with the source's `resAt` (`py3_value`), under
the source's value facts `OPVal` and the unit's scalar facts `ABNum`. It follows Gidney2025's
`OnePrimeValues`, whose words `dAf`, `dAf1`, value facts `OPVal` and first-loop value `D1_value` it uses
as they are: the first loop is `gOnePrime`'s, and `D1_value` takes no fact of the unit's `requires`.

The third loop reads the low `W3a*w3` bits of the dlog rail and writes the generator raised to that
word, modulo the prime (`oldN`). The power law of the `requires` is stated at the reduced word modulo
`2^cl`. `py3_value` therefore holds for every word `d` on the rail whose low `W3a*w3` bits are the
reduced word `E2 y` modulo `2^cl`; the window bound `E2_window` makes the law's outer reduction the
identity.

Gidney2025's `py3_value` is the case `d = E2 y`. That case needs `W3a*w3 ≤ cl`, the bound `ABNum` does
not have: under it the low `W3a*w3` bits of `E2 y` are `E2 y` modulo `2^cl` (`E2_low`). At
`W3a*w3 = cl + 1` bit `cl` of `E2 y` is the first quotient bit of the reduction, and the hypothesis is
met by the word in which that bit is exchanged with a zero bit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open HoareUnloop3Coherent (oldN)

/-- the reduced word modulo `2^cl` fits the third loop's window -/
theorem E2_window (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (y : Nat)
    (hy : y < 2 ^ v "m") (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) :
    E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y % 2 ^ v "cl" < 2 ^ (v "W3a" * v "w3") := by
  unfold E2
  rw [hD1]
  exact Vv.pyl2 _ (Vv.dla y hy)

/-- under `W3a*w3 ≤ cl` the low `W3a*w3` bits of the reduced word are the word modulo `2^cl` -/
theorem E2_low (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (y : Nat)
    (hy : y < 2 ^ v "m") (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y)
    (h3 : v "W3a" * v "w3" ≤ v "cl") :
    E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y % 2 ^ (v "W3a" * v "w3") =
      E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y % 2 ^ v "cl" := by
  have hw := E2_window TB v aenv Vv y hy hD1
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h3), Nat.mod_eq_of_lt hw]

/-- the third loop's residue is `resAt(i, y)`, at a dlog word whose low `W3a*w3` bits are the
reduced word modulo `2^cl` -/
theorem py3_value (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (N : ABNum v)
    (y : Nat) (hy : y < 2 ^ v "m") (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) (d : Nat)
    (hd : d % 2 ^ (v "W3a" * v "w3") =
      E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y % 2 ^ v "cl") :
    oldN TB (v "w3") (v "i") d (v "W3a" - 2) =
      TB.gr (v "i") ^ dAf1 TB v y % TB.pr (v "i") := by
  have e := pyl3_low Vv _ (Vv.dla y hy)
  unfold oldN
  rw [show (v "W3a" - 2 + 2) * v "w3" = v "W3a" * v "w3" by
    have := N.W3a2; congr 1; omega, hd]
  unfold E2
  rw [hD1]
  exact e

#verify_clean E2_low
#verify_clean py3_value

end FormalRV.Audit.AliceBob.Semantic.OnePrime
