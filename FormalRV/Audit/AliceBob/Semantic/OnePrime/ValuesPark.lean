import FormalRV.Audit.AliceBob.Semantic.OnePrime.Values
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ParkBit
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunD

/-!
# The residue the third loop writes between the two swaps

`abOnePrime` runs the third loop on the dlog word `parkBit cl (D + 1) (E2 y)`: the reduced word `E2 y`
with its bit `cl`, the first quotient bit of the reduction, exchanged with the register's top bit
`D + 1` (`ParkBit`). This module shows that the residue the third loop writes at that word is the
source's `resAt` (`py3_park`).

The reduced word is below `2^D` (`E2_lt`, by Gidney2025's `valT_lt`), so its top bit is `0`. The low
`W3a*w3` bits of the exchanged word are then the reduced word modulo `2^cl` (`park_window`): at
`W3a*w3 ≤ cl` the exchange leaves them as they are, and at `W3a*w3 = cl + 1` it puts a `0` on bit `cl`.
These are the two cases of the unit's bound `W3a*w3 ≤ cl + 1` (`ABNum.w3cl`). `py3_park` is
`py3_value` at that word.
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

/-- the reduced word is below `2^D` -/
theorem E2_lt (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (g : OPGeo v)
    (hpc : TB.pr (v "i") - 1 < 2 ^ v "cl") (y : Nat) (hy : y < 2 ^ v "m")
    (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) :
    E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y < 2 ^ v "D" := by
  have hmd : (TB.pr (v "i") - 1) * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D" := by
    have e : 2 ^ v "cl" * 2 ^ (v "D" - v "cl") = 2 ^ v "D" := by
      rw [← pow_add, Nat.add_sub_cancel' g.clD]
    rw [← e]; exact Nat.mul_le_mul_right _ hpc.le
  have hD : D1 v aenv (dAf TB v) y < 2 ^ v "D" := by
    rw [hD1]; exact lt_of_lt_of_le (Vv.dla y hy) hmd
  unfold E2
  exact valT_lt _ _ _ _ hD (by have := g.clD; have := g.cl2; omega) _

/-- the low `W3a*w3` bits of the exchanged word are the reduced word modulo `2^cl` -/
theorem park_window (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v)
    (N : ABNum v) (hpc : TB.pr (v "i") - 1 < 2 ^ v "cl") (y : Nat) (hy : y < 2 ^ v "m")
    (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) :
    parkBit (v "cl") (v "D" + 1) (E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y) %
        2 ^ (v "W3a" * v "w3") =
      E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y % 2 ^ v "cl" := by
  have hE := E2_lt TB v aenv Vv N.geo hpc y hy hD1
  have hE1 : E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y < 2 ^ (v "D" + 1) :=
    hE.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases Nat.lt_or_ge (v "cl") (v "W3a" * v "w3") with h | h
  · have e : v "W3a" * v "w3" = v "cl" + 1 := by have := N.w3cl; omega
    rw [e]
    exact parkBit_top_mod_succ N.geo.clD hE1
  · rw [parkBit_top_mod _ N.geo.clD h]
    exact E2_low TB v aenv Vv y hy hD1 h

/-- the third loop's residue at the exchanged word is `resAt(i, y)` -/
theorem py3_park (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (N : ABNum v)
    (hpc : TB.pr (v "i") - 1 < 2 ^ v "cl") (y : Nat) (hy : y < 2 ^ v "m")
    (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) :
    oldN TB (v "w3") (v "i")
        (parkBit (v "cl") (v "D" + 1) (E2 v aenv (TB.pr (v "i") - 1) (dAf TB v) y))
        (v "W3a" - 2) =
      TB.gr (v "i") ^ dAf1 TB v y % TB.pr (v "i") :=
  py3_value TB v aenv Vv N y hy hD1 _ (park_window TB v aenv Vv N hpc y hy hD1)

#verify_clean park_window
#verify_clean py3_park

end FormalRV.Audit.AliceBob.Semantic.OnePrime
