import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeLoop2Stage

/-!
# Layout and master label of the framed `gOnePrime`

This module fixes the framed `gOnePrime`'s layout: the record bands of its six calls back to back from `cb`
(`cb2` to `cb6`), the third loop's saved records at `recBase + i·rs`, and the ordering facts its `requires`
states (`OPGeo`). It also defines the master label `oneLab`: the unit's bands holding the dlog, accumulator
and residue words, the third loop's given records holding a reading, clean workspace, and a spectator word
elsewhere.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareLoop1LookupContract (recordStride)

section widths
variable (v : String → Nat)

/-- the second loop's (and its reversal's) record width -/
def l2W : Nat := (v "D" - v "cl") * (v "D" + v "cl" - 2)
/-- the third loop's record width -/
def l3W : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
  (v "W3a" - 2) * (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) +
  v "ell" + 1
/-- the fourth loop's record width -/
def l4W : Nat := v "W4" * (2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ (v "w4" / 2) +
  2 ^ (v "w4" - v "w4" / 2) - v "w4")
/-- the reverse third loop's record width -/
def u3W : Nat := (v "W3a" - 2) * (2 * v "W3b" * (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) +
  5 * v "ell" + 5 + 2 * (2 ^ v "w3" - v "w3" - 1))) + 2 * v "ell" + 2 +
  2 * (2 ^ v "w3" - v "w3" - 1)

/-- the record bases of the six calls -/
def cb2 : Nat := v "cb" + v "W1" * recordStride v
def cb3 : Nat := cb2 v + l2W v
def cb4 : Nat := cb3 v + l3W v
def cb5 : Nat := cb4 v + l4W v
def cb6 : Nat := cb5 v + u3W v
/-- one prime's record width -/
def pW : Nat := v "W1" * recordStride v + l2W v + l3W v + l4W v + u3W v + l2W v

/-- the third loop's saved records per prime, and this prime's base -/
def rs : Nat := (v "W3a" - 2) * v "W3b" + 2
def rb : Nat := v "recBase" + v "i" * rs v

theorem cb6_end : cb6 v + l2W v = v "cb" + pW v := by
  unfold cb6 cb5 cb4 cb3 cb2 pW; omega

end widths

/-! ### The master label -/

/-- the unit's label: the third loop's given records `W` hold the reading `m`; the exponent
register `y`; rail 1 of the dlog register the word `d`; rail 1 of the accumulator's first
`f + 1` cells the word `e`; rail 1 of the residue band the word `r`; the rest of the workspace
and the records of this and later primes clean; the spectator word `z` elsewhere -/
def oneLab (v : String → Nat) (W : List Nat) (z y d e r m : Nat) (q : Nat) : Bool :=
  if q ∈ W then m.testBit (W.idxOf q)
  else if v "expBase" ≤ q ∧ q < v "expBase" + v "m" then y.testBit (q - v "expBase")
  else if v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2) then
    (if (q - v "dlogBase") % 3 = 1 then d.testBit ((q - v "dlogBase") / 3) else false)
  else if v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 2) then
    (if (q - v "accBase") % 3 = 1 ∧ (q - v "accBase") / 3 < v "f" + 1 then
      e.testBit ((q - v "accBase") / 3) else false)
  else if v "resBase" ≤ q ∧ q < v "helpBase" then
    (if (q - v "resBase") % 3 = 1 then r.testBit ((q - v "resBase") / 3) else false)
  else if v "helpBase" ≤ q ∧ q < v "top" then false
  else if v "cb" ≤ q ∧ q < v "cb" + (v "P" - v "i") * pW v then false
  else if rb v ≤ q ∧ q < v "recTop" then false
  else z.testBit q

/-- the ordering facts of the unit's `requires` -/
structure OPGeo (v : String → Nat) : Prop where
  cl2 : 2 ≤ v "cl"
  clD : v "cl" ≤ v "D"
  i_lt : v "i" < v "P"
  exp_dlog : v "expBase" + v "m" ≤ v "dlogBase"
  dlog_acc : v "dlogBase" + 3 * (v "D" + 2) ≤ v "accBase"
  acc_res : v "accBase" + 3 * (v "f" + 2) ≤ v "resBase"
  res_help : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_top : v "addrBase" ≤ v "top"
  top_dim : v "top" ≤ v "dim"
  top_cb : v "top" ≤ v "cb"
  recs_fit : v "cb" + (v "P" - v "i") * pW v ≤ v "recBase"
  rb_top : rb v + rs v ≤ v "recTop"
  recTop_dim : v "recTop" ≤ v "dim"

theorem one_prime_band (v : String → Nat) (h : OPGeo v) :
    v "cb" + pW v ≤ v "cb" + (v "P" - v "i") * pW v := by
  have hi := h.i_lt
  have : 1 ≤ v "P" - v "i" := by omega
  have := Nat.mul_le_mul_right (pW v) this
  omega

end FormalRV.Audit.Gidney2025.OnePrimeFramed
