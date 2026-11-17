import FormalRV.Audit.AliceBob.Semantic.OnePrime.Loop4Call

/-!
# The fourth loop on the master label of `abOnePrime`, for a residue below `2^ell`

At the callee valuation `w4v' v` (`Loop4Call`) the fourth loop's canonical member of a label reads
`ell` cells of the residue rail, where Gidney2025's reads `ell + 1`. For a residue word below
`2^ell` the master label's canonical residue word is its residue word (`canon4_res'`), its region
words are its residue and accumulator words (`words4_lab'`), and the loop's member label at the
canonical member, with accumulator `A`, is the master label holding `A` (`l4_lab'`).

These are Gidney2025's `canon4_res`, `canon4_acc` and `l4_lab` (`Labels/OnePrimeLab5`) at `w4v' v`.
They are obtained from those statements at `w4v v`: the loop's label `lab0`, its spectator word
`zr`, the canonical word of the whole register and the canonical accumulator word do not read
`ell`, and a word below `2^ell` has the same first `ell` and first `ell + 1` bits.

The statements at `w4v v` take Gidney2025's relation `L4Rel v (w4v v) W`. That relation reads the
layout and `0 < W4` only, not the bound of `ell` against `W4*w4` (`l4Rel_w4v`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareLoop4StepCoherent (lab0)
open HoareLoop4StepCells (zr)

/-- Gidney2025's relation between the fourth loop's call values `w4v v` and the unit's, from the
layout facts it states: no bound of `ell` against `W4*w4` enters -/
theorem l4Rel_w4v (v : String → Nat) (W : List Nat) (hW4 : 0 < v "W4")
    (hpad : v "resBase" + 3 * (v "W4" * v "w4") ≤ v "top")
    (hap : v "addrBase" + v "w4" ≤ v "ppBase") (hpt : v "ppBase" + 2 ^ v "w4" ≤ v "top")
    (hW : ∀ q ∈ W, (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v)) :
    L4Rel v (w4v v) W :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hW4, hpad, hap, hpt, hW⟩

section labels
variable (v : String → Nat) (W : List Nat) (h : OPGeo v) (R : L4Rel v (w4v v) W)
  (hl : 1 ≤ v "ell") (z y d : Nat)
include h R hl

/-- the master label's canonical residue word at `ell - 1` is its residue word, when that word
is below `2^ell` -/
theorem canon4_res' (e py k : Nat) (hpy : py < 2 ^ v "ell") :
    (canon4 (w4v' v) (oneLab v W z y d e py k)).2.1 = py := by
  have e0 := canon4_res v (w4v v) W h R z y d e py k
    (lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < v "ell"
  · have e1 : ((canon4 (w4v v) (oneLab v W z y d e py k)).2.1).testBit c = _ :=
      testBit_bitWord _ _ _ (show c < v "ell" + 1 by omega)
    rw [e0] at e1
    rw [e1]
    exact testBit_bitWord _ _ _ (show c < v "ell" - 1 + 1 by omega)
  · have hlt : (canon4 (w4v' v) (oneLab v W z y d e py k)).2.1 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _)
        (Nat.pow_le_pow_right (by norm_num) (show v "ell" - 1 + 1 ≤ c by omega))
    rw [Nat.testBit_lt_two_pow hlt,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the master label's region words at `ell - 1` are its residue and accumulator words -/
theorem words4_lab' (e py k : Nat) (hpy : py < 2 ^ v "ell") (he : e < 2 ^ (v "f" + 1)) :
    words4 (w4v' v) (oneLab v W z y d e py k) = (py, e) :=
  Prod.ext (canon4_res' v W h R hl z y d e py k hpy) (canon4_acc v (w4v v) W h R z y d e py k he)

/-- the fourth loop's member label at `ell - 1`, at the master label's canonical member and with
accumulator `A`, is the master label holding `A` -/
theorem l4_lab' (e py k A : Nat) (hpy : py < 2 ^ v "ell") (q : Nat) (hq : q < v "dim") :
    lab0 (w4v' v) (zr (w4v' v) (canon4 (w4v' v) (oneLab v W z y d e py k)).1) A
        (canon4 (w4v' v) (oneLab v W z y d e py k)).2.1 q = oneLab v W z y d A py k q := by
  have hpy' : py < 2 ^ (v "ell" + 1) :=
    lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have e1 := l4_lab v (w4v v) W h R z y d e py k A hpy' q hq
  rw [canon4_res v (w4v v) W h R z y d e py k hpy'] at e1
  rw [canon4_res' v W h R hl z y d e py k hpy]
  exact e1

end labels

#verify_clean l4Rel_w4v
#verify_clean canon4_res'
#verify_clean words4_lab'
#verify_clean l4_lab'

end FormalRV.Audit.AliceBob.Semantic.OnePrime
