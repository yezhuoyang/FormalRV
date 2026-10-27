import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunways

/-!
# The word arithmetic of `gePrepareRunways`

This module parses the `gePrepareRunways` gadget of `GE2021.prog` (`rwPrep`) and composes its two
callees' rows only: the `cosetPrepFromZero` row prepares the padded coset of `k` in binary, and the
`geInsertRunways` row inserts every runway into each coset branch. The two uniform indices merge into
one: branch `t` has coset seed `t mod 2^cm` and runway digits `t / 2^cm` (`prOutN`, `pr_action`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gePrepareRunways` from its two callees' rows only

The `cosetPrepFromZero` row prepares the padded coset of `k` in binary; the `geInsertRunways`
row inserts every runway into each coset branch. The two uniform indices merge into one. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open CxGenvCongr FormalRV.QParamSpec.QParamSpec.DefCongr
open GEFullStatePilot GEWordContract

qparmspec_def rwPrep from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gePrepareRunways"

/-! ### Words -/

/-- the admitted input: the register's value area, accumulator and work band clear -/
def prZ0N (bits cm gSep reg acc add z : Nat) : Nat :=
  setRegN (prepZeroN (bits + cm) reg acc add z) reg ((bits + gSep - 1) / gSep * (gSep + cm)) 0

/-- branch `t`: coset seed `t mod 2^cm`, runway digits `t / 2^cm` -/
def prOutN (bits cm gSep N k reg acc add z t : Nat) : Nat :=
  setRegN (prepZeroN (bits + cm) reg acc add z) reg ((bits + gSep - 1) / gSep * (gSep + cm))
    (rwEncN gSep cm ((bits + gSep - 1) / gSep) (k + t % 2 ^ cm * N) (t / 2 ^ cm))

structure PrGeom (dim bits cm gSep N Ninv k reg acc add : Nat) : Prop where
  hcm : 0 < cm
  hcg : cm < gSep
  hb : 0 < bits
  hk : k < N
  hodd : N % 2 = 1
  hN : N < 2 ^ bits
  hinv : N * Ninv % 2 ^ (bits + cm) = 1
  hNi : Ninv < 2 ^ (bits + cm)
  hra : reg + (bits + gSep - 1) / gSep * (gSep + cm) ≤ acc
  hac : acc + bits + cm ≤ add
  hfit : add + bits + cm + 1 ≤ dim

/-- coset branch `j`, before the runways -/
def prYN (bits cm gSep N k reg acc add z j : Nat) : Nat :=
  setRegN (prZ0N bits cm gSep reg acc add z) reg (bits + cm) (k + j * N)

section PrWords

variable {dim bits cm gSep N Ninv k reg acc add : Nat}
  (G : PrGeom dim bits cm gSep N Ninv k reg acc add)
include G

theorem pr_PL : bits + cm ≤ (bits + gSep - 1) / gSep * (gSep + cm) := by
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  have : (bits + gSep - 1) / gSep * (gSep + cm) =
    (bits + gSep - 1) / gSep * gSep + (bits + gSep - 1) / gSep * cm := by ring
  have : cm ≤ (bits + gSep - 1) / gSep * cm := Nat.le_mul_of_pos_left _ hb.2.2
  omega

theorem pr_clean (z : Nat) :
    prepZeroN (bits + cm) reg acc add (prZ0N bits cm gSep reg acc add z) =
      prZ0N bits cm gSep reg acc add z := by
  have hPL := pr_PL G; have hra := G.hra; have hac := G.hac
  apply Nat.eq_of_testBit_eq; intro q
  unfold prZ0N prepZeroN
  simp only [testBit_setRegN, Nat.zero_testBit]
  split_ifs <;> first | rfl | omega

theorem pr_coset_lt {j : Nat} (hj : j < 2 ^ cm) : k + j * N < 2 ^ (bits + cm) := by
  have hk := G.hk; have hN := G.hN
  have : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul, Nat.one_mul] at this
  have h2 : 2 ^ cm * N < 2 ^ cm * 2 ^ bits := Nat.mul_lt_mul_of_pos_left hN (Nat.two_pow_pos _)
  rw [pow_add, Nat.mul_comm (2 ^ bits)]
  have : N ≤ 2 ^ cm * N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem pr_ir_clean (z j : Nat) :
    irI0N bits cm gSep reg add (prYN bits cm gSep N k reg acc add z j) =
      prYN bits cm gSep N k reg acc add z j := by
  have hPL := pr_PL G; have hra := G.hra; have hac := G.hac
  apply Nat.eq_of_testBit_eq; intro q
  unfold irI0N prYN prZ0N prepZeroN
  simp only [testBit_setRegN, Nat.zero_testBit]
  split_ifs <;> first | rfl | omega

theorem pr_out (z j t : Nat) (hj : j < 2 ^ cm) :
    irStateN bits cm gSep reg add (prYN bits cm gSep N k reg acc add z j) t
        ((bits + gSep - 1) / gSep - 1) =
      prOutN bits cm gSep N k reg acc add z (j + 2 ^ cm * t) := by
  have hPL := pr_PL G
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  unfold irStateN
  rw [pr_ir_clean G, rwPart_top hb.2.2]
  unfold prYN prOutN prZ0N
  rw [getRegN_setRegN_same, Nat.mod_eq_of_lt (pr_coset_lt G hj),
    setRegN_setRegN_sub hPL, setRegN_setRegN_same,
    show (j + 2 ^ cm * t) % 2 ^ cm = j by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj],
    show (j + 2 ^ cm * t) / 2 ^ cm = t by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add]]

end PrWords

/-- the two rows compose to the prepared runway cosets -/
theorem pr_action {dim bits cm gSep N Ninv k reg acc add : Nat}
    (G : PrGeom dim bits cm gSep N Ninv k reg acc add) {C₁ C₂ : BaseCom dim}
    (p1 : PairAction C₁ (fun z ↦ prepZeroN (bits + cm) reg acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) reg acc add z) reg (bits + cm) (k + j * N))))
    (p2 : PairAction C₂ (fun z ↦ irI0N bits cm gSep reg add z) (irOut dim bits cm gSep reg add)) :
    PairAction (Com.useq C₁ C₂) (fun z ↦ prZ0N bits cm gSep reg acc add z)
      (fun z ↦ hadS ((bits + gSep - 1) / gSep * cm) •
        ∑ t ∈ Finset.range (2 ^ ((bits + gSep - 1) / gSep * cm)),
          word dim (prOutN bits cm gSep N k reg acc add z t)) := by
  have hPL := pr_PL G; have hra := G.hra; have hac := G.hac; have hfit := G.hfit
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  have hZ : ∀ z, z < 2 ^ dim → prZ0N bits cm gSep reg acc add z < 2 ^ dim := fun z hz ↦ by
    unfold prZ0N prepZeroN
    exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega))
      (by omega)
  have q1 := ((p1.precomp (fun z ↦ prZ0N bits cm gSep reg acc add z) hZ).congr_inp
    (fun z _ ↦ pr_clean G z)).congr
    (out' := fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
      word dim (irI0N bits cm gSep reg add (prYN bits cm gSep N k reg acc add z j)))
    (fun z _ ↦ by
      beta_reduce; rw [pr_clean G z]
      simp only [pr_ir_clean G]; rfl)
  have q := PairAction.seqSum (hadS cm) (2 ^ cm) (fun z j ↦ prYN bits cm gSep N k reg acc add z j)
    q1 p2 (fun z j hz _ ↦ setRegN_lt (hZ z hz) (by omega))
  refine q.congr (fun z _ ↦ ?_)
  beta_reduce
  unfold irOut
  have hsplit : (bits + gSep - 1) / gSep * cm = cm + ((bits + gSep - 1) / gSep - 1) * cm := by
    obtain ⟨Q, hQ⟩ : ∃ Q, (bits + gSep - 1) / gSep = Q + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hb.2.2).symm⟩
    rw [hQ, Nat.add_sub_cancel]; ring
  conv_rhs =>
    rw [hsplit, pow_add, ← hadS_add,
      ← smul_smul (hadS cm) (hadS (((bits + gSep - 1) / gSep - 1) * cm)),
      ← sum_mixed (M := Vec dim) (fun u ↦ word dim (prOutN bits cm gSep N k reg acc add z u))
        (2 ^ cm) (2 ^ (((bits + gSep - 1) / gSep - 1) * cm)),
      Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [pr_out G z j t (Finset.mem_range.mp hj)]

end GERunway

#verify_clean GERunway.pr_action
