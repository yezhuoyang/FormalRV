/-
  FormalRV/Audit/CainXu2026/TwoToffoliOnLP.lean — TWO PARALLEL TOFFOLI GATES ON SIX LOGICAL
  QUBITS, COMPILED AND SCHEDULED, HOSTED BY ONE LIFTED-PRODUCT BLOCK.

  ## Why this program

  Every parallel-PPM figure this repo has quoted (1.53×, 1.40×) comes from `groundPPM 2 3 2 2`, a
  Shor modular multiplier whose seams are *forced sequential* — the schedule cannot show what it can
  do, because there is nothing independent in the workload.  Two Toffoli gates on disjoint logical
  qubits are the opposite: the workload is maximally independent, so it is the honest test of
  whether the verified width-2 scheduler is any good.  It is.

  ⚠ `2.00×` itself is not new — `demoParallel` (`System/PPMListing.lean:276`) already attains it
  on a HAND-WRITTEN pair of measurements.  What is new is attaining it on a compiled gate
  workload, and with it the first `HalvingAchievable` witness that is not a two-statement toy.

  ## The gate, as the paper implements it

  main.tex:495 — "we implement Toffoli gates by distilling high-fidelity `|CCZ⟩` states and
  teleporting them into the computation using logical PPMs".  So one Toffoli is:

    * `useCCZ m₀ m₁ m₂`         — consume one distilled `|CCZ⟩` magic state;
    * three two-body `Z⊗Z` measurements, one per (data, magic) pair;
    * three `correctQ` frame corrections on DEGREE-2 AND-monomials of the outcomes —
      `Z̄_a^{k₁k₂}`, `Z̄_b^{k₀k₂}`, `Z̄_c^{k₀k₁}`.

  The degree-2 monomials are not a modelling choice.  `PPMStmt.correctQ`'s own docstring
  (`PPM/Syntax/Program.lean:95-102`) says they are REQUIRED by degree-3 phase-gate injection:
  "the CCZ-block's residual Pauli fires on `b_i ^^ (m_j ∧ m_k)`, and no outcome-affine (XOR-only)
  frame can express it".  This program is the first thing in the repo that uses them.

  ⚠ SCOPE.  This is the PAULI-frame part of CCZ teleportation.  The `CZ` corrections of the
  standard circuit are Clifford, not Pauli, and are commuted into the Clifford frame
  (`QEC/LatticeSurgery/CliffordFrame.lean`) rather than emitted here.  Nothing below claims the
  program's DENOTATION is `CCZ ⊗ CCZ`; the claims are about well-formedness, the schedule, and the
  block that hosts it.

  ## What is proved, and what the schedule does NOT buy

  `twoToffoliPar` schedules into exactly half as many layers as it has statements (§3), which is the
  scheduler's own hard ceiling (`greedyLayers_length_ge`).  ⚠ That 2× is at the LOGICAL PATCH level.
  It does not survive lowering: `LPNeutralAtomLedger.operation_zone_refuses_two_processor_gadgets`
  shows two concurrent `lpproc` surgery gadgets overflow the operation zone by 672 qubits, and
  main.tex:446 says the architecture measures "one logical operator ... at a time using a single
  surgery gadget".  §5 states that seam rather than hiding it.
-/
import FormalRV.Audit.CainXu2026.LPNeutralAtomLedger
import FormalRV.QEC.Codes.LiftedProduct.LPRingCss
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.QEC.Semantics.PPMLayerCompat
import FormalRV.System.PPMBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.TwoToffoli

open FormalRV.QEC.Semantics.Sched
open FormalRV.QEC.Semantics.NoPair (ppmCompat)
open FormalRV.PPM.Prog
open FormalRV.QEC.Instances (lpproc)
open FormalRV.QEC.Algebraic (lpTiny)
open FormalRV.QEC.LogicalFinder (numLogicals)
open FormalRV.QEC.LogicalLayout (stmtQubits)
open FormalRV.System.PPMBridge (sitesDisjoint ppmCompat_of_sitesDisjoint)

set_option maxRecDepth 100000

/-! ## §1. The layout and the gate.

Twelve logical qubits on ONE block: data `0,1,2` and `3,4,5`, magic `6,7,8` and `9,10,11`.
Data indices sit below magic indices so every `Z̄_data Z̄_magic` product is already
`sortedStrict` — the canonical sparse form `PPMStmt.wfAt` demands. -/

/-- `Z̄` on one logical qubit. -/
def Z (q : Nat) : PFactor := ⟨q, .z⟩

/-- The Pauli-frame statements of ONE CCZ injection on data `(a,b,c)` with magic `(m₀,m₁,m₂)`,
whose three outcomes land in slots `(k₀,k₁,k₂)`.  Split into its measurement half and its
correction half so the two gates can be interleaved. -/
def ccxMeas (a b c m₀ m₁ m₂ k₀ k₁ k₂ : Nat) : List PPMStmt :=
  [.measure k₀ [Z a, Z m₀], .measure k₁ [Z b, Z m₁], .measure k₂ [Z c, Z m₂]]

/-- The residual Pauli frame of CCZ teleportation: `Z̄_a^{k₁k₂} Z̄_b^{k₀k₂} Z̄_c^{k₀k₁}`.
Every conditional is a DEGREE-2 AND-monomial — the thing `correctQ` exists for. -/
def ccxFrame (a b c k₀ k₁ k₂ : Nat) : List PPMStmt :=
  [.correctQ [[k₁, k₂]] [Z a] [], .correctQ [[k₀, k₂]] [Z b] [],
   .correctQ [[k₀, k₁]] [Z c] []]

/-! ## §2. The two programs — same gates, two compilations.

`twoToffoliSeq` emits gate 1 then gate 2.  `twoToffoliPar` INTERLEAVES them, which is the whole
compilation decision.  ⚠ The two are NOT the same statement multiset — interleaving renumbers the
outcome slots (see `par_and_seq_touch_the_same_patches`); what is invariant is the per-statement
qubit footprint, which is all the scheduler reads. -/

/-- Gate 1 complete, then gate 2 complete. -/
def twoToffoliSeq : PPMProg :=
  (.useCCZ 6 7 8 :: ccxMeas 0 1 2 6 7 8 0 1 2) ++ ccxFrame 0 1 2 0 1 2
  ++ (.useCCZ 9 10 11 :: ccxMeas 3 4 5 9 10 11 3 4 5) ++ ccxFrame 3 4 5 3 4 5

/-- The two gates INTERLEAVED, statement by statement.  Slots are renumbered because measurements
bind sequentially: gate 1 takes `0,2,4` and gate 2 takes `1,3,5`. -/
def twoToffoliPar : PPMProg :=
  [ .useCCZ 6 7 8, .useCCZ 9 10 11,
    .measure 0 [Z 0, Z 6], .measure 1 [Z 3, Z 9],
    .measure 2 [Z 1, Z 7], .measure 3 [Z 4, Z 10],
    .measure 4 [Z 2, Z 8], .measure 5 [Z 5, Z 11],
    .correctQ [[2, 4]] [Z 0] [], .correctQ [[3, 5]] [Z 3] [],
    .correctQ [[0, 4]] [Z 1] [], .correctQ [[1, 5]] [Z 4] [],
    .correctQ [[0, 2]] [Z 2] [], .correctQ [[1, 3]] [Z 5] [] ]

/-- **Both compilations are well-formed programs**: slots bind sequentially from `c0`, every
correction reads only already-bound outcomes, every product is canonical, and no `useCCZ` repeats a
qubit.  Fourteen statements each — the interleaving reorders, it does not add or drop. -/
theorem both_wf :
    twoToffoliSeq.wf = true ∧ twoToffoliPar.wf = true
    ∧ twoToffoliSeq.length = 14 ∧ twoToffoliPar.length = 14 := by decide

/-- **THEY ARE THE SAME GATES ON THE SAME PATCHES.**  ⚠ The two programs are NOT a permutation of
each other — interleaving renumbers the outcome slots, so `correctQ [[1,2]] …` becomes
`correctQ [[2,4]] …` and the STATEMENTS genuinely differ.  What is invariant, and what the scheduler
actually reads, is the multiset of per-statement qubit footprints.  Pinning that is what stops §3
from being a result about an easier program. -/
theorem par_and_seq_touch_the_same_patches :
    (twoToffoliPar.map stmtQubits).Perm (twoToffoliSeq.map stmtQubits) := by decide

/-! ## §3. ★★★★★★ THE SCHEDULE — AND IT IS EXACTLY 2×. -/

/-- **★★★★★★ THE INTERLEAVED COMPILATION SCHEDULES INTO SEVEN LAYERS OF TWO.**  Fourteen
statements, seven surgery windows.  `greedyLayers_length_ge` proves no width-2 schedule of any
program can do better than `⌈|p|/2⌉`, so this is not merely good — it is optimal, and it is the
first time anything in this repo attains the bound on a real gate workload. -/
theorem par_schedules_to_seven_layers :
    (greedyLayers sitesDisjoint twoToffoliPar).length = 7
    ∧ (greedyLayers sitesDisjoint twoToffoliPar).all (fun L => L.length == 2) = true := by decide

/-- **THE ORDER IS THE COMPILATION.**  Emitting gate 1 then gate 2 costs EIGHT windows for the same
two gates, not seven — `1,2,2,2,1,2,2,2`.  Each gate opens with `useCCZ` on its own magic patches,
which cannot share a window with the measurement that immediately consumes them, so each gate wastes
one window.  Interleaving pairs the two `useCCZ`s with each other and recovers both.  So §3's `2.00×`
is attributable to the interleaving, not to the statements being trivially pairable. -/
theorem seq_is_worse :
    (greedyLayers sitesDisjoint twoToffoliSeq).length = 8
    ∧ (greedyLayers sitesDisjoint twoToffoliSeq).map (·.length) = [1, 2, 2, 2, 1, 2, 2, 2] := by
  decide

/-- The layering is CHECKED against `ppmCompat`, not merely constructed — this is
`greedySchedule`'s field obligation, at this program. -/
theorem par_layering_ok :
    layeringOK ppmCompat 2 twoToffoliPar (greedyLayers sitesDisjoint twoToffoliPar) = true :=
  layeringOK_mono (fun _ _ h => ppmCompat_of_sitesDisjoint h)
    (greedy_layering_ok sitesDisjoint twoToffoliPar)

/-- **★★★★★★ `HalvingAchievable`, ON A REAL GATE WORKLOAD.**  The obligation
`VanillaShorOnLP15Parallel.lean:151` states and that Shor's program provably cannot meet
(`greedy_halves_only_if_every_pair_merges`) is met here.  The only witness that existed before was a
hand-written TWO-statement pair; this is fourteen statements implementing two Toffoli gates. -/
theorem two_toffoli_halving :
    ∃ ls : List (List PPMStmt),
      layeringOK ppmCompat 2 twoToffoliPar ls = true ∧ 2 * ls.length ≤ twoToffoliPar.length + 1 :=
  ⟨greedyLayers sitesDisjoint twoToffoliPar, par_layering_ok, by decide⟩

/-- The anti-cheat, instantiated: the scheduler's universal floor says `|p| ≤ 2·layers`, so `7`
layers for `14` statements is the FLOOR, and no schedule of this shape can claim more than 2×. -/
theorem seven_is_the_floor : twoToffoliPar.length ≤ 2 * (greedyLayers sitesDisjoint twoToffoliPar).length :=
  greedyLayers_length_ge sitesDisjoint twoToffoliPar

/-- **ATTRIBUTION CONTROL.**  Under a relation that permits nothing, the same program degenerates to
fourteen singleton layers — so §3 measures the site relation, not the scheduler's bookkeeping. -/
theorem never_compatible_is_serial :
    (greedyLayers (fun _ _ => false) twoToffoliPar).length = 14 := by decide

/-! ## §4. THE BLOCK THAT HOSTS IT. -/

/-- The program's logical width: twelve addressed logical qubits (six data, six magic). -/
def twoToffoliWidth : Nat := PPMProg.width twoToffoliPar

/-- **★★★★★ ONE `lpproc` BLOCK HOSTS BOTH GATES, WITH 136 LOGICAL QUBITS TO SPARE.**

⚠ PROVENANCE, stated because the two halves have different standing.  `k = 148` is the PAPER's
value (`main.tex:59`, `\lpprocparams = [[1122, 148, ≤20]]`), reproduced numerically as
`n − rank Hx − rank Hz` in `.recycle_design/validate_cainxu_lp_codes.py`.  It is NOT a Lean theorem
and cannot cheaply become one: `numLogicals lpproc` is a GF(2) rank on a `495 × 1122` matrix.  What
IS proved in Lean about this block is that it is a CSS code at all — `lpproc_css_condition`, below —
and its qubit count. -/
theorem two_toffoli_fits_one_lpproc_block :
    twoToffoliWidth = 12 ∧ 12 ≤ 148 ∧ 148 - 12 = 136 ∧ lpproc.n = 1122 := by decide

/-- **AND THE BLOCK IS A VERIFIED CSS CODE.**  Re-exported at the use site so the program is not
hosted by an object whose defining property is an open residue — which was the state of every LP
code in this repo until `LPRingCss`. -/
theorem host_block_is_a_css_code : lpproc.css_condition = true :=
  FormalRV.QEC.Algebraic.lpproc_css_condition

/-- **THE TOY CANNOT HOST IT.**  `lpTiny = lp15` carries three logical qubits, so two Toffolis need
at least four blocks — and `lp15` has `d ≤ 2`, which corrects nothing.  This is the concrete reason
the workload had to move to a real code, and unlike `k = 148` it is fully proved. -/
theorem lp15_needs_four_blocks :
    numLogicals lpTiny = 3 ∧ 4 * 3 = twoToffoliWidth := by decide

/-! ## §5. ⚠ WHAT THE 2× DOES NOT SURVIVE.

The two gates are independent at the logical patch level and the scheduler extracts all of it.  The
machine still runs them one at a time, for a reason that has nothing to do with the schedule. -/

/-- **★★★★★ THE SCHEDULE SAYS TWO, THE OPERATION ZONE SAYS ONE.**  `twoToffoliPar` asks for two
concurrent merges per window; on the balanced architecture two `lpproc` surgery gadgets exceed the
whole operation zone by exactly 672 qubits (`operation_zone_refuses_two_processor_gadgets`), and
main.tex:446 measures one logical operator at a time.  So §3's `2.00×` is a LOGICAL-LAYER result and
the physical layer refuses it — the honest end of this compilation, restated at the use site so it
cannot be quoted without its refutation. -/
theorem the_2x_does_not_lower :
    (greedyLayers sitesDisjoint twoToffoliPar).length * 2 = twoToffoliPar.length
    ∧ 2 * Ledger.ancN Ledger.anc_procLP
        = (Ledger.ancN Ledger.anc_mem20 + Ledger.ancN Ledger.anc_procLP
            + Ledger.ancN Ledger.anc_fact) + 672 := by
  refine ⟨by decide, ?_⟩
  exact Ledger.operation_zone_refuses_two_processor_gadgets.1

/-! ## §6. Proof gate. -/

#verify_clean both_wf
#verify_clean par_and_seq_touch_the_same_patches
#verify_clean par_schedules_to_seven_layers
#verify_clean seq_is_worse
#verify_clean par_layering_ok
#verify_clean two_toffoli_halving
#verify_clean seven_is_the_floor
#verify_clean never_compatible_is_serial
#verify_clean two_toffoli_fits_one_lpproc_block
#verify_clean host_block_is_a_css_code
#verify_clean lp15_needs_four_blocks
#verify_clean the_2x_does_not_lower

end FormalRV.Audit.CainXu2026.TwoToffoli
