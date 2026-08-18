/-
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint
  ════════════════════════════════════════════════════
  ★★★★★★ **SPEC (4d) DISCHARGED AT THE TRUE SHIPPED ENVIRONMENT — `numWinMul = 8`.**

  ## What this module closes

  `GE2021SpecBackbone` Part E discharges `Stage4_AddressesTheWholeExponentRegister` at `envW 2 1`,
  i.e. with the runway multiplicand's window count knocked down from the shipped `8` to `1`, and its
  own E2 note says why: after the 2026-08-13 `numWinMul` repair the instantiated stage 4 has a
  **16800-entry** `Circ.wires` list, and a single `rfl` over it exceeds the project's `-M 8000`
  kernel budget.  That note also says what would close the gap — *"a PARAMETRIC proof about
  `Circ.wires` over `forRange`, not a bigger `rfl`"*.  This module is that proof applied.

  ⚠ `envW 2 1` was not a free choice: it VIOLATES the program layer's own covering invariant
  (`numWinMul · wMul ≥ pieceCount · pieceLen`), so the E2 discharge was made at a setting where the
  multiply-add's arithmetic is wrong.  Everything below is at `idealEnvG` itself — the shipped
  `numWinMul = 8`, the shipped gadget environment, the shipped fuel, the shipped program term.

  ## Measured, first-hand, on this machine

  | claim | outcome |
  |---|---|
  | whole-list `rfl` at `idealEnvG` (`filter … eraseDups = [400 … 405]`) | ⚠ **FAILS** — `(kernel) excessive memory consumption detected`, 107 s wall clock, `-M 8000`, `maxHeartbeats 4000000` |
  | the 48-leaf confinement peel as ONE declaration | ⚠ **ALSO FAILS**, same kernel message — see §3a |
  | `Circ.wires` length of the instantiated stage 4 at `idealEnvG` | `16800` (`#eval`); one `gLaRwAtLoaded` leaf is `350`, one `(m, pass)` block is `2800` |
  | this module, whole file | **87 s** (`lake build` of this target, deps warm), 0 errors, 0 `sorry`; every claim below is kernel `rfl` |

  ## How the peel works

  `Shor.Program.WiresFootprint` proves the wire set of a `forRange` is the UNION over the loop index
  of the body's wire sets — as an `iff`, so it serves coverage AND confinement — plus the matching
  `seq`, `.call`-after-`instantiate` and `.embed` steps.  Coverage then needs ONE branch of each
  loop and evaluates ONE leaf; confinement needs every branch, as 48 ~350-entry `rfl`s rather than
  one 16800-entry normal form — ⚠ and those 48 must be spread over SIX DECLARATIONS, not one, for
  the reason §3a records.  Nothing here is `decide`, `native_decide` or `#guard`.

  The nest that is peeled (all four levels are real loops of the shipped program):

      gModExpIdealLoaded          forRange "m" 0 numMults        (3 trips — the exponent windows)
        gMultiplicationRwLoaded   seq (pass 0) (pass 1)
          gMultiplyAddRwLoaded    forRange "k" 0 numWinMul       (8 trips — the runway repair)
            gLaRwAtLoaded         seq (copyWindowTo …) (rest)
              copyWindowTo        forRange "i" 0 wExp            (2 trips — the window's bits)
                CX (eBase + eWin·wExp + i) (addrBase + i)        ← the ONE evaluated leaf

  ⚠ **THE `eWin` ARGUMENT IS THE WHOLE POINT.**  `copyWindowTo`'s address is
  `eBase + eWin·wExp + i`; the shipped stage passes `eWin := m`, so trip `m` addresses window `m` and
  the three trips cover `[400,402) ∪ [402,404) ∪ [404,406)`.  The recycled discipline pins `eWin := 0`
  and all three trips address `[400,402)` — which is the refutation below, and it is what the
  3024-qubit undercount at n = 2048 is a claim about.
-/
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Shor.Program.WiresFootprint

namespace FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint

set_option autoImplicit false

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv idealEnvG)
open FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone

/-! ## §1. The peel tactics.

    Two macros, one per direction.  They are pure plumbing — every mathematical step they take is a
    lemma of `Shor.Program.WiresFootprint`, and every side condition they discharge is a kernel
    `rfl` (a `Nat.blt` trip bound, a `GadgetEnv.find` witness, or the final leaf's wire list). -/

/-- **COVERAGE.**  Peel the stage-4 nest to the `copyWindowTo` leaf at exponent window `m`,
multiplicand window `k`, window bit `i`, and read the wire off it.

⚠ The `(by rfl)` after each `Circ.mem_wires_instantiate_call` is a `GadgetEnv.find` witness: the
lemma cannot fire on a name the environment does not resolve.  That matters because `Circ.wires` has
NO `.call` arm — on an unresolved leaf it reports `[]`, and every coverage claim would be false
rather than vacuous, which is the honest direction but still a silent failure. -/
macro "peel_exp_cover " m:term ", " k:term ", " i:term : tactic => `(tactic| (
  refine Circ.mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.mem_wires_instantiate_forRange_at_blt _ _ _ _ _ _ _ _ _ _ $m (by rfl) ?_
  refine Circ.mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.mem_wires_instantiate_seq_left _ _ _ _ _ _ _ ?_
  refine Circ.mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.mem_wires_instantiate_forRange_at_blt _ _ _ _ _ _ _ _ _ _ $k (by rfl) ?_
  refine Circ.mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.mem_wires_instantiate_seq_left _ _ _ _ _ _ _ ?_
  refine Circ.mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.mem_wires_instantiate_forRange_at_blt _ _ _ _ _ _ _ _ _ _ $i (by rfl) ?_
  exact Circ.mem_wires_of_elem _ _ _ _ (by rfl)))

/-! ⚠ The CONFINEMENT direction has no single-tactic form here — see §3a for why it is six
    declarations.  The peel steps it uses (`Circ.not_mem_wires_instantiate_call` / `_seq` /
    `_forRange`) are the `iff`-converses of the coverage ones and live in the same module. -/

/-! ## §2. ★★★★★★ COVERAGE AT THE SHIPPED ENVIRONMENT — all six exponent wires.

    One theorem per wire, each naming the loop trip that supplies it, so the theorems record the
    MECHANISM and not just the fact.  `(m, i)` ↦ wire `400 + 2m + i`; `k = 0` throughout because the
    exponent address does not depend on the multiplicand window. -/

set_option maxRecDepth 10000 in
/-- Exponent window `m = 0`, bit `i = 0`. -/
theorem shipped_touches_400 : (400 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 0, 0, 0

set_option maxRecDepth 10000 in
/-- Exponent window `m = 0`, bit `i = 1`. -/
theorem shipped_touches_401 : (401 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 0, 0, 1

set_option maxRecDepth 10000 in
/-- ★ Exponent window `m = 1`, bit `i = 0` — the FIRST wire the recycled discipline cannot reach. -/
theorem shipped_touches_402 : (402 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 1, 0, 0

set_option maxRecDepth 10000 in
/-- Exponent window `m = 1`, bit `i = 1`. -/
theorem shipped_touches_403 : (403 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 1, 0, 1

set_option maxRecDepth 10000 in
/-- Exponent window `m = 2`, bit `i = 0`. -/
theorem shipped_touches_404 : (404 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 2, 0, 0

set_option maxRecDepth 10000 in
/-- Exponent window `m = 2`, bit `i = 1` — the top bit of the `e₂` block. -/
theorem shipped_touches_405 : (405 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 2, 0, 1

/-- ★★★★★★ **(4d) DISCHARGED AT THE SHIPPED PROGRAM AND THE SHIPPED ENVIRONMENT.**

`Stage4_AddressesTheWholeExponentRegister` at `idealEnv` / `idealEnvG` / fuel `59995` — the true
`numWinMul = 8`, not the `envW 2 1` stand-in of `GE2021SpecBackbone` Part E.

⚠ This SUPERSEDES `GE2021SpecBackbone.stage4_addresses_the_whole_exponent_register`; that theorem is
still true and is left standing, but it is the weaker statement (a setting at which the multiply-add
is under-windowed and its arithmetic wrong). -/
theorem shipped_stage4_addresses_the_whole_exponent_register :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv idealEnvG arrs 59995 400 6 := by
  intro i hi
  interval_cases i
  · exact shipped_touches_400
  · exact shipped_touches_401
  · exact shipped_touches_402
  · exact shipped_touches_403
  · exact shipped_touches_404
  · exact shipped_touches_405

/-! ## §3. ★★★★★ THE FALSIFICATION WITNESS AT THE SHIPPED ENVIRONMENT.

    The `eWin := 0` counterfactual (`GE2021SpecBackbone.eWinPinnedGadget` — byte-for-byte the shipped
    gadget with `gMultiplicationRwLoaded`'s `eWin` argument changed from `m` to `0`) fails (4d), and
    the witness is named.

    ⚠ **WHY 402 AND NOT 405.**  Part E's `envW 2 1` refutation names `405`.  Both are witnesses —
    the counterfactual's exponent band is `[400, 401]` at either setting — but `402` is the SMALLEST
    missing wire, i.e. the first place the two circuits part company, so it is the sharper witness.
    Verified by `#eval` at the bottom of this file: the counterfactual band at `idealEnvG` is
    `[400, 401]`. -/

/-- The refutation bridge, on `∉` rather than on `List.contains … = false`.

⚠ The backbone's `not_stage4_addresses_of_missing` needs the whole 16800-entry `Circ.wires` list
reduced to a literal before `contains` can be computed; this one takes the negation directly, which
is what the confinement peel produces. -/
theorem not_stage4_addresses_of_not_mem
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE i : Nat) (hi : i < nE)
    (h : (expWire + i) ∉ Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)) :
    ¬ Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE :=
  fun hcov => h (hcov i hi)

/-! ### §3a — THE BRANCH LEAVES.

    ⚠⚠★★★★★★ **WHY THE REFUTATION IS SIX DECLARATIONS AND NOT ONE.**  Confinement has to look at
    every one of the 16800 wire entries; there is no branch to pick.  Cutting the nest into its 48
    leaves with `Circ.not_mem_wires_instantiate_forRange` makes each `rfl` small, but that is NOT
    enough on its own: the kernel's defeq cache lives for the duration of ONE declaration, so 48
    small `rfl`s inside a single `theorem` accumulate exactly the memory that one big `rfl` does —
    **measured: `peel_exp_confine 3, 8` as a single declaration dies with `(kernel) excessive memory
    consumption detected`, while one `(m, pass)` block of 8 leaves closes in ~25 s.**

    So the six `(m, pass)` blocks are six THEOREMS.  Each is stated about a hand-written call leaf
    whose arguments are the values the shipped nest actually supplies; the transcription is not
    trusted — if it drifts, the `exact`s in `eWinPinned_shipped_misses_402` stop type-checking, which
    is a build failure and not a weaker theorem. -/

/-- The `gMultiplyAddRwLoaded` call as the `eWin := 0` counterfactual's nest reaches it: exponent
window `m`, pass `pass`, with `eWin` PINNED to `0` — that pin is the counterfactual.

Argument order is `gMultiplyAddRwLoaded`'s parameter list
(`GE2021Paper.lean:385-387`), values from `fullEnvG` (`GE2021Paper.lean:1293-1316`):
`wExp 2, wMul 1, W 5, bits 6, gSep 3, pieceLen 4, pBase 0, wBase 20, addrZone 40, eBase 400,
eWin 0, m, pass, numWin 2, numWinMul 8, tSize 32, ctrl 900, cb 0`. -/
def cfMulAddLeaf (m pass : Nat) : Circ :=
  Circ.call "gMultiplyAddRwLoaded"
    [GExpr.lit 2, GExpr.lit 1, GExpr.lit 5, GExpr.lit 6, GExpr.lit 3, GExpr.lit 4,
     GExpr.lit 0, GExpr.lit 20, GExpr.lit 40, GExpr.lit 400,
     GExpr.lit 0, GExpr.lit m, GExpr.lit pass,
     GExpr.lit 2, GExpr.lit 8, GExpr.lit 32, GExpr.lit 900, GExpr.lit 0] MapExpr.idM

/-- The eight-leaf block tactic: one `(m, pass)` branch of the counterfactual's nest. -/
macro "confine_block" : tactic => `(tactic| (
  refine Circ.not_mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.not_mem_wires_instantiate_forRange _ _ _ _ _ _ _ _ _ ?_
  intro k hk
  have hk' : k < 8 := hk
  clear hk
  interval_cases k <;> exact Circ.not_mem_wires_of_elem_eq_false _ _ _ _ (by rfl)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `0`, pass `0` — all eight multiplicand windows miss wire `402`. -/
theorem cfMulAdd_misses_402_0_0 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 0) :: idealEnvG) (cfMulAddLeaf 0 0)) := by
  confine_block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `0`, pass `1`. -/
theorem cfMulAdd_misses_402_0_1 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 0) :: idealEnvG) (cfMulAddLeaf 0 1)) := by
  confine_block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `1`, pass `0` — ⚠ THE BLOCK THE SHIPPED PROGRAM USES TO REACH `402`.  With
`eWin := m` this block addresses `[402, 404)`; with `eWin` pinned to `0` it addresses `[400, 402)`,
which is exactly what this theorem records. -/
theorem cfMulAdd_misses_402_1_0 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 1) :: idealEnvG) (cfMulAddLeaf 1 0)) := by
  confine_block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `1`, pass `1`. -/
theorem cfMulAdd_misses_402_1_1 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 1) :: idealEnvG) (cfMulAddLeaf 1 1)) := by
  confine_block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `2`, pass `0`. -/
theorem cfMulAdd_misses_402_2_0 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 2) :: idealEnvG) (cfMulAddLeaf 2 0)) := by
  confine_block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Exponent window `2`, pass `1`. -/
theorem cfMulAdd_misses_402_2_1 : (402 : Nat) ∉ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59991 (("m", 2) :: idealEnvG) (cfMulAddLeaf 2 1)) := by
  confine_block

set_option maxRecDepth 20000 in
/-- ★★★★★ **THE WITNESS.**  At the `eWin := 0` counterfactual, wire `402` is touched by NO trip of
the stage-4 nest: 3 exponent windows × 2 passes × 8 multiplicand windows = 48 leaves, all checked.

⚠ This declaration itself evaluates NOTHING — it peels the two outer levels and hands each of the
six branches to §3a.  That is what keeps it inside the memory budget. -/
theorem eWinPinned_shipped_misses_402 :
    (402 : Nat) ∉ Circ.wires idealEnvG arrs
      (Circ.instantiate eWinPinnedEnv arrs 59995 idealEnvG modexpLeaf) := by
  refine Circ.not_mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
  refine Circ.not_mem_wires_instantiate_forRange _ _ _ _ _ _ _ _ _ ?_
  intro m hm
  have hm' : m < 3 := hm
  clear hm
  interval_cases m
  · refine Circ.not_mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
    refine Circ.not_mem_wires_instantiate_seq _ _ _ _ _ _ _ ?_ ?_
    · exact cfMulAdd_misses_402_0_0
    · exact cfMulAdd_misses_402_0_1
  · refine Circ.not_mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
    refine Circ.not_mem_wires_instantiate_seq _ _ _ _ _ _ _ ?_ ?_
    · exact cfMulAdd_misses_402_1_0
    · exact cfMulAdd_misses_402_1_1
  · refine Circ.not_mem_wires_instantiate_call _ _ _ _ _ _ _ _ (by rfl) ?_
    refine Circ.not_mem_wires_instantiate_seq _ _ _ _ _ _ _ ?_ ?_
    · exact cfMulAdd_misses_402_2_0
    · exact cfMulAdd_misses_402_2_1

/-- ★★★★★★ **(4d) IS FALSE AT THE `eWin := 0` COUNTERFACTUAL, AT THE SHIPPED ENVIRONMENT.
WITNESS WIRE: `402`** (`i = 2`, the low bit of the `e₁` block). -/
theorem eWinPinned_shipped_refutes_the_footprint_at_wire_402 :
    ¬ Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv idealEnvG arrs 59995 400 6 :=
  not_stage4_addresses_of_not_mem modexpLeaf eWinPinnedEnv idealEnvG arrs 59995 400 6 2
    (by norm_num) eWinPinned_shipped_misses_402

/-! ### §3b — ATTRIBUTION: the refutation is about `eWin`, not about a collapsed stage.

    ⚠ `Circ.skip` refutes (4d) too (`GE2021SpecBackbone.coverage_fails_on_the_empty_stage`), and so
    would a gadget name that failed to resolve.  So §3 alone proves nothing about `eWin`.  These two
    theorems show the counterfactual is a LIVE circuit that still reaches the recycled slot
    `[400, 402)` — the refutation is a claim about WHICH window is addressed, not about whether
    anything is. -/

set_option maxRecDepth 10000 in
theorem eWinPinned_shipped_touches_400 : (400 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 0, 0, 0

set_option maxRecDepth 10000 in
theorem eWinPinned_shipped_touches_401 : (401 : Nat) ∈ Circ.wires idealEnvG arrs
    (Circ.instantiate eWinPinnedEnv arrs 59995 idealEnvG modexpLeaf) := by
  peel_exp_cover 0, 0, 1

/-- ★ The counterfactual DOES cover the recycled slot `[400, 402)` at the shipped environment — so
the refutation above is attributable to `eWin`, not to an empty or unresolved stage. -/
theorem eWinPinned_shipped_covers_the_recycled_slot :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv idealEnvG arrs 59995 400 2 := by
  intro i hi
  interval_cases i
  · exact eWinPinned_shipped_touches_400
  · exact eWinPinned_shipped_touches_401

/-! ### §3c — AND THE TWO ARE A SEPARATION, at one and the same environment. -/

/-- ★★★★★ **THE SEPARATION.**  At `idealEnvG` — one program term, one fuel, one variable
environment — the shipped gadget environment satisfies (4d) at `nE = 6` and the `eWin := 0`
counterfactual does not.  The ONLY difference between the two sides is the eleventh argument of
`gMultiplicationRwLoaded`: `m` against `0`. -/
theorem shipped_and_eWinPinned_separate :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv idealEnvG arrs 59995 400 6
    ∧ ¬ Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv idealEnvG arrs 59995 400 6 :=
  ⟨shipped_stage4_addresses_the_whole_exponent_register,
   eWinPinned_shipped_refutes_the_footprint_at_wire_402⟩

/-! ## §4. The `#verify_clean` gate — every declaration above. -/

#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_400
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_401
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_402
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_403
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_404
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_touches_405
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_stage4_addresses_the_whole_exponent_register
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.not_stage4_addresses_of_not_mem
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_0_0
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_0_1
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_1_0
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_1_1
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_2_0
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.cfMulAdd_misses_402_2_1
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.eWinPinned_shipped_misses_402
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.eWinPinned_shipped_refutes_the_footprint_at_wire_402
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.eWinPinned_shipped_touches_400
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.eWinPinned_shipped_touches_401
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.eWinPinned_shipped_covers_the_recycled_slot
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint.shipped_and_eWinPinned_separate

/-! ## §5. THE `#eval` COLUMN — untrusted, and kept in a separate column on purpose.

    ⚠ `#eval` is Lean's compiled evaluator, NOT the kernel.  Nothing below is evidence for anything
    above; it is here so the measured constants are re-derivable and so a program-layer edit that
    moves them is visible.  The kernel-checked column is §2/§3. -/

-- ARITY PROBES.  `GadgetDef.params.zip args` TRUNCATES, so an arity mismatch mis-binds SILENTLY.
#eval modexpLeaf.callsWellFormed idealEnv                      -- true
#eval modexpLeaf.callsWellFormed eWinPinnedEnv                 -- true
#eval FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor.callsWellFormed idealEnv -- true

-- THE SHIPPED WINDOW COUNTS.
#eval idealEnvG.find? (fun p => p.1 == "numWinMul")            -- some ("numWinMul", 8)
#eval idealEnvG.find? (fun p => p.1 == "numWin")               -- some ("numWin", 2)

-- THE SIZE THAT MAKES THE WHOLE-LIST `rfl` IMPOSSIBLE.
#eval (Circ.wires idealEnvG arrs
        (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf)).length   -- 16800

-- THE TWO BANDS, at the SHIPPED environment.
#eval ((Circ.wires idealEnvG arrs
          (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf)).filter
        (fun q => Nat.ble 400 q && Nat.blt q 406)).eraseDups   -- [400, 401, 402, 403, 404, 405]
#eval ((Circ.wires idealEnvG arrs
          (Circ.instantiate eWinPinnedEnv arrs 59995 idealEnvG modexpLeaf)).filter
        (fun q => Nat.ble 400 q && Nat.blt q 406)).eraseDups   -- [400, 401]

end FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint
