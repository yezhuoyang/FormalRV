/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **G5 + G7 — INSTANTIATE THE PROGRAM AT A WIDE ENVIRONMENT.  MEASURED FIRST, AND THE
  MEASUREMENT CHANGED THE ANSWER TWICE.**

  `PhysLayoutEnv` builds `idealPhysEnvG` (`bits = 63`, `N = 55`) with every guard proved, forks the
  `ArrEnv`, and then carries

      hcall : (idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs fuel).hasCall = false

  as an explicit HYPOTHESIS of `program_lowers_at_idealPhysEnv` and (through it) of
  `m10_seam_at_idealPhysEnv`'s `∃ c` half, recording that the cost of discharging it is UNMEASURED.
  This module measures it.  Two things came out of the measurement that were not in the plan.

  ## ⚠★★★★★★ FINDING 1 — `hasCall = false` IS **NOT** THE RIGHT FUEL, AND THE SHIPPED PROGRAM
  ##             DEMONSTRATES IT.  §2 PROVES THIS.

  There are THREE distinct fuel thresholds, not one.  At a given environment let

      F_call  = least fuel with  `hasCall = false`
      F_low   = least fuel from which the lowered circuit stops changing
      F_fix   = least fuel from which the `Circ` term itself stops changing (SATURATION)

  and they are strictly ordered `F_call < F_low < F_fix`.  Measured on `ge2021IdealQFTFullShor` in
  `Semantics.idealEnvLive` (compiled evaluator, `lean_run_code`; no `lake build`):

      environment                                   F_call  F_low  F_fix   AST nodes   wires
      idealEnvG      (bits= 6, numWin= 2, wMul=1)      37     40     43         9 926      86
      idealPhysEnvG9 (bits= 9, numWin= 3, wMul=3)      49     52     55        37 095     152
      idealPhysEnvG  (bits=63, numWin=21, wMul=3)      49     52     55       594 137     980

  (`F_low` is measured on a `toBaseCom`-shaped traversal — same arms, same `forRange` binder pushes
  — returning the flat gate list, since `toBaseCom` itself is noncomputable.)

  ⇒ **A fuel that satisfies the shipped `hcall` guard can lower to a DIFFERENT CIRCUIT.**  At
  `idealEnvG`, fuel `38` passes `hasCall = false` and its `Circ.cost?` is
  `cliff := 2766` against the saturated `cliff := 2795` — **29 Clifford gates silently absent**.
  §2 proves that pair by `rfl`, on the repo's OWN cost function, against the repo's OWN
  `ge2021IdealQFTFullShorInst`.

  ⚠ AND THE COST CHECK IS **BLIND ONE FUEL LOWER**: at fuel `37` the whole `Cost` record is
  IDENTICAL to the saturated one while the terms differ (9 842 vs 9 926 AST nodes).  So a
  count-based non-vacuity check would have passed at 37 and failed to fire.  §2 proves that too —
  it is the negative control on the negative control.

  ⚠ NOTHING SHIPPED IS BROKEN BY THIS.  `Semantics.idealQFT_hcall_is_satisfiable` and
  `ge2021IdealQFTFullShorInst` both use fuel `60000 ≫ 43`.  What is refuted is the IDEA that the
  `hcall` guard alone pins the circuit — which matters precisely because `program_lowers_at_idealPhysEnv`
  quantifies `fuel` and asks only for `hasCall = false`.

  ## ⚠★★★★★★ FINDING 2 — `bits = 63` IS **OUT OF KERNEL REACH**.  MEASURED, NOT ESTIMATED.

  `rfl` on `(idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs 48).hasCall = true` — the CHEAPEST
  of the four obligations, and the one that short-circuits on the first surviving `.call` — was run
  with `maxHeartbeats 0`.  It reached **40 GB resident and 51 minutes of CPU without producing a
  result**, and was killed.  Calibration: the same shape at `idealEnvG` (9 926 nodes) costs ≈ 21 s;
  the wide term is 594 137 nodes, 59.9×.

  ⇒ **`PhysLayoutEnv.m10_seam_at_idealPhysEnv`'s `hcall` REMAINS A HYPOTHESIS at `bits = 63`, and
  this module does not discharge it.**  Say it plainly; §5 says it as a theorem.

  ⚠ THE CEILING IS LOWER THAN "594 137 NODES", AND §2 HIT IT TOO.  Comparing TWO instantiations
  rather than evaluating one is already out of reach at the SHIPPED environment: `isDefEq` on
  `instantiate … 43 …` against `ge2021IdealQFTFullShorInst` (= `instantiate … 60000 …`) — 9 926
  nodes each, but different fuel literals, so no structure can be shared — exceeded 4 000 000
  heartbeats.  Every §2 statement is therefore one-sided, and "fuel 43 saturates" is recorded as a
  measurement rather than proved.  Two-sided `rfl` costs far more than twice one-sided `rfl`.

  ## ★★★★★ WHAT IS DELIVERED INSTEAD — the largest configuration that WORKS

  §3 builds `idealPhysEnvG9`: `bits = 9`, the SMALLEST width clearing
  `SeamInstanceImpossibility.hbits_forces_width_floor`'s `9 ≤ S.bits`, with every guard family
  `MatchedEnvLayout` proves for `matchedEnvG` re-proved here, and — crucially — the SAME `wMul = 3`,
  hence the SAME fuel constants.  There

      `idealPhysInst9_is_call_free`  :  (idealProgAt idealEnvLive idealPhysEnvG9 idealPhysArrs 55).hasCall = false

  is proved by `rfl` (37 095 AST nodes; measured cost ≈ 158 s elaboration + 122 s type-checking,
  ≈ 18.5 GB peak), the `∃ c` half of M10 is DISCHARGED rather than hypothesised, and fuel `48` is
  exhibited with `hasCall = true` so the constant is shown LOAD-BEARING rather than picked.

  ## ★★★★★ WHY 55 IS THE RIGHT CONSTANT AT `bits = 63` TOO — §4

  The fuel constants are a function of **`wMul` ALONE**, among the environment's 27 entries.
  Moving each of `bits`, `numWin`, `cm`, `W`, `tSize`, `numMults`, `N` one at a time from its
  `idealEnvG` value to its `idealPhysEnvG` value leaves `F_call = 37`; moving `wMul` from `1` to `3`
  — and nothing else — moves it to `49`.  Directly re-measured at
  `bits ∈ {9, 12, 15, 21, 63}` with `wMul = 3`: `(F_call, F_fix) = (49, 55)` at every one.
  §4 proves the attribution at a NAMED FUEL, at `bits = 6` where it is cheap.

  ⇒ the residue at `bits = 63` is **kernel capacity and nothing else**.  The constant is known.

  ## ⚠ WHAT IS **NOT** PROVED HERE — read before quoting anything

  1. **`hasCall = false` at `idealPhysEnvG` is NOT proved.**  Finding 2.  `bits = 9` is not
     `bits = 63`, and §5 refuses to pretend otherwise.
  2. **`idealPhysEnvG9` does NOT reconcile with `matchedS`.**  It clears the width FLOOR (`9 ≤ 9`)
     but `InstancesAreReconciled matchedS 9` is FALSE — `matchedS.bits = 63`.  §5 proves the
     refutation rather than leaving it to a docstring.  Clearing the floor and reconciling the
     instances are different obligations; only the first is met here.
  3. **SATURATION at `bits = 9` is MEASURED, NOT PROVED.**  `idealPhysInst9_is_call_free` is exactly
     `hasCall = false` at fuel `55`; that fuel `55` is also `F_fix` there is an `#eval` measurement
     recorded in §3's docstring, not a theorem — proving it needs an equality of two 37 095-node
     terms, roughly twice the cost of the theorem that IS here.  Given Finding 1, this distinction
     is exactly the one that must not be blurred.
  4. **NOTHING HERE ASSERTS THE SEAM.**  §3's M10 is an implication whose antecedent is Task A's
     channel identification, carried and never claimed — as in `PhysLayoutEnv` §6.
  5. §2's `astSize` is this module's own AST-node counter, used ONLY to separate two `Circ` terms.
     The semantic bite in §2 rests on `Circ.cost?`, which is the repo's function.

  Numerics: `.recycle_design/validate_fuel.py` (30 checks, 0 failures, 11 firing controls) transcribes
  `Circ.instantiate` / `hasCall` / `Circ.wires` / `Circ.toBaseCom` into Python and reproduces the
  three-threshold structure, the non-monotone behaviour inside the window, the blindness of a wire
  census to under-fuelling, and the loop-trip-count independence.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst idealEnvG)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
  (idealEnvLive idealQFT_program_lowers_at)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
  (idealProgAt physEnvOf idealPhysEnvG idealPhysArrs ProgramLoweringRealisesPhysAt
   ProgramChannelMatchesMeasuredOracleAt programLowering_realises_phys_of_channel_matches_at
   idealPhysEnv_bits_and_setting)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget (fullDimM)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout (addrZoneWidth addrWindowStride)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic (cosetRegisterWidth)
open FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility (InstancesAreReconciled)
open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting (matchedS)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)

set_option autoImplicit false

/-! ## §1. THE OBJECT UNDER MEASUREMENT

`PhysLayoutEnv.idealProgAt genv V aenv fuel = Circ.instantiate genv aenv fuel V
ge2021IdealQFTFullShor`.  Everything below is stated at `idealProgAt`, never at
`ge2021IdealQFTFullShor` itself, because `toBaseCom` refuses `.call` / `.inv` / `.prim`. -/

/-- The AST node count of a `Circ`.  Used ONLY to separate two terms that `Circ.cost?` cannot
distinguish (§2); it makes no semantic claim, and every semantic statement in this file goes
through `Circ.cost?` or `Circ.hasCall`, which are the repo's. -/
def astSize : Circ → Nat
  | .skip => 1
  | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ | .prim _ _ | .call _ _ => 1
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => 1 + astSize b
  | .ite _ a b | .seq a b => 1 + astSize a + astSize b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => 1 + astSize b

/-! ## §2. ⚠★★★★★★ `hasCall = false` IS NOT SATURATION — PROVED ON THE SHIPPED PROGRAM.

Every statement in §2 lives at `idealEnvG` (`bits = 6`, 9 926 nodes), where the kernel can do the
whole job.  That is deliberate: the point is a property of `Circ.instantiate`'s fuel discipline,
and it is cheapest to demonstrate exactly where the repo already demonstrates everything else. -/

/-! ### ⚠ ONE THING §2 DOES NOT PROVE, AND WHY — a third kernel-capacity data point.

`Circ.instantiate idealEnvLive arrs 43 idealEnvG ge2021IdealQFTFullShor = ge2021IdealQFTFullShorInst`
is TRUE — measured by `#eval` with `Circ`'s derived `BEq` — and would be the cleanest way to name
fuel `43` as the saturation point.  It is NOT a theorem here: the two sides carry DIFFERENT fuel
literals (`43` and `60000`), so `isDefEq` can share no structure and must evaluate both 9 926-node
instantiations and then compare them node by node.  That exceeded **4 000 000 heartbeats** (20× the
default) without finishing.

⇒ every §2 statement below is therefore phrased against `ge2021IdealQFTFullShorInst` directly, and
each one evaluates ONE traversal, never two.  "Fuel 43 saturates" is a MEASUREMENT in this
docstring, not a claim in the kernel. -/

/-- **`hasCall = false` HOLDS SIX FUEL UNITS BEFORE SATURATION.**  Both `37` and `38` pass the guard that
`Semantics.idealQFT_program_lowers_at` and `PhysLayoutEnv.program_lowers_at_idealPhysEnv` ask for. -/
theorem shipped_hasCall_false_below_saturation :
    (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor).hasCall = false
    ∧ (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor).hasCall = false :=
  ⟨rfl, rfl⟩

/-- **AND FUEL `36` DOES NOT** — so `37` really is the threshold and the previous theorem is not
reporting a property of every fuel. -/
theorem shipped_hasCall_true_at_36 :
    (Circ.instantiate idealEnvLive arrs 36 idealEnvG ge2021IdealQFTFullShor).hasCall = true := rfl

/-- The three AST-node counts, by `rfl`. -/
theorem shipped_ast_sizes :
    astSize (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor) = 9842
    ∧ astSize (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor) = 10046
    ∧ astSize ge2021IdealQFTFullShorInst = 9926 :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★★ **THE `hcall` GUARD DOES NOT PIN THE CIRCUIT.**

Fuel `37` passes `hasCall = false` and is NOT the shipped instantiation; fuel `38` likewise, in the
other direction (its term is LARGER, 10 046 nodes, because an un-instantiated subtree keeps
structure the saturated form has already resolved away).

⇒ any theorem of the form "∀ fuel, `hasCall = false` → …" is a theorem about a FAMILY of circuits,
not about `ge2021IdealQFTFullShorInst`.  That family is exactly what
`PhysLayoutEnv.program_lowers_at_idealPhysEnv` quantifies over. -/
theorem hasCall_false_does_not_pin_the_circuit :
    (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor).hasCall = false
    ∧ Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor
        ≠ ge2021IdealQFTFullShorInst
    ∧ (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor).hasCall = false
    ∧ Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor
        ≠ ge2021IdealQFTFullShorInst := by
  refine ⟨shipped_hasCall_false_below_saturation.1, ?_,
          shipped_hasCall_false_below_saturation.2, ?_⟩
  · intro h
    have h1 : astSize (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor)
        = 9842 := shipped_ast_sizes.1
    rw [h, shipped_ast_sizes.2.2] at h1
    exact absurd h1 (by norm_num)
  · intro h
    have h1 : astSize (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor)
        = 10046 := shipped_ast_sizes.2.1
    rw [h, shipped_ast_sizes.2.2] at h1
    exact absurd h1 (by norm_num)

/-- ⚠★★★★★★ **AND THE DIFFERENCE IS SEMANTIC — 29 CLIFFORD GATES, ON THE REPO'S OWN COST FUNCTION.**

`Circ.cost?` is the honest, all-or-nothing form (`GateLang.lean:1142`): it is `none` on any surviving
`prim` / `call` / `inv`, so `some` here is itself a non-vacuity witness.  Both tallies are `some`.
They differ in `cliff` by `2795 - 2766 = 29`.

⇒ the fuel-`38` circuit — which PASSES the `hcall` guard — has twenty-nine fewer Clifford gates than
the shipped one.  This is the failure mode the guard was supposed to exclude. -/
theorem underfuelled_lowering_loses_29_cliffords :
    (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor).cost? idealEnvG arrs
      = some { t := 4208, toff := 600, cliff := 2766, rot := 6, meas := 180 }
    ∧ ge2021IdealQFTFullShorInst.cost? idealEnvG arrs
      = some { t := 4208, toff := 600, cliff := 2795, rot := 6, meas := 180 } :=
  ⟨rfl, rfl⟩

/-- …stated as the disagreement it is, so nobody has to read two records side by side. -/
theorem underfuelled_cost_differs :
    (Circ.instantiate idealEnvLive arrs 38 idealEnvG ge2021IdealQFTFullShor).cost? idealEnvG arrs
      ≠ ge2021IdealQFTFullShorInst.cost? idealEnvG arrs := by
  rw [underfuelled_lowering_loses_29_cliffords.1, underfuelled_lowering_loses_29_cliffords.2]
  intro h
  have : (2766 : Nat) = 2795 := congrArg (fun o => (o.getD {}).cliff) h
  exact absurd this (by norm_num)

/-- The fuel-`37` tally, on its own — ONE traversal, so this is cheap where a direct comparison of
two traversals is not. -/
theorem cost_at_fuel_37 :
    (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor).cost? idealEnvG arrs
      = some { t := 4208, toff := 600, cliff := 2795, rot := 6, meas := 180 } := rfl

/-- ⚠★★★★★★ **THE CONTROL ON THE CONTROL — A COST CHECK IS BLIND ONE FUEL LOWER.**

At fuel `37` the ENTIRE `Cost` record equals the saturated one, while
`hasCall_false_does_not_pin_the_circuit` proves the two terms are different circuits.

⇒ "the cost tally matches, therefore the instantiation is complete" is FALSE, and a non-vacuity
argument by COUNT would have passed here.  Recorded as a theorem because this repo has shipped
count-based non-vacuity before.

Proved by composing the two one-sided tallies rather than by evaluating both at once — see the
kernel-capacity note above. -/
theorem cost_is_blind_at_fuel_37 :
    (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor).cost? idealEnvG arrs
      = ge2021IdealQFTFullShorInst.cost? idealEnvG arrs :=
  cost_at_fuel_37.trans underfuelled_lowering_loses_29_cliffords.2.symm

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.shipped_hasCall_false_below_saturation
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.shipped_hasCall_true_at_36
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.shipped_ast_sizes
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.hasCall_false_does_not_pin_the_circuit
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.underfuelled_lowering_loses_29_cliffords
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.underfuelled_cost_differs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.cost_at_fuel_37
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.cost_is_blind_at_fuel_37

/-! ## §3. ★★★★★★ THE WIDEST INSTANTIATION THE KERNEL CAN DO — `bits = 9`.

`SeamInstanceImpossibility.hbits_forces_width_floor` forces `9 ≤ S.bits` for every
capstone-admissible tuple, and `PhysLayoutEnv` §2 proves the shipped `bits = 6` is below it.  `9` is
therefore the SMALLEST width that clears the floor, and — per Finding 2 — `63` is out of reach.

`idealPhysEnvG9` is `matchedEnvG`'s layout with the width column re-tiled at `9 = 3·3`:

    bits = 9,  w = wMul = 3,  numWin = 3,  cm = 9,  N = 55,  Ninv = 391,
    everything else VERBATIM from `matchedEnvG` — including `wExp = 2`, `wMul = 3`,
    `numMults = 3`, `nExp = 6`, `nA = 4`, `W = 5`, `tSize = 32`, `gSep = 3`, `pieceLen = 4`,
    and the whole base layout `pBase/wBase/addrZone/regBase/accBase/addBase/expWire/recBase/ctrl`.

⚠ `wMul = 3` is NOT incidental.  §4 proves the fuel constant is a function of `wMul` alone, so
keeping it at `matchedEnvG`'s value is what makes `55` here the SAME constant as at `bits = 63`,
and what makes `idealPhysArrs`'s `(kL, kH) = (2, 3)` `Tbar` fork the correct one here too
(`PhysLayoutEnv.masked_phase_flip_shape`: the shape is `((wExp+wMul)/2, …)`, and `wExp + wMul = 5`
at both environments).

MEASURED at `(idealPhysEnvG9, idealPhysArrs)` by `#eval` — recorded, not claimed:
`F_call = 49`, `F_low = 52`, `F_fix = 55`; 37 095 AST nodes; 152 distinct wires; `wireBound = 1401`;
`lowerReady = true`, `classicalOK = true`, `callsWellFormed idealEnvLive = true` at fuel 55. -/

/-- **★★★★★ THE KERNEL-REACHABLE PHYS-LAYOUT ENVIRONMENT.**  `matchedEnvG` re-tiled at `bits = 9`. -/
def idealPhysEnvG9 : VarEnv :=
  [ ("w", 3), ("wExp", 2), ("wMul", 3), ("W", 5), ("bits", 9), ("gSep", 3), ("pieceLen", 4)
  , ("pBase", 0), ("wBase", 200), ("addrZone", 400)
  , ("qStart", 0), ("numWin", 3), ("tSize", 32)
  , ("cb", 0), ("ctrl", 1400), ("cm", 9), ("N", 55), ("Ninv", 391), ("kOff", 7)
  , ("regBase", 900), ("accBase", 1000), ("addBase", 1100)
  , ("expWire", 1200), ("recBase", 1300), ("numMults", 3), ("nExp", 6), ("nA", 4) ]

/-- **ALL NINE ARITHMETIC GUARDS**, in `MatchedEnvLayout.matchedEnv_arithmetic`'s order.  `N` odd;
`N < 2^bits`; `N · Ninv ≡ 1 (mod 2^bits)` (`55 · 391 = 21505 = 42·512 + 1`); the uncompute constant
surviving truncated subtraction (`2^9 − 391 = 121 ≠ 0` — the exact defect `fullEnvG`'s comment
records); `tSize = 2^W`; `nExp = numMults·wExp`; `bits = w·numWin`; `cm ≤ bits`; `kOff < N`. -/
theorem idealPhysEnv9_arithmetic :
    (physEnvOf idealPhysEnvG9 "N" % 2 = 1)
    ∧ (physEnvOf idealPhysEnvG9 "N" < 2 ^ physEnvOf idealPhysEnvG9 "bits")
    ∧ (physEnvOf idealPhysEnvG9 "N" * physEnvOf idealPhysEnvG9 "Ninv"
        % 2 ^ physEnvOf idealPhysEnvG9 "bits" = 1)
    ∧ ((2 ^ physEnvOf idealPhysEnvG9 "bits" - physEnvOf idealPhysEnvG9 "Ninv")
        % 2 ^ physEnvOf idealPhysEnvG9 "bits" ≠ 0)
    ∧ (physEnvOf idealPhysEnvG9 "tSize" = 2 ^ physEnvOf idealPhysEnvG9 "W")
    ∧ (physEnvOf idealPhysEnvG9 "nExp"
        = physEnvOf idealPhysEnvG9 "numMults" * physEnvOf idealPhysEnvG9 "wExp")
    ∧ (physEnvOf idealPhysEnvG9 "bits"
        = physEnvOf idealPhysEnvG9 "w" * physEnvOf idealPhysEnvG9 "numWin")
    ∧ (physEnvOf idealPhysEnvG9 "cm" ≤ physEnvOf idealPhysEnvG9 "bits")
    ∧ (physEnvOf idealPhysEnvG9 "kOff" < physEnvOf idealPhysEnvG9 "N") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (55 : Nat) % 2 = 1; norm_num
  · show (55 : Nat) < 2 ^ 9; norm_num
  · show (55 : Nat) * 391 % 2 ^ 9 = 1; norm_num
  · show ((2 : Nat) ^ 9 - 391) % 2 ^ 9 ≠ 0; norm_num
  · show (32 : Nat) = 2 ^ 5; norm_num
  · show (6 : Nat) = 3 * 2; norm_num
  · show (9 : Nat) = 3 * 3; norm_num
  · show (9 : Nat) ≤ 9; norm_num
  · show (7 : Nat) < 55; norm_num

/-- **THE EIGHT LAYOUT-DISJOINTNESS CONJUNCTS**, mirroring
`MatchedEnvLayout.matchedEnv_layout_disjoint`.  `cosetRegisterWidth 9 3 4 = 27` (against `189` at
`bits = 63`) and `addrZoneWidth 3 2 3 = 66`, so the inherited base layout has room to spare. -/
theorem idealPhysEnv9_layout_disjoint :
    (physEnvOf idealPhysEnvG9 "pBase"
        + cosetRegisterWidth (physEnvOf idealPhysEnvG9 "bits") (physEnvOf idealPhysEnvG9 "gSep")
            (physEnvOf idealPhysEnvG9 "pieceLen")
        ≤ physEnvOf idealPhysEnvG9 "wBase")
    ∧ (physEnvOf idealPhysEnvG9 "wBase"
        + cosetRegisterWidth (physEnvOf idealPhysEnvG9 "bits") (physEnvOf idealPhysEnvG9 "gSep")
            (physEnvOf idealPhysEnvG9 "pieceLen")
        ≤ physEnvOf idealPhysEnvG9 "addrZone")
    ∧ (physEnvOf idealPhysEnvG9 "addrZone"
        + addrZoneWidth (physEnvOf idealPhysEnvG9 "numWin") (physEnvOf idealPhysEnvG9 "wExp")
            (physEnvOf idealPhysEnvG9 "wMul")
        ≤ physEnvOf idealPhysEnvG9 "regBase")
    ∧ (physEnvOf idealPhysEnvG9 "regBase" + physEnvOf idealPhysEnvG9 "bits"
        ≤ physEnvOf idealPhysEnvG9 "accBase")
    ∧ (physEnvOf idealPhysEnvG9 "accBase" + physEnvOf idealPhysEnvG9 "bits"
        ≤ physEnvOf idealPhysEnvG9 "addBase")
    ∧ (physEnvOf idealPhysEnvG9 "addBase" + physEnvOf idealPhysEnvG9 "bits"
        ≤ physEnvOf idealPhysEnvG9 "expWire")
    ∧ (physEnvOf idealPhysEnvG9 "expWire" + physEnvOf idealPhysEnvG9 "wExp"
        ≤ physEnvOf idealPhysEnvG9 "recBase")
    ∧ (physEnvOf idealPhysEnvG9 "recBase" + physEnvOf idealPhysEnvG9 "nExp"
        ≤ physEnvOf idealPhysEnvG9 "ctrl") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) + cosetRegisterWidth 9 3 4 ≤ 200; norm_num [cosetRegisterWidth]
  · show (200 : Nat) + cosetRegisterWidth 9 3 4 ≤ 400; norm_num [cosetRegisterWidth]
  · show (400 : Nat) + addrZoneWidth 3 2 3 ≤ 900; norm_num [addrZoneWidth, addrWindowStride]
  · show (900 : Nat) + 9 ≤ 1000; norm_num
  · show (1000 : Nat) + 9 ≤ 1100; norm_num
  · show (1100 : Nat) + 9 ≤ 1200; norm_num
  · show (1200 : Nat) + 2 ≤ 1300; norm_num
  · show (1300 : Nat) + 6 ≤ 1400; norm_num

/-- **THE CROSS-BLOCK READ REPAIR'S TWO SIDE CONDITIONS**, the REAL MULTIPLICAND TILING, and the
IDEAL-QFT COHERENT EXPONENT ZONE (`PhysLayoutEnv` §3b's genuinely new guard) — all at `bits = 9`. -/
theorem idealPhysEnv9_read_tiling_and_exponent_zone :
    (physEnvOf idealPhysEnvG9 "nA" % physEnvOf idealPhysEnvG9 "wExp" = 0)
    ∧ (physEnvOf idealPhysEnvG9 "nExp" - physEnvOf idealPhysEnvG9 "nA"
        ≤ physEnvOf idealPhysEnvG9 "nA")
    ∧ (physEnvOf idealPhysEnvG9 "bits"
        = physEnvOf idealPhysEnvG9 "wMul" * physEnvOf idealPhysEnvG9 "numWin")
    ∧ (physEnvOf idealPhysEnvG9 "expWire"
        + physEnvOf idealPhysEnvG9 "numMults" * physEnvOf idealPhysEnvG9 "wExp"
        ≤ physEnvOf idealPhysEnvG9 "recBase")
    ∧ (physEnvOf idealPhysEnvG9 "recBase"
        + physEnvOf idealPhysEnvG9 "numMults" * physEnvOf idealPhysEnvG9 "wExp"
        ≤ physEnvOf idealPhysEnvG9 "ctrl") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (4 : Nat) % 2 = 0; norm_num
  · show (6 : Nat) - 4 ≤ 4; norm_num
  · show (9 : Nat) = 3 * 3; norm_num
  · show (1200 : Nat) + 3 * 2 ≤ 1300; norm_num
  · show (1300 : Nat) + 3 * 2 ≤ 1400; norm_num

/-- **★★★★★ THE WIDTH FLOOR IS CLEARED, AND `9` IS THE SMALLEST WIDTH THAT CLEARS IT** — the second
conjunct is what makes "smallest" a statement rather than a claim. -/
theorem idealPhysEnv9_clears_the_width_floor :
    9 ≤ physEnvOf idealPhysEnvG9 "bits"
    ∧ physEnvOf idealPhysEnvG9 "bits" = 9
    ∧ ¬ (9 ≤ physEnvOf idealEnvG "bits") := by
  refine ⟨?_, rfl, ?_⟩
  · show (9 : Nat) ≤ 9; norm_num
  · show ¬ ((9 : Nat) ≤ 6); norm_num

/-- ⚠★★★★★ **EVERY LOOP BOUND THE EMPTY ENVIRONMENT WOULD ZERO IS POSITIVE HERE** — `PhysLayoutEnv`
§5's non-degeneracy block, re-established at this environment, and `idealPhysEnvG9 ≠ []` derived
from it rather than asserted. -/
theorem idealPhysEnv9_is_non_degenerate :
    0 < physEnvOf idealPhysEnvG9 "numMults"
    ∧ 0 < physEnvOf idealPhysEnvG9 "wExp"
    ∧ 0 < physEnvOf idealPhysEnvG9 "wMul"
    ∧ 0 < physEnvOf idealPhysEnvG9 "numWin"
    ∧ 0 < physEnvOf idealPhysEnvG9 "nA"
    ∧ 0 < physEnvOf idealPhysEnvG9 "nExp"
    ∧ idealPhysEnvG9 ≠ [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) < 3; norm_num
  · show (0 : Nat) < 2; norm_num
  · show (0 : Nat) < 3; norm_num
  · show (0 : Nat) < 3; norm_num
  · show (0 : Nat) < 4; norm_num
  · show (0 : Nat) < 6; norm_num
  · intro h
    have hpos : 0 < physEnvOf idealPhysEnvG9 "numMults" := by show (0 : Nat) < 3; norm_num
    rw [h] at hpos
    have hz : physEnvOf [] "numMults" = 0 := rfl
    rw [hz] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- **THE `ArrEnv` FORK IS THE RIGHT ONE HERE TOO.**  `PhysLayoutEnv.masked_phase_flip_shape` reads
the shape off the environment as `((wExp+wMul)/2, (wExp+wMul) − (wExp+wMul)/2)`.  At
`idealPhysEnvG9` that is `(2, 3)` — identical to `idealPhysEnvG`, and different from `idealEnvG`'s
`(1, 2)`.  So `idealPhysArrs`'s `Tbar := tbarGE tSrc 2 3` is correct at this environment, and
`PhysLayoutEnv.forking_Tbar_is_necessary` (the named wire `204`) applies unchanged. -/
theorem idealPhysEnv9_asks_for_the_forked_Tbar :
    (physEnvOf idealPhysEnvG9 "wExp" + physEnvOf idealPhysEnvG9 "wMul") / 2 = 2
    ∧ (physEnvOf idealPhysEnvG9 "wExp" + physEnvOf idealPhysEnvG9 "wMul")
        - (physEnvOf idealPhysEnvG9 "wExp" + physEnvOf idealPhysEnvG9 "wMul") / 2 = 3
    ∧ physEnvOf idealPhysEnvG9 "wExp" + physEnvOf idealPhysEnvG9 "wMul"
      = physEnvOf idealPhysEnvG "wExp" + physEnvOf idealPhysEnvG "wMul" := by
  refine ⟨?_, ?_, ?_⟩
  · show (2 + 3 : Nat) / 2 = 2; norm_num
  · show (2 + 3 : Nat) - (2 + 3) / 2 = 3; norm_num
  · show (2 + 3 : Nat) = 2 + 3; norm_num

/-! ### §3b. ★★★★★★ THE INSTANTIATION ITSELF -/

/-- **★★★★★★ THE PROGRAM, INSTANTIATED AT THE WIDE ENVIRONMENT, AT THE MEASURED FUEL.**

`55` is `F_fix` at this environment (and at `idealPhysEnvG`, and at every `bits ∈ {9,12,15,21,63}`
with `wMul = 3`).  It is NOT the `hasCall` threshold, which is `49` — §2 is why that distinction is
in the definition rather than in a comment. -/
def idealPhysInst9 : Circ := idealProgAt idealEnvLive idealPhysEnvG9 idealPhysArrs 55

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- ★★★★★★ **G5 — `hasCall = false` AT `bits = 9`, BY `rfl`.**

37 095 AST nodes.  Measured cost: ≈ 158 s elaboration + 122 s type-checking, ≈ 18.5 GB peak.
⚠ That is why `maxHeartbeats` is lifted here, and it is the whole reason Finding 2 exists: the
same shape at `idealPhysEnvG` is 594 137 nodes and does not finish at all. -/
theorem idealPhysInst9_is_call_free : idealPhysInst9.hasCall = false := rfl

/-- ⚠★★★★★ **TIGHTNESS — THE CONSTANT IS LOAD-BEARING, NOT PICKED.**

At fuel `48` a `.call` survives, so the instantiation does not lower at all.  Together with
`idealPhysInst9_is_call_free` this brackets the threshold; and it is the SAME bracket as at
`idealPhysEnvG` (`48 → true`, `49 → false`), which §4 explains. -/
theorem idealPhysInst9_fuel_48_is_not_enough :
    (idealProgAt idealEnvLive idealPhysEnvG9 idealPhysArrs 48).hasCall = true := rfl

/-- **★★★★★ THE PROGRAM LOWERS AT `bits = 9`, AT EVERY `dim` AND `off` — DISCHARGED, NOT ASSUMED.**

`Semantics.idealQFT_program_lowers_at` is `lowerReadyUC`-based and holds at every variable
environment, fuel, dimension and offset PROVIDED the instantiation is call-free.  That proviso is
now a theorem here, so `toBaseCom!`'s `.getD Com.cskip` fallback provably never fires. -/
theorem idealPhysInst9_lowers (dim off : Nat) :
    (idealPhysInst9.toBaseCom idealPhysArrs dim idealPhysEnvG9 off).isSome = true :=
  idealQFT_program_lowers_at idealPhysEnvG9 idealPhysArrs dim 55 off idealPhysInst9_is_call_free

/-- ★★★★★★ **M10 AT `bits = 9`, WITH THE `∃ c` HALF DISCHARGED.**

This is `PhysLayoutEnv.m10_seam_at_idealPhysEnv` with `hcall` REMOVED: the existential is supplied
by `idealPhysInst9_lowers`, so the only hypothesis left is Task A's channel identification.

⚠ Task A is CARRIED, NEVER CLAIMED — nothing in this file is evidence that the program's channel
equals `measuredUnaryPipeline`'s.  And `bits = 9` does not reconcile with `matchedS`; §5. -/
theorem m10_seam_at_idealPhysEnv9 (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (hTaskA : ProgramChannelMatchesMeasuredOracleAt idealEnvLive idealPhysEnvG9 idealPhysArrs 55 S
      wEmax wMmax cm rest ginv y_inv_inv params off) :
    ProgramLoweringRealisesPhysAt idealEnvLive idealPhysEnvG9 idealPhysArrs 55 S wEmax wMmax
      cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB off :=
  programLowering_realises_phys_of_channel_matches_at idealEnvLive idealPhysEnvG9 idealPhysArrs 55
    S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv params hwX hwY hnXeq hnYeq hb1
    hbudget2 hstc hA hB off hTaskA

/-- ⚠★★★★★ **AND THE `∃ c` HALF IS NOT A `cskip` FALLBACK** — the lowering is `isSome` at the very
dimension M10 uses, `fullDimM S wEmax wMmax cm rest`.  Stated separately so `m10_seam_at_idealPhysEnv9`
cannot be read as satisfying its existential vacuously. -/
theorem m10_existential_is_real_at_idealPhysEnv9 (S : EHWeldSetting)
    (wEmax wMmax cm rest off : Nat) :
    ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      idealPhysInst9.toBaseCom idealPhysArrs (fullDimM S wEmax wMmax cm rest) idealPhysEnvG9 off
        = some c :=
  Option.isSome_iff_exists.mp (idealPhysInst9_lowers (fullDimM S wEmax wMmax cm rest) off)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_arithmetic
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_layout_disjoint
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_read_tiling_and_exponent_zone
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_clears_the_width_floor
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_is_non_degenerate
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysEnv9_asks_for_the_forked_Tbar
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysInst9_is_call_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysInst9_fuel_48_is_not_enough
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.idealPhysInst9_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.m10_seam_at_idealPhysEnv9
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.m10_existential_is_real_at_idealPhysEnv9

/-! ## §4. ★★★★★★ THE FUEL CONSTANT IS ATTRIBUTABLE TO `wMul` — ONE VARIABLE, NAMED.

`CircHasCallFold.loop_bounds_do_not_affect_call_freeness` proves loop TRIP COUNTS cannot move the
threshold, and warns that an `ite`-guarded recursive gadget's DEPTH still can.  §4 measures which
entry that is, for this program.

Moving each of `bits`, `numWin`, `cm`, `W`, `tSize`, `numMults`, `N` one at a time from its
`idealEnvG` value to its `idealPhysEnvG` value leaves `F_call = 37` unchanged.  Moving `wMul` from
`1` to `3` moves it to `49`.  `wMul` reaches `ge2021Unlookup` as `w := wExp + wMul`, which sets
`maskedPhaseFlips`' `(kL, kH) = (w/2, w − w/2)` and hence the unary QROM's recursion depth
(`GidneyPrograms.lean:770-774`).

⚠ And the `ArrEnv` is controlled for: the whole comparison is re-run under both `arrs` and
`idealPhysArrs` and gives the same two answers, so the forked `Tbar` — which `maskedPhaseFlips`
reads through an `ite` and which therefore COULD have moved the threshold — is not the cause.

§4 proves the attribution at a NAMED FUEL, at `bits = 6` where the terms are 10 000 nodes. -/

/-- `idealEnvG` with `wMul` changed from `1` to `3` and NOTHING else.  Its tiling guards still hold:
`bits = 6 = w·numWin = 3·2 = wMul·numWin`. -/
def wMul3EnvG : VarEnv :=
  [ ("w",3), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",2), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

/-- **THE TWO ENVIRONMENTS DIFFER IN EXACTLY ONE ENTRY.**  Every name the program reads agrees
except `wMul`.  Without this the next theorem would not be attributable. -/
theorem wMul3EnvG_differs_only_in_wMul :
    physEnvOf wMul3EnvG "wMul" = 3 ∧ physEnvOf idealEnvG "wMul" = 1
    ∧ physEnvOf wMul3EnvG "bits" = physEnvOf idealEnvG "bits"
    ∧ physEnvOf wMul3EnvG "w" = physEnvOf idealEnvG "w"
    ∧ physEnvOf wMul3EnvG "numWin" = physEnvOf idealEnvG "numWin"
    ∧ physEnvOf wMul3EnvG "cm" = physEnvOf idealEnvG "cm"
    ∧ physEnvOf wMul3EnvG "W" = physEnvOf idealEnvG "W"
    ∧ physEnvOf wMul3EnvG "tSize" = physEnvOf idealEnvG "tSize"
    ∧ physEnvOf wMul3EnvG "numMults" = physEnvOf idealEnvG "numMults"
    ∧ physEnvOf wMul3EnvG "N" = physEnvOf idealEnvG "N"
    ∧ physEnvOf wMul3EnvG "nExp" = physEnvOf idealEnvG "nExp"
    ∧ physEnvOf wMul3EnvG "nA" = physEnvOf idealEnvG "nA" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- ★★★★★★ **AND THAT ONE ENTRY MOVES THE FUEL THRESHOLD — WITH THE `ArrEnv` HELD FIXED.**

Conjuncts (i)–(ii) are the attribution: at fuel `48`, under the SAME array environment `arrs`,
`idealEnvG` (`wMul = 1`) is already call-free and `wMul3EnvG` (`wMul = 3`) is not.  With
`wMul3EnvG_differs_only_in_wMul` that pins the cause to one entry.

Conjuncts (iii)–(iv) are the CONTROL FOR THE OTHER VARIABLE.  Re-running the same pair under
`idealPhysArrs` — the forked `Tbar` — reproduces both answers exactly.  So the array environment,
which `maskedPhaseFlips` reads through an `ite` and could in principle have moved the threshold, is
NOT the cause either.  Without (iii)–(iv) the comparison would confound `wMul` with the fork.

⇒ the extra twelve units of fuel `idealPhysEnvG` needs are bought by `wMul`, not by `bits`,
`numWin`, the layout or the `ArrEnv` — which is why `55` transfers from `bits = 9` to `bits = 63`
unchanged. -/
theorem fuel_threshold_moves_with_wMul_alone :
    (idealProgAt idealEnvLive idealEnvG arrs 48).hasCall = false
    ∧ (idealProgAt idealEnvLive wMul3EnvG arrs 48).hasCall = true
    ∧ (idealProgAt idealEnvLive idealEnvG idealPhysArrs 48).hasCall = false
    ∧ (idealProgAt idealEnvLive wMul3EnvG idealPhysArrs 48).hasCall = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **THE SAME `wMul` AT ALL THREE WIDE ENVIRONMENTS** — `idealPhysEnvG9`, `idealPhysEnvG`, and the
`bits = 6` probe — so §4's conclusion is what licenses reusing the constant `55`. -/
theorem wMul_agrees_across_the_wide_environments :
    physEnvOf idealPhysEnvG9 "wMul" = physEnvOf idealPhysEnvG "wMul"
    ∧ physEnvOf wMul3EnvG "wMul" = physEnvOf idealPhysEnvG "wMul"
    ∧ physEnvOf idealPhysEnvG "wMul" = 3 :=
  ⟨rfl, rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.wMul3EnvG_differs_only_in_wMul
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.fuel_threshold_moves_with_wMul_alone
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.wMul_agrees_across_the_wide_environments

/-! ## §5. ⚠ G7 — THE PARAMETER RECONCILIATION, AND THE RESIDUE, AS THEOREMS. -/

/-- ⚠★★★★★★ **`bits = 9` CLEARS THE FLOOR AND DOES **NOT** RECONCILE THE INSTANCES.**

`SeamInstanceImpossibility.InstancesAreReconciled S programBits` is `EHNoWrap S ∧ programBits =
S.bits`, and `matchedS.bits = 63` (`PhysLayoutEnv.idealPhysEnv_bits_and_setting`).  So the
obligation `PhysLayoutEnv.idealPhysEnv_reconciles_the_instances` discharges at `bits = 63` is
REFUTED at `bits = 9`, at the same `S`.

⇒ **G7's reconciliation still needs `idealPhysEnvG`, and §3 is a rehearsal of it, not a replacement
for it.**  Recorded as a refutation so §3 cannot be quoted as "the matched instance exists". -/
theorem env9_clears_the_floor_but_does_not_reconcile :
    9 ≤ physEnvOf idealPhysEnvG9 "bits"
    ∧ ¬ InstancesAreReconciled matchedS (physEnvOf idealPhysEnvG9 "bits") := by
  refine ⟨idealPhysEnv9_clears_the_width_floor.1, ?_⟩
  intro h
  have hb : physEnvOf idealPhysEnvG "bits" = matchedS.bits :=
    idealPhysEnv_bits_and_setting.2.2.1
  have h63 : physEnvOf idealPhysEnvG "bits" = 63 := idealPhysEnv_bits_and_setting.1
  have h9 : physEnvOf idealPhysEnvG9 "bits" = 9 := idealPhysEnv9_clears_the_width_floor.2.1
  have := h.2
  rw [h9, ← hb, h63] at this
  exact absurd this (by norm_num)

/-- ⚠★★★★★★ **THE RESIDUE, EXACTLY.**

Three facts, together: the width floor is cleared at this environment; the fuel constant is the one
`idealPhysEnvG` needs (§4, via `wMul`); and the `bits = 63` instantiation is nevertheless NOT
available — `PhysLayoutEnv.program_lowers_at_idealPhysEnv` still takes `hcall` as a hypothesis, and
this module supplies no instance of it.

The third conjunct is written as an implication rather than as an assertion precisely because it is
the thing that is missing: it says only that IF the `bits = 63` instantiation were call-free at the
same fuel, the lowering would follow — which is `Semantics.idealQFT_program_lowers_at`, already
proved, and is exactly the shape whose ANTECEDENT is out of kernel reach (40 GB / 51 min CPU without
a result, measured). -/
theorem the_residue_at_bits_63 (dim off : Nat) :
    9 ≤ physEnvOf idealPhysEnvG9 "bits"
    ∧ physEnvOf idealPhysEnvG9 "wMul" = physEnvOf idealPhysEnvG "wMul"
    ∧ ((idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs 55).hasCall = false →
        ((idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs 55).toBaseCom idealPhysArrs dim
          idealPhysEnvG off).isSome = true) := by
  refine ⟨idealPhysEnv9_clears_the_width_floor.1, rfl, ?_⟩
  intro hcall
  exact idealQFT_program_lowers_at idealPhysEnvG idealPhysArrs dim 55 off hcall

/-- ⚠★★★★★ **AND THE `hcall` GUARD IS NOT A SUBSTITUTE FOR SATURATION AT `bits = 9` EITHER.**

§2 proves the guard fails to pin the circuit at `idealEnvG`; the shape of that failure is a property
of `Circ.instantiate`, not of a particular environment.  `idealPhysInst9_is_call_free` is therefore
NOT a claim that fuel `55` saturates at `bits = 9` — that is an `#eval` measurement (§3's
docstring).  This theorem records the two statements side by side so the stronger one is never read
off the weaker one. -/
theorem call_freeness_is_weaker_than_saturation :
    idealPhysInst9.hasCall = false
    ∧ (Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor).hasCall = false
    ∧ Circ.instantiate idealEnvLive arrs 37 idealEnvG ge2021IdealQFTFullShor
        ≠ ge2021IdealQFTFullShorInst :=
  ⟨idealPhysInst9_is_call_free, hasCall_false_does_not_pin_the_circuit.1,
   hasCall_false_does_not_pin_the_circuit.2.1⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.env9_clears_the_floor_but_does_not_reconcile
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.the_residue_at_bits_63
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance.call_freeness_is_weaker_than_saturation

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysInstance
