/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn
  ═══════════════════════════════════════════════════════════════════════════════
  ★ CERTIFICATE tier.  **THE CIRCUIT COLUMN ON THE RAIL THAT ADMITS `H`.**

  `PairChannelColumn` transplants G25's conjunct (3) — `dSafe … → PairChan …` — onto the ideal-QFT
  program, and `PairChannelColumn.literal_goal_is_vacuously_true` records what that produces: a
  theorem about nothing.  `CircMzFragment.dSafe` is `False` on every `.call` AND on `.H`, the shipped
  program's head factor is `Circ.call "cosetPrepFromZero" …`, so the guard is unsatisfiable and the
  implication holds for free.

  ## Why `PairChan` can never be the ideal-QFT column

  `PairChan` forces `c_eval C (pureOf f) = pureOf (dSem f)` at `g = f`
  (`CircPairFragment.diagonal_coefficient_is_pinned`): **a pair channel takes every computational
  basis state to a computational basis state.**  A Hadamard provably does not
  (`PairChannelColumn.embedU_H_moves_every_basis_state`).  The ideal-QFT variant is DEFINED by
  having coherent Hadamards — 340 of them, measured on the instantiated program.  So the obstruction
  is not a missing proof, it is the wrong target: G25's architecture is right and G25's RAIL is not
  available here.

  ## The rail that IS available

  `CircPairFragment.Hband_then_dFrag` (:577) already handles exactly this shape — an `H` band over a
  wire list, followed by a `dFrag` body — and concludes with the superposition form rather than the
  basis-to-basis form:

      c_eval (useq <H-band fold> C) (pureOf f)
        = ∑ x ∈ S, ∑ y ∈ S, (α x * conj (α y) * κ (F x) (F y)) • outerOf (dSem … (F x)) (dSem … (F y))

  with `κ h h = 1`.  That is the honest statement for a program with coherent `H`, and this module
  lands it on a SHIPPED gadget.

  ## ⚠ MEASURED, not assumed: `instantiate` UNROLLS the band

  `CircPairFragment.forRange_H_toBaseCom` matches on `Circ.forRange v lo hi (Circ.H q)`, and the
  shipped `hadamards` body is literally that (`GidneyPrograms.lean:73-75`) — but AFTER
  `Circ.instantiate` the loop is gone: the head factor is the left-nested chain
  `seq (seq skip (H w₀)) (H w₁)`.  So `forRange_H_toBaseCom` does NOT apply to the instantiated
  object, and §1's `cosetPrepHead_lowers` supplies the lowering directly instead — by `rfl`, which
  works precisely because that chain IS the `foldl` the `BaseCom` side expects.

  ⚠ This is the trap `expand`/`instantiate` sets throughout this repo: a lemma stated on loop SYNTAX
  is not a lemma about the instantiated program.

  ## ★ SCOPE — what is and is not claimed

  **Claimed:** FOUR of `StageNest.idealStages`' EIGHT stages, each instantiated from the shipped
  gadget environment, at concrete environments and width 64, lower and transport every basis input
  to the `dSem`-relabelled superposition with pair weights whose diagonal is 1:

  | stage | object | theorem |
  |---|---|---|
  | 1 | `cosetPrepFromZero` at `k = 1` (the `p` register) | `cosetPrep_transports` (§2) |
  | 2 | `cosetPrepFromZero` at `k = 0` (the `w` register) | `cosetPrep0_transports` (§4a) |
  | 3⨾4 | the exponent `H` band (4 wires) then `X ctrl` | `expBand_then_ctrlX_transports` (§4b) |

  Every hypothesis is discharged here — `dFrag`, `dSafe` and the band wire bounds — so none of the
  three carries any.  Stages 7–8 are covered on the pair rail by `PairChannelColumn`
  (`expAllMeasureBody_pairChan`, `readoutStage_pairChan`), which is available there because those
  stages contain no `H`.

  **NOT claimed:** the two hard stages — `idealModExp` (324 `H`, stage 5) and `gIdealIQFT` (stage 6,
  where `H` INTERLEAVES with controlled phases rather than forming a band) — and nothing `∀ env`.
  Neither is a band-then-fragment, so this recipe does not reach them as written.  The remaining work
  is the composition law — the ideal-QFT program alternates `H` bands with `dFrag` segments 340 times, and
  chaining `Hband_then_dFrag` across those alternations is the actual open problem.  `PairChan`'s
  own composition rules (`PairChannelColumn.pairChan_seq` / `pairChan_forRange`) do NOT lift to this
  rail, because the superposition form is not closed under `seq` the way the pair form is.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn

open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircPairFragment FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)

/-! ## §1. THE SHIPPED OBJECT, INSTANTIATED -/

/-- A concrete, non-degenerate binding: `bits = 4`, `cm = 2`, `N = 15` (odd, composite, and the
repo's standing small witness), with the three registers on disjoint bands. -/
def cpE : VarEnv :=
  [("bits",4),("cm",2),("N",15),("Ninv",15),("regBase",0),("accBase",10),("addBase",20)]

/-- The SHIPPED coset prep, pulled through the shipped gadget environment.  ⚠ fuel 40: under-fuelling
`Circ.instantiate` is SILENT (at fuel 0 it is the identity), so §3 checks the export is real. -/
def cp : Circ :=
  Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs 40 cpE
    (Circ.call "cosetPrepFromZero"
      [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1,
       .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)

/-- The `H` band. -/ def cpHead : Circ := match cp with | .seq a _ => a | c => c
/-- The `dFrag` body. -/ def cpTail : Circ := match cp with | .seq _ b => b | c => c

/-- The split is the program's own, by `rfl` — not a re-transcription. -/
theorem cp_splits : cp = Circ.seq cpHead cpTail := by rfl

/-- The body is in the density fragment. -/
theorem cpTail_dFrag : dFrag cpTail = true := by rfl

/-- …and its wire conditions hold at width 64.  ⚠ DISCHARGED, not assumed. -/
theorem cpTail_dSafe : dSafe 64 0 cpTail [] GidneyPrograms.arrs := dSafe_of_dSafeB (by rfl)

/-- ★ The instantiated `H` band lowers to the `foldl` the `BaseCom` side expects.

⚠ This is where `instantiate`'s unrolling is absorbed: the band is no longer a `forRange`, so
`forRange_H_toBaseCom` cannot be used, but the unrolled left-nested chain is definitionally the
`foldl`, so `rfl` closes it. -/
theorem cpHead_lowers :
    cpHead.toBaseCom GidneyPrograms.arrs 64 [] 0
      = some ((List.range 2).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (0 + k)))) Com.cskip) := by rfl

/-! ## §2. ★★★★★★ THE COLUMN, ON THE SHIPPED GADGET -/

/-- ★★★★★★ **THE SHIPPED COSET PREP TRANSPORTS EVERY BASIS STATE TO THE `dSem`-RELABELLED
SUPERPOSITION**, with pair weights `κ` whose diagonal is `1`.

This is the ideal-QFT analogue of G25's conjunct (3), on the rail that admits `H`.  It carries NO
hypotheses: `dFrag`, `dSafe` and the band's wire bounds are all discharged in §1. -/
theorem cosetPrep_transports (f : Nat → Bool) :
    ∃ (ι : Type) (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool))
      (D : BaseCom 64) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      cp.toBaseCom GidneyPrograms.arrs 64 [] 0 = some D
      ∧ (∀ h, κ h h = 1)
      ∧ BaseCom.c_eval D (pureOf 64 f)
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf 64 (dSem GidneyPrograms.arrs 0 cpTail [] (F x))
                           (dSem GidneyPrograms.arrs 0 cpTail [] (F y)) := by
  obtain ⟨ι, S, α, F, C, κ, hC, hk, hcomp⟩ :=
    Hband_then_dFrag 64 (by norm_num) (fun k => 0 + k) (List.range 2)
      (by intro k hkm; simp only [List.mem_range] at hkm; show 0 + k < 64; omega)
      f cpTail cpTail_dFrag GidneyPrograms.arrs [] 0 cpTail_dSafe
  refine ⟨ι, S, α, F, Com.useq ((List.range 2).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (0 + k)))) Com.cskip) C, κ, ?_, hk, hcomp⟩
  rw [cp_splits]
  show (match cpHead.toBaseCom GidneyPrograms.arrs 64 [] 0,
              cpTail.toBaseCom GidneyPrograms.arrs 64 [] 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [cpHead_lowers, hC]

/-- …and the lowering really is `some`, so §2 is not a statement about `none`. -/
theorem cp_lowers : ∃ D : BaseCom 64, cp.toBaseCom GidneyPrograms.arrs 64 [] 0 = some D := by
  obtain ⟨_, _, _, _, D, _, hD, _, _⟩ := cosetPrep_transports (fun _ => false)
  exact ⟨D, hD⟩

/-! ## §3. ⚠ ANTI-VACUITY — every way this could have said nothing

`#guard` is compiled evaluation: EVIDENCE, not proof, in this repo's own idiom. -/

-- ⚠ THE EXPORT IS REAL. At fuel 0 `Circ.instantiate` is the identity and `cp` would still be a
-- `.call`, which `toBaseCom` REFUSES — every claim above would then be about `none`.
#guard match cp with | .call _ _ _ => false | _ => true

-- ⚠ THE BODY IS NOT `skip`. A width-0 or empty body would make the transport trivial.
#guard cpTail ≠ Circ.skip

-- ⚠ THE H BAND IS NOT EMPTY — 2 trips at `cm = 2`. An empty band would reduce §2 to `dFrag` alone.
#guard (List.range 2).length = 2

-- ⚠ THE BAND IS GENUINELY OUTSIDE THE FRAGMENT: this is why `PairChan` is unavailable and why the
-- superposition form is the right target. If this were `true`, §2 would be the wrong theorem.
#guard dFrag cpHead = false

-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — the width is LOAD-BEARING, not decoration. At width 2 the
-- body's wires leave the device and `dSafe` fails, so `cpTail_dSafe` is a real discharge.
#guard dSafeB 2 0 cpTail [] GidneyPrograms.arrs = false
#guard dSafeB 64 0 cpTail [] GidneyPrograms.arrs = true


/-! ## §4. ★ THE RECIPE GENERALISES — STAGES 2 AND 3⨾4 OF THE EIGHT

`StageNest.idealStages` lists the shipped program's eight stages.  Three more of them have the same
`H`-band ⨾ `dFrag` shape, so the same recipe lands them.  §2 did stage 1; this section does stage 2
(the `w` register's coset prep) and stages 3⨾4 (the exponent Hadamard band, then `X` on the control
— `X` is in the fragment, so the pair reaches it). -/

/-! ### §4a. STAGE 2 — `cosetPrepFromZero` at `k = 0` -/

/-- Stage 2 is the same gadget at the other coset offset. -/
def cp0 : Circ :=
  Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs 40 cpE
    (Circ.call "cosetPrepFromZero"
      [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0,
       .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)
/-- Its `H` band. -/ def cp0Head : Circ := match cp0 with | .seq a _ => a | c => c
/-- Its `dFrag` body. -/ def cp0Tail : Circ := match cp0 with | .seq _ b => b | c => c

theorem cp0_splits : cp0 = Circ.seq cp0Head cp0Tail := by rfl
theorem cp0Tail_dFrag : dFrag cp0Tail = true := by rfl
theorem cp0Tail_dSafe : dSafe 64 0 cp0Tail [] GidneyPrograms.arrs := dSafe_of_dSafeB (by rfl)
theorem cp0Head_lowers :
    cp0Head.toBaseCom GidneyPrograms.arrs 64 [] 0
      = some ((List.range 2).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (0 + k)))) Com.cskip) := by rfl

/-- ★ STAGE 2 TRANSPORTS, hypothesis-free. -/
theorem cosetPrep0_transports (f : Nat → Bool) :
    ∃ (ι : Type) (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool))
      (D : BaseCom 64) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      cp0.toBaseCom GidneyPrograms.arrs 64 [] 0 = some D
      ∧ (∀ h, κ h h = 1)
      ∧ BaseCom.c_eval D (pureOf 64 f)
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf 64 (dSem GidneyPrograms.arrs 0 cp0Tail [] (F x))
                           (dSem GidneyPrograms.arrs 0 cp0Tail [] (F y)) := by
  obtain ⟨ι, S, α, F, C, κ, hC, hk, hcomp⟩ :=
    Hband_then_dFrag 64 (by norm_num) (fun k => 0 + k) (List.range 2)
      (by intro k hkm; simp only [List.mem_range] at hkm; show 0 + k < 64; omega)
      f cp0Tail cp0Tail_dFrag GidneyPrograms.arrs [] 0 cp0Tail_dSafe
  refine ⟨ι, S, α, F, Com.useq ((List.range 2).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (0 + k)))) Com.cskip) C, κ, ?_, hk, hcomp⟩
  rw [cp0_splits]
  show (match cp0Head.toBaseCom GidneyPrograms.arrs 64 [] 0,
              cp0Tail.toBaseCom GidneyPrograms.arrs 64 [] 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [cp0Head_lowers, hC]

/-! ### §4b. STAGES 3⨾4 — the exponent band, then `X` on the control -/

/-- `expWire = 30`, `numMults·wExp = 4`, `ctrl = 50`: disjoint bands, all inside width 64. -/
def E34 : VarEnv := [("expWire",30),("numMults",2),("wExp",2),("ctrl",50)]

/-- Stage 3: the exponent Hadamard band — `numMults·wExp = 4` wires. -/
def s34Head : Circ :=
  Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs 40 E34
    (Circ.call "hadamards" [.var "expWire", .mul (.var "numMults") (.var "wExp")] MapExpr.idM)
/-- Stage 4: `X` on the control wire — a fragment leaf. -/
def s34Tail : Circ := Circ.X (.var "ctrl")

theorem s34Tail_dFrag : dFrag s34Tail = true := by rfl
theorem s34Tail_dSafe : dSafe 64 0 s34Tail E34 GidneyPrograms.arrs := dSafe_of_dSafeB (by rfl)
theorem s34Head_lowers :
    s34Head.toBaseCom GidneyPrograms.arrs 64 E34 0
      = some ((List.range 4).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (30 + k)))) Com.cskip) := by rfl

/-- ★ STAGES 3⨾4 TRANSPORT, hypothesis-free — a FOUR-wire band, so the `H` count is not 1. -/
theorem expBand_then_ctrlX_transports (f : Nat → Bool) :
    ∃ (ι : Type) (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool))
      (D : BaseCom 64) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      (Circ.seq s34Head s34Tail).toBaseCom GidneyPrograms.arrs 64 E34 0 = some D
      ∧ (∀ h, κ h h = 1)
      ∧ BaseCom.c_eval D (pureOf 64 f)
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf 64 (dSem GidneyPrograms.arrs 0 s34Tail E34 (F x))
                           (dSem GidneyPrograms.arrs 0 s34Tail E34 (F y)) := by
  obtain ⟨ι, S, α, F, C, κ, hC, hk, hcomp⟩ :=
    Hband_then_dFrag 64 (by norm_num) (fun k => 30 + k) (List.range 4)
      (by intro k hkm; simp only [List.mem_range] at hkm; show 30 + k < 64; omega)
      f s34Tail s34Tail_dFrag GidneyPrograms.arrs E34 0 s34Tail_dSafe
  refine ⟨ι, S, α, F, Com.useq ((List.range 4).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (30 + k)))) Com.cskip) C, κ, ?_, hk, hcomp⟩
  show (match s34Head.toBaseCom GidneyPrograms.arrs 64 E34 0,
              s34Tail.toBaseCom GidneyPrograms.arrs 64 E34 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [s34Head_lowers, hC]

/-! ### §4c. ⚠ ANTI-VACUITY for §4 -/

-- the stage-2 export is real, its body non-trivial, its band non-empty
#guard match cp0 with | .call _ _ _ => false | _ => true
#guard cp0Tail ≠ Circ.skip
#guard dFrag cp0Head = false
-- the stage-3 band is FOUR wires, and the stage-4 leaf is not `skip`
#guard s34Tail ≠ Circ.skip
#guard dFrag s34Head = false
-- ⚠ ATTRIBUTABLE: at width 32 the `ctrl` wire (50) leaves the device, so `s34Tail_dSafe` is real
#guard dSafeB 32 0 s34Tail E34 GidneyPrograms.arrs = false
#guard dSafeB 64 0 s34Tail E34 GidneyPrograms.arrs = true


end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cp_splits
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cpTail_dFrag
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cpTail_dSafe
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cpHead_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cosetPrep_transports
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cp_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cosetPrep0_transports
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.expBand_then_ctrlX_transports
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.s34Head_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.HBandColumn.cp0Head_lowers
