/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **M9 + M10 — RE-SCOPED, AND THE ANSWER IS "BOTH HALVES, AND THEY ARE DIFFERENT
  QUESTIONS".**

  The task as originally written asked to choose between (a) *build a layout-matched environment*
  and (b) *prove the seam is parametric in the environment, so M9 is unnecessary*.  That is a false
  dichotomy, and §1–§2 prove why:

  * **(b) IS TRUE OF THE STATEMENT.**  `MeasuredOracleTarget.ProgramLoweringRealisesPhys` mentions
    `idealEnvG` only as the environment handed to `Circ.instantiate` / `Circ.toBaseCom`.  Nothing in
    `RealisesPhys` — which is a real-valued equation between `physMarginalOf … C` and `P_phys` —
    reads the environment at all.  §1 therefore GENERALISES the seam over `(genv, V, aenv, fuel)`,
    re-proves the transport `programLowering_realises_phys_of_channel_matches_at` at an ARBITRARY
    environment, and proves (`seam_at_shipped_env_is_the_shipped_seam`, by `Iff.rfl`) that the
    shipped `MeasuredOracleTarget` statement is the specialisation at
    `(idealEnv, idealEnvG, arrs, 60000)`.  ⇒ **no re-instantiated environment is needed to STATE the
    seam, and none is needed to TRANSPORT it.**

  * **(a) IS STILL NEEDED FOR SATISFIABILITY**, and §2 says exactly where.  The seam's hypothesis is
    `ProgramChannelMatchesMeasuredOracle`: the program's lowered channel equals
    `measuredUnaryPipeline`'s.  The pipeline lives at an `EHWeldSetting S` whose `S.bits` is pinned
    by the capstone's own `hbits` to `eBaseDefaultVMul wEmax wMmax (cm+rest)`, and
    `Seam/SeamInstanceImpossibility.hbits_forces_width_floor` proves that value is `≥ 9`.  The
    shipped `idealEnvG` builds a `bits = 6` register.  §2 proves `S.bits ≠ physEnvOf idealEnvG
    "bits"` for every capstone-admissible tuple.

    ⚠ **AND THAT IS ALL §2 PROVES — say it plainly.**  "The two register widths cannot agree" is a
    theorem; "therefore the two CHANNELS cannot agree" is **not**, and is **not claimed anywhere in
    this file**.  The seam lives at the Hilbert dimension `fullDimM S wEmax wMmax cm rest`, which is
    a separate parameter from `S.bits`, and no lemma in this repo transports a `bits` disagreement
    to a `c_eval` disagreement.  What §2 delivers is a NAMED, PROVED obstruction to expecting the
    hypothesis to hold at `idealEnvG` — a reason to move the environment, not a refutation.
    §7's `clearing_the_floor_is_not_the_seam` keeps the two apart in the kernel.

  ⇒ **THE SCOPE TAKEN HERE IS (b) PROVED, THEN (a) DELIVERED AS THE SATISFIABILITY-SIDE FIX.**

  ## WHAT IS DELIVERED

  * §1  the env-parametric seam + transport + the `Iff.rfl` specialisation to the shipped statement.
  * §2  the width floor RECONCILED, not ignored: `9 ≤ bits` fails at `idealEnvG` (`6`) and holds at
        `idealPhysEnvG` (`63`); and the repo's own named obligation
        `SeamInstanceImpossibility.InstancesAreReconciled` is DISCHARGED at
        `(matchedS, idealPhysEnvBits)` while being REFUTED at `(matchedS, ge2021ProgramBits)`.
  * §3  `idealPhysEnvG`.  ⚠ **REUSE, NOT INVENTION** — it IS `Seam/MatchedEnvLayout.matchedEnvG`,
        so its nine arithmetic guards, eight layout-disjointness conjuncts and two read-repair
        conditions transfer VERBATIM (re-exported here at this file's accessor, by `rfl`).  What is
        NEW is the IDEAL-QFT-SPECIFIC layout guard: the coherent program's exponent zone is
        `numMults · wExp = 6` wires wide, not the recycled program's `wExp = 2`, and
        `matchedEnv_layout_disjoint` only ever proved the `wExp`-wide version.
  * §4  the `ArrEnv` FORK, and the silent-degeneracy trap as a THEOREM.  `maskedPhaseFlips` is
        reached with `(kL, kH) = ((wExp+wMul)/2, (wExp+wMul) − (wExp+wMul)/2)`
        (`GE2021Paper.lean:365-368` → `gLaRunwayAt` → `ge2021Unlookup`), which is `(1,2)` at
        `fullEnvG` and `(2,3)` here.  The shipped `arrs` binds `Tbar := tbarGE tSrc 1 2`.  Left
        unforked, the gadget's `ite (bitOf (idx "Tbar" …) mH) … skip` takes `skip` on every
        `mH ≥ 4` — a SILENTLY DROPPED CZ.  §4 proves it at a NAMED WIRE: `ppHigh + 4 = 204` is in
        the gadget's wire set under `idealPhysArrs` and is ABSENT under `arrs`.
  * §5  non-degeneracy that BLOCKS THE EMPTY ENVIRONMENT — every loop bound the degenerate `V = []`
        would send to `0` is proved positive here, `9 ≤ bits`, and `idealPhysEnvG ≠ []` follows.
  * §6  **M10**, stated at this environment and PROVED as an implication, conditional on Task A's
        channel identification — which is carried as a HYPOTHESIS and is NOT claimed.
  * §7  scope, as theorems — including `width_gap_does_not_refute_the_channel`, which **REFUTES**
        the tempting upgrade of §2 (*"the widths disagree, so the channels disagree"*) by taking
        `C := measuredUnaryPipeline` itself.  A width mismatch carries no information about
        `c_eval`; the gap sits in the kernel rather than in this docstring.

  ## ⚠ WHAT IS **NOT** PROVED HERE — read before quoting anything

  1. **`ge2021IdealQFTFullShor` IS NOT INSTANTIATED AT THIS ENVIRONMENT.**  Exactly as
     `MatchedEnvLayout` §6 records for the frozen program: `wellScoped`, `callsWellFormed`,
     `hasCall = false` and `wellTypedWithin` at `bits = 63` all require running `Circ.instantiate`
     on a term roughly an order of magnitude larger than at `fullEnvG`, and that cost is UNMEASURED.
     §6 therefore carries `hcall` as an explicit hypothesis rather than pretending to discharge it,
     and §6 proves that hypothesis is SATISFIABLE IN SHAPE by exhibiting the shipped-env instance.
  2. **NOTHING HERE ASSERTS THE SEAM.**  §6's content is an implication whose antecedent is Task A's
     obligation.  I have not shown that antecedent is true, and `MeasuredOracleTarget`'s header
     warns it may be false as literally stated (the residual `ReadIndexMap.readIndexMap`
     permutation).  This file does not decide that index convention.
  3. **THE FLOOR IS CLEARED, NOT THE SEAM.**  §2 proves `9 ≤ idealPhysEnvBits`; that removes ONE
     named obstruction.  It is not evidence that the channels agree.
  4. §4 proves the fork is NECESSARY (a named wire appears/disappears).  It does NOT prove
     `tbarGE tSrc 2 3` is the CORRECT fixup table for a measured unlookup — `GE2021Paper.lean:1371`
     records that the true fixup is outcome-dependent and that a constant `ArrEnv` entry is a
     modelling choice, not a repair.  That criticism applies to this fork exactly as it applies to
     the shipped binding; the fork changes the SHAPE to match the call site, nothing more.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvLayout
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamInstanceImpossibility
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.MatchedProgramSetting
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs tbarGE tSrc)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst idealEnv idealEnvG)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
  (fullDimM RealisesPhys physMarginalOf realisesPhys_congr_channel measured_channel_realises_phys
   realiser_inherits_the_separating_mass_floor ProgramLoweringRealisesPhys
   ProgramChannelMatchesMeasuredOracle)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
  (idealEnvLive idealQFT_program_lowers idealQFT_program_lowers_at idealQFT_hcall_is_satisfiable)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout
  (matchedEnvG mEnvOf addrWindowStride addrZoneWidth matchedEnv_arithmetic
   matchedEnv_layout_disjoint matchedEnv_read_repair_conditions
   matchedEnv_real_multiplicand_tiling matchedEnv_agrees_with_the_setting)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic (cosetRegisterWidth)
open FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility
  (InstancesAreReconciled hbits_forces_width_floor no_compatible_setting_matches_the_program_width
   not_reconciled_at_the_shipped_program)
open FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch (ge2021ProgramBits)
open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting
  (matchedS ehNoWrap_matchedS matchedS_hbits matchedS_satisfies_the_program_window_model)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline (measuredUnaryPipeline)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys (P_phys)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples)

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE SEAM IS PARAMETRIC IN THE ENVIRONMENT — (b), PROVED.

`RealisesPhys` is an equation between two functions `Fin (2 ^ (S.ℓ + S.m)) → ℝ`.  Its left side is
`physMarginalOf … C`, a marginal of `c_eval C (pureDensity (basis0 …))`; its right side is `P_phys`.
Neither mentions a `VarEnv`.  The environment enters ONLY as an argument to `Circ.instantiate` and
`Circ.toBaseCom`, i.e. only in choosing WHICH `BaseCom` is fed to the predicate.

⇒ generalising the shipped statement over `(genv, V, aenv, fuel)` is a matter of writing the
arguments down; the transport proof is unchanged, character for character.  That is (b). -/

/-- The ideal-QFT program instantiated at an ARBITRARY gadget environment, variable environment,
array environment and fuel.  `Circ.instantiate`, never `Circ.expand` — args are literalised, so no
capture side condition arises. -/
def idealProgAt (genv : GadgetEnv) (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Circ :=
  Circ.instantiate genv aenv fuel V ge2021IdealQFTFullShor

/-- ⚠ V5 (transcription).  The shipped instantiation IS the specialisation at
`(idealEnv, idealEnvG, arrs, 60000)`.  Its whole content is that the four arguments line up; if
`ge2021IdealQFTFullShorInst`'s definition drifted this would stop elaborating. -/
theorem idealProgAt_shipped : idealProgAt idealEnv idealEnvG arrs 60000
    = ge2021IdealQFTFullShorInst := rfl

/-- **THE SEAM, WITH THE ENVIRONMENT QUANTIFIED.**  Identical to
`MeasuredOracleTarget.ProgramLoweringRealisesPhys` except that `(genv, V, aenv, fuel)` are
parameters rather than the shipped constants. -/
def ProgramLoweringRealisesPhysAt (genv : GadgetEnv) (V : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat) : Prop :=
  ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      (idealProgAt genv V aenv fuel).toBaseCom aenv (fullDimM S wEmax wMmax cm rest) V off
        = some c
    ∧ RealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc
        hA hB c

/-- **THE RESIDUAL, WITH THE ENVIRONMENT QUANTIFIED.**  Task A's obligation, at an arbitrary
environment.  ⚠ NOT claimed here, at any environment. -/
def ProgramChannelMatchesMeasuredOracleAt (genv : GadgetEnv) (V : VarEnv) (aenv : ArrEnv)
    (fuel : Nat) (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (off : Nat) : Prop :=
  ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      (idealProgAt genv V aenv fuel).toBaseCom aenv (fullDimM S wEmax wMmax cm rest) V off
        = some c
    ∧ BaseCom.c_eval c (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))
      = BaseCom.c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
          (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))

/-- ★★★★★★ **DELIVERABLE (b) — THE TRANSPORT HOLDS AT EVERY ENVIRONMENT.**

The channel-matching hypothesis implies the seam, for EVERY `(genv, V, aenv, fuel, off)`.  The proof
is `MeasuredOracleTarget`'s, unchanged: `realisesPhys_congr_channel` (the seam constrains exactly one
matrix) composed with `measured_channel_realises_phys` (the shipped measured pipeline realises
`P_phys`).  Neither lemma mentions an environment, which is precisely why (b) is true.

⇒ **M9 IS NOT NEEDED TO STATE OR TO TRANSPORT THE SEAM.**  §2 says what it IS needed for. -/
theorem programLowering_realises_phys_of_channel_matches_at
    (genv : GadgetEnv) (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (hmatch : ProgramChannelMatchesMeasuredOracleAt genv V aenv fuel S wEmax wMmax cm rest
      ginv y_inv_inv params off) :
    ProgramLoweringRealisesPhysAt genv V aenv fuel S wEmax wMmax cm rest restDim wY wX nX nY
      ginv y_inv_inv hb1 hbudget2 hstc hA hB off := by
  obtain ⟨c, hc, hch⟩ := hmatch
  refine ⟨c, hc, ?_⟩
  exact realisesPhys_congr_channel S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
    hbudget2 hstc hA hB _ c hch
    (measured_channel_realises_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      params hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB)

/-- ★★★★★ **AND THE SHIPPED STATEMENT IS EXACTLY THE SPECIALISATION** — by `Iff.rfl`, so this is a
definitional identity and not a paraphrase.

⇒ nothing was weakened by generalising: `MeasuredOracleTarget`'s `ProgramLoweringRealisesPhys` is
`ProgramLoweringRealisesPhysAt idealEnv idealEnvG arrs 60000`. -/
theorem seam_at_shipped_env_is_the_shipped_seam (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat) :
    ProgramLoweringRealisesPhysAt idealEnv idealEnvG arrs 60000 S wEmax wMmax cm rest restDim
        wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB off
      ↔ ProgramLoweringRealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
        hb1 hbudget2 hstc hA hB off :=
  Iff.rfl

/-- …and so is the residual: Task A's obligation at the shipped environment IS
`MeasuredOracleTarget.ProgramChannelMatchesMeasuredOracle`, by `Iff.rfl`. -/
theorem residual_at_shipped_env_is_the_shipped_residual (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) (off : Nat) :
    ProgramChannelMatchesMeasuredOracleAt idealEnv idealEnvG arrs 60000 S wEmax wMmax cm rest
        ginv y_inv_inv params off
      ↔ ProgramChannelMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv params off :=
  Iff.rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealProgAt_shipped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.programLowering_realises_phys_of_channel_matches_at
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.seam_at_shipped_env_is_the_shipped_seam
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.residual_at_shipped_env_is_the_shipped_residual

/-! ## §2. ⚠★★★★★★ WHY M9 IS STILL NEEDED — THE WIDTH FLOOR, RECONCILED EXPLICITLY.

§1 proved the STATEMENT is env-free.  Its HYPOTHESIS is not.
`ProgramChannelMatchesMeasuredOracleAt … S …` asks the program's channel to equal
`measuredUnaryPipeline S …`'s, and the capstone pins `S` through

    hbits :  eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits

`Seam/SeamInstanceImpossibility.hbits_forces_width_floor` proves that forces `9 ≤ S.bits`.  The
shipped `idealEnvG` builds a `bits = 6` register.  So `SeamInstanceImpossibility`'s theorem is NOT
ignored by §1: it survives §1's generalisation untouched, as a statement about the two REGISTER
WIDTHS.

⚠ **WHAT §2 DOES NOT DO.**  It does not prove §1's hypothesis is unsatisfiable at `idealEnvG`.  The
inference "`S.bits ≠ program bits` ⇒ the channels differ" needs a lemma relating a program's
declared register width to its lowered `BaseCom`'s action, and no such lemma exists in this repo.
§2 is a proved OBSTRUCTION and a reason to move the environment; it is not a refutation, and it must
not be quoted as one. -/

/-- The variable environment's own accessor, mirroring `MatchedEnvLayout.mEnvOf` and
`GE2021Paper`'s private `envOf`. -/
def physEnvOf (V : VarEnv) (k : String) : Nat :=
  ((V.find? (fun p => p.1 == k)).map (·.2)).getD 0

/-- The shipped ideal-QFT environment's register width — the same `6` `SeamParameterMismatch` reads
off `fullEnvG`, since `idealEnvG := fullEnvG`. -/
theorem shipped_idealEnv_bits : physEnvOf idealEnvG "bits" = 6 := rfl

/-- ⚠★★★★★ **THE SHIPPED ENVIRONMENT IS BELOW THE FLOOR, RESTATED AT `idealEnvG`.**

For every capstone-admissible `(S, wEmax, wMmax, cm, rest)`, `S.bits ≠ physEnvOf idealEnvG "bits"`.
This is `hbits_forces_width_floor` plus `6 < 9`; it is the reason §1's hypothesis cannot be
satisfied at the shipped environment against any `S` the finished analysis is stated at. -/
theorem shipped_idealEnv_is_below_the_width_floor (S : EHWeldSetting) (wEmax wMmax cm rest : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hb1 : 1 ≤ cm + rest)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    S.bits ≠ physEnvOf idealEnvG "bits" := by
  have h9 := hbits_forces_width_floor S wEmax wMmax cm rest hwEmax hwMmax hb1 hbits
  rw [shipped_idealEnv_bits]
  omega

/-- ⚠ The two width readings agree: `physEnvOf idealEnvG "bits"` IS
`SeamParameterMismatch.ge2021ProgramBits`.  Stated so nobody can claim §2 re-aims the floor at a
different number than the one `SeamInstanceImpossibility` refuted. -/
theorem shipped_bits_is_the_seam_module_s_bits :
    physEnvOf idealEnvG "bits" = ge2021ProgramBits := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_idealEnv_bits
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_idealEnv_is_below_the_width_floor
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_bits_is_the_seam_module_s_bits

/-! ## §3. ★★★★★★ THE MATCHED ENVIRONMENT — REUSE, NOT INVENTION.

`Seam/MatchedEnvLayout.matchedEnvG` already IS a `bits = 63`, `N = 55` environment with nine
arithmetic guards, eight layout-disjointness conjuncts and two read-repair conditions PROVED, chosen
to match `Recycled/Interleaved/MatchedProgramSetting.matchedS` — whose exponent column
(`nExp = 6`, `numMults = 3`, `wExp = 2`, `nA = 4`) is the frozen program's, UNCHANGED.

The ideal-QFT program differs from the frozen one in the exponent arm ONLY.  Its coset, address,
scratch and control layout is the frozen program's, so `matchedEnvG`'s layout is already correct for
it, and re-deriving a second 63-bit environment would be the "declare a gap while the finished
result exists under another name" failure this repo keeps paying for.

⇒ `idealPhysEnvG := matchedEnvG`.  §3 re-exports the inherited guards at this file's accessor and
then proves the ONE guard family that is genuinely NEW. -/

/-- **★★★★★ THE IDEAL-QFT PHYS-LAYOUT ENVIRONMENT.**  It IS `matchedEnvG` — `bits = 63`, `N = 55`,
`Ninv = 8049488323073258887`, `cm = 17`, `wExp = 2`, `wMul = 3`, `numMults = 3`, `nExp = 6`,
`nA = 4`. -/
def idealPhysEnvG : VarEnv := matchedEnvG

/-- The accessor agrees with `MatchedEnvLayout`'s, by `rfl` — which is what licenses re-exporting
its theorems below rather than reproving them. -/
theorem physEnvOf_is_mEnvOf (k : String) : physEnvOf idealPhysEnvG k = mEnvOf k := rfl

/-- **★★★★★ ALL NINE ARITHMETIC GUARDS, INHERITED VERBATIM** from
`MatchedEnvLayout.matchedEnv_arithmetic`: `N` odd; `N < 2^bits`; `N · Ninv ≡ 1 (mod 2^bits)` (the
modular inverse `55 · 8049488323073258887 % 2^63 = 1`); the uncompute constant surviving truncated
subtraction; `tSize = 2^W`; `nExp = numMults · wExp`; `bits = w · numWin`; `cm ≤ bits`;
`kOff < N`. -/
theorem idealPhysEnv_arithmetic :
    (physEnvOf idealPhysEnvG "N" % 2 = 1)
    ∧ (physEnvOf idealPhysEnvG "N" < 2 ^ physEnvOf idealPhysEnvG "bits")
    ∧ (physEnvOf idealPhysEnvG "N" * physEnvOf idealPhysEnvG "Ninv"
        % 2 ^ physEnvOf idealPhysEnvG "bits" = 1)
    ∧ ((2 ^ physEnvOf idealPhysEnvG "bits" - physEnvOf idealPhysEnvG "Ninv")
        % 2 ^ physEnvOf idealPhysEnvG "bits" ≠ 0)
    ∧ (physEnvOf idealPhysEnvG "tSize" = 2 ^ physEnvOf idealPhysEnvG "W")
    ∧ (physEnvOf idealPhysEnvG "nExp"
        = physEnvOf idealPhysEnvG "numMults" * physEnvOf idealPhysEnvG "wExp")
    ∧ (physEnvOf idealPhysEnvG "bits"
        = physEnvOf idealPhysEnvG "w" * physEnvOf idealPhysEnvG "numWin")
    ∧ (physEnvOf idealPhysEnvG "cm" ≤ physEnvOf idealPhysEnvG "bits")
    ∧ (physEnvOf idealPhysEnvG "kOff" < physEnvOf idealPhysEnvG "N") :=
  matchedEnv_arithmetic

/-- **THE EIGHT LAYOUT-DISJOINTNESS CONJUNCTS, INHERITED VERBATIM** from
`MatchedEnvLayout.matchedEnv_layout_disjoint`. -/
theorem idealPhysEnv_layout_disjoint :
    (physEnvOf idealPhysEnvG "pBase"
        + cosetRegisterWidth (physEnvOf idealPhysEnvG "bits") (physEnvOf idealPhysEnvG "gSep")
            (physEnvOf idealPhysEnvG "pieceLen")
        ≤ physEnvOf idealPhysEnvG "wBase")
    ∧ (physEnvOf idealPhysEnvG "wBase"
        + cosetRegisterWidth (physEnvOf idealPhysEnvG "bits") (physEnvOf idealPhysEnvG "gSep")
            (physEnvOf idealPhysEnvG "pieceLen")
        ≤ physEnvOf idealPhysEnvG "addrZone")
    ∧ (physEnvOf idealPhysEnvG "addrZone"
        + addrZoneWidth (physEnvOf idealPhysEnvG "numWinMul") (physEnvOf idealPhysEnvG "wExp")
            (physEnvOf idealPhysEnvG "wMul")
        ≤ physEnvOf idealPhysEnvG "regBase")
    ∧ (physEnvOf idealPhysEnvG "regBase" + physEnvOf idealPhysEnvG "bits"
        ≤ physEnvOf idealPhysEnvG "accBase")
    ∧ (physEnvOf idealPhysEnvG "accBase" + physEnvOf idealPhysEnvG "bits"
        ≤ physEnvOf idealPhysEnvG "addBase")
    ∧ (physEnvOf idealPhysEnvG "addBase" + physEnvOf idealPhysEnvG "bits"
        ≤ physEnvOf idealPhysEnvG "expWire")
    ∧ (physEnvOf idealPhysEnvG "expWire" + physEnvOf idealPhysEnvG "wExp"
        ≤ physEnvOf idealPhysEnvG "recBase")
    ∧ (physEnvOf idealPhysEnvG "recBase" + physEnvOf idealPhysEnvG "nExp"
        ≤ physEnvOf idealPhysEnvG "ctrl") :=
  matchedEnv_layout_disjoint

/-- **THE CROSS-BLOCK READ REPAIR'S TWO SIDE CONDITIONS, INHERITED VERBATIM.**  `gIdealIQFTRead`'s
ladder lower bound is `(m·wExp / nA)·nA` (`GE2021IdealQFT.lean:146-152`), which is exact provided
`nA % wExp = 0` and `nB = nExp − nA ≤ nA`.  Both hold here. -/
theorem idealPhysEnv_read_repair_conditions :
    physEnvOf idealPhysEnvG "nA" % physEnvOf idealPhysEnvG "wExp" = 0
    ∧ physEnvOf idealPhysEnvG "nExp" - physEnvOf idealPhysEnvG "nA"
      ≤ physEnvOf idealPhysEnvG "nA" :=
  matchedEnv_read_repair_conditions

/-- **THE REAL MULTIPLICAND TILING, INHERITED VERBATIM** — `bits = wMul · numWin` (what
`copyWindowTo` actually tiles) AND `bits = w · numWin` (the shipped, dead-variable guard).  The
shipped `fullEnvG` satisfies only the second. -/
theorem idealPhysEnv_real_multiplicand_tiling :
    physEnvOf idealPhysEnvG "bits"
      = physEnvOf idealPhysEnvG "wMul" * physEnvOf idealPhysEnvG "numWin"
    ∧ physEnvOf idealPhysEnvG "bits"
      = physEnvOf idealPhysEnvG "w" * physEnvOf idealPhysEnvG "numWin" :=
  matchedEnv_real_multiplicand_tiling

/-! ### §3b. ★★★★★★ THE GUARD THAT IS **NEW** — the coherent exponent zone.

`MatchedEnvLayout.matchedEnv_layout_disjoint`'s seventh conjunct is `expWire + wExp ≤ recBase`,
i.e. `1400 + 2 ≤ 1500`.  That is the RECYCLED program's exponent zone: `wExp` qubits, reused by every
multiplication.

The ideal-QFT program does not recycle.  Stage (2) is `hadamards [expWire, numMults·wExp]`,
`gIdealIQFTRead` addresses `expWire + t` for `t < numMults·wExp`, and `gExpAllMeasure` records into
`recBase + g` for `g < numMults·wExp` (`GE2021IdealQFT.lean:221, 146-152, 172-176`).  So the coherent
program needs

    expWire + numMults·wExp ≤ recBase   and   recBase + numMults·wExp ≤ ctrl

and the inherited conjunct does NOT imply the first.  This is the genuinely new obligation M9 owes
the ideal-QFT program. -/

/-- ★★★★★★ **THE IDEAL-QFT EXPONENT ZONE FITS — and the inherited guard did not cover it.**

Conjunct (i) is the coherent exponent register `[expWire, expWire + numMults·wExp)` clearing
`recBase`.  This is the NEW obligation: `matchedEnv_layout_disjoint`'s seventh conjunct is
`expWire + wExp ≤ recBase`, and conjunct (iii) — `wExp < numMults·wExp` — proves it is STRICTLY
weaker, so it does not imply (i) and §3b is not a restatement.

⚠ Conjunct (ii), the record band `[recBase, recBase + numMults·wExp)` clearing `ctrl`, is NOT new:
it already FOLLOWS from `matchedEnv_layout_disjoint`'s eighth conjunct (`recBase + nExp ≤ ctrl`) and
`matchedEnv_arithmetic`'s sixth (`nExp = numMults · wExp`).  It is proved directly here only so that
the coherent program's two zone conditions read together in one statement; the content of §3b is
conjunct (i). -/
theorem idealPhysEnv_coherent_exponent_zone :
    (physEnvOf idealPhysEnvG "expWire"
        + physEnvOf idealPhysEnvG "numMults" * physEnvOf idealPhysEnvG "wExp"
      ≤ physEnvOf idealPhysEnvG "recBase")
    ∧ (physEnvOf idealPhysEnvG "recBase"
        + physEnvOf idealPhysEnvG "numMults" * physEnvOf idealPhysEnvG "wExp"
      ≤ physEnvOf idealPhysEnvG "ctrl")
    ∧ physEnvOf idealPhysEnvG "wExp"
      < physEnvOf idealPhysEnvG "numMults" * physEnvOf idealPhysEnvG "wExp" := by
  refine ⟨?_, ?_, ?_⟩
  · show (1400 : Nat) + 3 * 2 ≤ 1500; norm_num
  · show (1500 : Nat) + 3 * 2 ≤ 1600; norm_num
  · show (2 : Nat) < 3 * 2; norm_num

/-- ⚠★★★★★ **THE SHIPPED ENVIRONMENT ALSO SATISFIES §3b — so §3b is NOT the reason M9 is needed.**

At `idealEnvG` (`expWire = 400`, `recBase = 500`, `ctrl = 900`, `numMults·wExp = 6`) both zone
guards hold.  Recorded as a theorem so §3b is not mis-sold: the coherent exponent zone is a real and
previously-unproved obligation, but the thing that fails at `idealEnvG` is §2's WIDTH FLOOR, not
this. -/
theorem shipped_env_also_fits_the_coherent_exponent_zone :
    (physEnvOf idealEnvG "expWire"
        + physEnvOf idealEnvG "numMults" * physEnvOf idealEnvG "wExp"
      ≤ physEnvOf idealEnvG "recBase")
    ∧ (physEnvOf idealEnvG "recBase"
        + physEnvOf idealEnvG "numMults" * physEnvOf idealEnvG "wExp"
      ≤ physEnvOf idealEnvG "ctrl") := by
  refine ⟨?_, ?_⟩
  · show (400 : Nat) + 3 * 2 ≤ 500; norm_num
  · show (500 : Nat) + 3 * 2 ≤ 900; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.physEnvOf_is_mEnvOf
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_arithmetic
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_layout_disjoint
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_read_repair_conditions
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_real_multiplicand_tiling
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_coherent_exponent_zone
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_env_also_fits_the_coherent_exponent_zone

/-! ### §3c. ★★★★★★ THE WIDTH FLOOR IS CLEARED — the repo's own obligation, DISCHARGED. -/

/-- The matched environment's width, and its agreement with `matchedS`. -/
theorem idealPhysEnv_bits_and_setting :
    physEnvOf idealPhysEnvG "bits" = 63
    ∧ physEnvOf idealPhysEnvG "N" = 55
    ∧ physEnvOf idealPhysEnvG "bits" = matchedS.bits
    ∧ physEnvOf idealPhysEnvG "N" = matchedS.N := ⟨rfl, rfl, rfl, rfl⟩

/-- **★★★★★★ `9 ≤ bits` — THE FLOOR `SeamInstanceImpossibility` IMPOSES IS CLEARED.** -/
theorem idealPhysEnv_clears_the_width_floor : 9 ≤ physEnvOf idealPhysEnvG "bits" := by
  show (9 : Nat) ≤ 63; norm_num

/-- ★★★★★★ **THE NAMED OBLIGATION `InstancesAreReconciled` IS DISCHARGED AT THIS ENVIRONMENT.**

`SeamInstanceImpossibility.InstancesAreReconciled S programBits` is `EHNoWrap S ∧ programBits =
S.bits`.  At `S := matchedS` (where `EHNoWrap` is proved and TIGHT — `2^4 + 2^2 = 20 = r`) and
`programBits := physEnvOf idealPhysEnvG "bits" = 63 = matchedS.bits`, both conjuncts hold.

⇒ this is the exact statement §5 of `SeamInstanceImpossibility` said "would reconcile the two
halves", and it is now true of a NAMED environment rather than only of `witnessS.bits` matched to
itself. -/
theorem idealPhysEnv_reconciles_the_instances :
    InstancesAreReconciled matchedS (physEnvOf idealPhysEnvG "bits") :=
  ⟨ehNoWrap_matchedS, rfl⟩

/-- ⚠★★★★★★ **…AND IT IS REFUTED AT THE SHIPPED ENVIRONMENT, AT THE SAME `S`.**

Same setting, same `(wEmax, wMmax, cm, rest) = (2, 3, 17, 0)`, same `hbits` (`matchedS_hbits`) — only
the environment changes.  So the reconciliation in the previous theorem is ATTRIBUTABLE to the
environment and to nothing else, which is what makes §3 the fix rather than a coincidence. -/
theorem shipped_env_does_not_reconcile_the_instances :
    ¬ InstancesAreReconciled matchedS ge2021ProgramBits :=
  not_reconciled_at_the_shipped_program matchedS 2 3 17 0 (by norm_num) (by norm_num)
    (by norm_num) matchedS_hbits

/-- ⚠★★★★ **AND THE FLOOR REALLY BITES AT THE SHIPPED ENVIRONMENT** — the same `hbits` instance,
against `idealEnvG`'s `6`.  Reuses `SeamInstanceImpossibility`'s theorem rather than reproving it. -/
theorem shipped_env_width_is_impossible_for_matchedS : matchedS.bits ≠ ge2021ProgramBits :=
  no_compatible_setting_matches_the_program_width matchedS 2 3 17 0 (by norm_num) (by norm_num)
    (by norm_num) matchedS_hbits

/-- **THE EXPONENT COLUMN NEEDS NO CHANGE** — re-exported from
`MatchedProgramSetting.matchedS_satisfies_the_program_window_model` and matched against the
environment's own values, so the two are pinned together rather than merely coincident.

`nExp = 2ℓ + m = 6 = numMults · wExp`, `nA = ℓ + m = 4`, `nA % wExp = 0`, `nB = ℓ = 2 ≤ 4`. -/
theorem idealPhysEnv_exponent_column_matches_matchedS :
    (2 * matchedS.ℓ + matchedS.m = 3 * 2)
    ∧ ((matchedS.ℓ + matchedS.m) % 2 = 0)
    ∧ (matchedS.ℓ ≤ matchedS.ℓ + matchedS.m)
    ∧ physEnvOf idealPhysEnvG "nExp" = 2 * matchedS.ℓ + matchedS.m
    ∧ physEnvOf idealPhysEnvG "nA" = matchedS.ℓ + matchedS.m
    ∧ physEnvOf idealPhysEnvG "wExp" = 2
    ∧ physEnvOf idealPhysEnvG "numMults" = 3 := by
  refine ⟨matchedS_satisfies_the_program_window_model.1,
    matchedS_satisfies_the_program_window_model.2.1,
    matchedS_satisfies_the_program_window_model.2.2, ?_, ?_, rfl, rfl⟩
  · show (6 : Nat) = 2 * 2 + 2; norm_num
  · show (4 : Nat) = 2 + 2; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_bits_and_setting
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_clears_the_width_floor
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_reconciles_the_instances
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_env_does_not_reconcile_the_instances
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.shipped_env_width_is_impossible_for_matchedS
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_exponent_column_matches_matchedS

/-! ## §4. ⚠★★★★★★ THE `ArrEnv` MUST FORK TOO — and the trap is a SILENTLY DROPPED CZ.

`ge2021FullShor` and `ge2021IdealQFTFullShor` both reach `maskedPhaseFlips` through

    gLaRwAtLoaded  →  gLaRunwayAt (w := wExp + wMul)  →  ge2021Unlookup  →  maskedPhaseFlips

and `ge2021Unlookup` (`GidneyPrograms.lean:770-774`) passes `kL := w / 2`, `kH := w − w / 2`.  So the
`Tbar` table's SHAPE is a function of `wExp + wMul`:

    fullEnvG      wExp = 2, wMul = 1  ⇒  w = 3  ⇒  (kL, kH) = (1, 2)
    idealPhysEnvG wExp = 2, wMul = 3  ⇒  w = 5  ⇒  (kL, kH) = (2, 3)

The shipped `GidneyPrograms.arrs` binds `("Tbar", tbarGE tSrc 1 2)` — correct at `fullEnvG` and WRONG
here.  The failure is SILENT: `maskedPhaseFlips`'s body is
`ite (bitOf (idx "Tbar" (tOff + mL)) mH) (ctrl … (Z …)) skip`, and `Circ.instantiate`'s `.ite` arm
RESOLVES the condition at instantiation time, so a `false` bit does not produce a marked hole — it
produces `skip`, and the `Tbar` read is ERASED from the emitted term.  `tbarGE tSrc 1 2` sets no bit
above `h = 3`, so at `kH = 3` every `mH ∈ {4,…,7}` would be dropped without trace.  This is the same
defect class as the unbound-`Tbar` identity `GE2021Paper.lean:1349-1364` records. -/

/-- **★★★★★ THE FORKED ARRAY ENVIRONMENT.**  `GidneyPrograms.arrs` with the ONE shape-dependent
binding re-derived at `(kL, kH) = (2, 3)`.  Every other binding is the shipped one, character for
character: `w` (per-window exponent widths), `off` (the two exponent register widths `[4, 2]`,
i.e. `nA = ℓ + m = 4` and `nB = ℓ = 2` — unchanged, per §3c), `Pf`, and the QROM source table
`T := tSrc` itself, so the fixup table and the table it corrects cannot drift apart. -/
def idealPhysArrs : ArrEnv :=
  [ ("w",  fun k => [2,2,3,2].getD k 2)
  , ("off", fun k => [4,2].getD k 0)
  , ("Pf", fun k => [3,5,7,11,13].getD k 0)
  , ("T",  tSrc)
  , ("Tbar", tbarGE tSrc 2 3) ]

/-- **THE FORK IS EXACTLY ONE BINDING.**  The four unchanged entries resolve identically in
`idealPhysArrs` and in the shipped `arrs`; the fifth does not. -/
theorem idealPhysArrs_forks_exactly_Tbar :
    (idealPhysArrs.find? (fun p => p.1 == "w")).map (·.2)
      = (arrs.find? (fun p => p.1 == "w")).map (·.2)
    ∧ (idealPhysArrs.find? (fun p => p.1 == "off")).map (·.2)
      = (arrs.find? (fun p => p.1 == "off")).map (·.2)
    ∧ (idealPhysArrs.find? (fun p => p.1 == "Pf")).map (·.2)
      = (arrs.find? (fun p => p.1 == "Pf")).map (·.2)
    ∧ (idealPhysArrs.find? (fun p => p.1 == "T")).map (·.2)
      = (arrs.find? (fun p => p.1 == "T")).map (·.2)
    ∧ (idealPhysArrs.find? (fun p => p.1 == "Tbar")).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **THE SHAPE THE CALL SITE ASKS FOR.**  `(kL, kH) = ((wExp+wMul)/2, (wExp+wMul) − (wExp+wMul)/2)`
is `(2, 3)` at `idealPhysEnvG` and `(1, 2)` at `idealEnvG` — read off the two environments, not
assumed. -/
theorem masked_phase_flip_shape :
    ((physEnvOf idealPhysEnvG "wExp" + physEnvOf idealPhysEnvG "wMul") / 2 = 2
      ∧ (physEnvOf idealPhysEnvG "wExp" + physEnvOf idealPhysEnvG "wMul")
          - (physEnvOf idealPhysEnvG "wExp" + physEnvOf idealPhysEnvG "wMul") / 2 = 3)
    ∧ ((physEnvOf idealEnvG "wExp" + physEnvOf idealEnvG "wMul") / 2 = 1
      ∧ (physEnvOf idealEnvG "wExp" + physEnvOf idealEnvG "wMul")
          - (physEnvOf idealEnvG "wExp" + physEnvOf idealEnvG "wMul") / 2 = 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (2 + 3 : Nat) / 2 = 2; norm_num
  · show (2 + 3 : Nat) - (2 + 3) / 2 = 3; norm_num
  · show (2 + 1 : Nat) / 2 = 1; norm_num
  · show (2 + 1 : Nat) - (2 + 1) / 2 = 2; norm_num

/-- ⚠★★★★★★ **THE TABLES DISAGREE AT A NAMED BIT.**  Row `0` of the matched table sets bit `4`;
row `0` of the shipped table does not — and the shipped table CANNOT, because `tbarGE _ 1 2`
accumulates only `2 ^ h` for `h < 2 ^ 2 = 4`.

⇒ at `(mL, mH) = (0, 4)` the gadget's `ite` fires with `idealPhysArrs` and takes `skip` with
`arrs`. -/
theorem tbar_tables_disagree_at_bit_four :
    tbarGE tSrc 2 3 0 = 17
    ∧ tbarGE tSrc 1 2 0 = 1
    ∧ Nat.testBit (tbarGE tSrc 2 3 0) 4 = true
    ∧ Nat.testBit (tbarGE tSrc 1 2 0) 4 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `maskedPhaseFlips` at the shape `idealPhysEnvG` reaches it: `kL = 2`, `kH = 3`, with the power
products based at `100` / `200` and table offset `0`.  Instantiated in the ideal-QFT gadget
environment, at the shipped fuel.

⚠ The `VarEnv` here is `[]` **and that is safe, exceptionally**: all five arguments are `GExpr.lit`,
so no variable is read and the empty-environment degeneracy of §5 cannot arise.  This is the ONE
place in the file where `[]` appears in a live position; `masked_phase_flip_shape` proves separately
that `(2, 3)` is the shape `idealPhysEnvG` actually asks for. -/
def maskedFlipsAtMatchedShape (aenv : ArrEnv) : Circ :=
  Circ.instantiate idealEnv aenv 60000 []
    (Circ.call "maskedPhaseFlips" [.lit 2, .lit 3, .lit 100, .lit 200, .lit 0] MapExpr.idM)

/-- ⚠★★★★★★ **THE FORK IS NECESSARY, PROVED AT A NAMED WIRE — NOT BY A COUNT AND NOT BY A SHAPE.**

`ppHigh + mH = 200 + 4 = 204` is in the gadget's wire set under `idealPhysArrs` and is ABSENT under
the shipped `arrs`.  A wire index is the strongest available non-degeneracy witness here: it is
produced by an actual emitted `Circ.ctrl … (Circ.Z 204)`, so the difference cannot be an artefact of
`Circ.wires` counting duplicates.

⇒ leaving `arrs` unforked at `idealPhysEnvG` SILENTLY DELETES a phase flip that `tbarGE`'s own
construction, run at the call site's shape, supplies.  Conjunct (iii) is the `Circ.wires … ≠ []`
non-degeneracy the forked binding needs: the gadget is not the empty circuit.

⚠ SCOPE: this proves the fork CHANGES the emitted circuit at a named wire, hence that the shipped
binding is shape-wrong here.  It does NOT prove `tbarGE tSrc 2 3` is the CORRECT fixup table for a
measured unlookup — `GE2021Paper.lean:1371` records that the true fixup is outcome-dependent, so any
constant `ArrEnv` entry is a modelling choice.  That criticism applies to the shipped binding and to
this fork equally; the fork fixes the SHAPE, not the modelling. -/
theorem forking_Tbar_is_necessary :
    (Circ.wires [] idealPhysArrs (maskedFlipsAtMatchedShape idealPhysArrs)).contains 204 = true
    ∧ (Circ.wires [] arrs (maskedFlipsAtMatchedShape arrs)).contains 204 = false
    ∧ Circ.wires [] idealPhysArrs (maskedFlipsAtMatchedShape idealPhysArrs) ≠ [] := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have : (Circ.wires [] idealPhysArrs (maskedFlipsAtMatchedShape idealPhysArrs)).contains 204
      = true := rfl
  rw [h] at this
  exact Bool.noConfusion this

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysArrs_forks_exactly_Tbar
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.masked_phase_flip_shape
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.tbar_tables_disagree_at_bit_four
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.forking_Tbar_is_necessary

/-! ## §5. ⚠★★★★★★ NON-DEGENERACY — THE EMPTY ENVIRONMENT IS BLOCKED.

`GExpr.eval` sends an unbound variable to `0` (`GateLang.lean:57`), and `Circ.instantiate`'s loop
arms fold over `List.range 0`, giving `Circ.skip`.  So a statement quantified over `∀ V : VarEnv` is
satisfied VACUOUSLY at `V = []`: every loop bound is `0` and the program is empty.

§5 blocks that at THIS environment, by proving positive every bound that `V = []` would zero — and
then deriving `idealPhysEnvG ≠ []` from them rather than asserting it. -/

/-- **EVERY LOOP BOUND THE EMPTY ENVIRONMENT WOULD ZERO IS POSITIVE HERE** — and `9 ≤ bits`, the
floor of §2, as the eighth conjunct.

`numMults` bounds `gModExpIdealLoaded`'s and `gIdealIQFT`'s folds; `wExp` bounds `gIdealIQFTRead`'s;
`numWin` bounds `gMultiplyAddRwLoaded`'s; `wMul`/`bits` bound the multiplicand tiling; `nA` is the
cross-block ladder's divisor (`m·wExp / nA` — `0` there is a division by zero, silently `0`);
`nExp` is the record band's width. -/
theorem idealPhysEnv_loop_bounds_are_positive :
    0 < physEnvOf idealPhysEnvG "numMults"
    ∧ 0 < physEnvOf idealPhysEnvG "wExp"
    ∧ 0 < physEnvOf idealPhysEnvG "wMul"
    ∧ 0 < physEnvOf idealPhysEnvG "numWin"
    ∧ 0 < physEnvOf idealPhysEnvG "nA"
    ∧ 0 < physEnvOf idealPhysEnvG "nExp"
    ∧ 0 < physEnvOf idealPhysEnvG "bits"
    ∧ 9 ≤ physEnvOf idealPhysEnvG "bits" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) < 3; norm_num
  · show (0 : Nat) < 2; norm_num
  · show (0 : Nat) < 3; norm_num
  · show (0 : Nat) < 21; norm_num
  · show (0 : Nat) < 4; norm_num
  · show (0 : Nat) < 6; norm_num
  · show (0 : Nat) < 63; norm_num
  · show (9 : Nat) ≤ 63; norm_num

/-- **AT THE EMPTY ENVIRONMENT EVERY ONE OF THOSE BOUNDS IS `0`** — the degenerate reading, made
explicit so the previous theorem is legible as a BLOCK rather than as decoration. -/
theorem empty_env_zeroes_every_loop_bound :
    physEnvOf [] "numMults" = 0 ∧ physEnvOf [] "wExp" = 0 ∧ physEnvOf [] "wMul" = 0
    ∧ physEnvOf [] "numWin" = 0 ∧ physEnvOf [] "nA" = 0 ∧ physEnvOf [] "nExp" = 0
    ∧ physEnvOf [] "bits" = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ★★★★★ **HENCE THIS ENVIRONMENT IS NOT THE DEGENERATE ONE** — derived from the two theorems
above, not asserted. -/
theorem idealPhysEnvG_is_not_empty : idealPhysEnvG ≠ [] := by
  intro h
  have hpos : 0 < physEnvOf idealPhysEnvG "numMults" :=
    idealPhysEnv_loop_bounds_are_positive.1
  rw [h] at hpos
  rw [empty_env_zeroes_every_loop_bound.1] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- ⚠ **AND THE ARRAY ENVIRONMENT IS NOT DEGENERATE EITHER.**  `GExpr.eval` resolves a MISSING array
to `0` (`GateLang.lean:68`), which is how the historical unbound-`Tbar` identity arose.  All five
names are bound, and `Tbar` is nonzero at row `0` — so no read silently returns the missing-array
default. -/
theorem idealPhysArrs_binds_every_name :
    (idealPhysArrs.find? (fun p => p.1 == "w")).isSome = true
    ∧ (idealPhysArrs.find? (fun p => p.1 == "off")).isSome = true
    ∧ (idealPhysArrs.find? (fun p => p.1 == "Pf")).isSome = true
    ∧ (idealPhysArrs.find? (fun p => p.1 == "T")).isSome = true
    ∧ (idealPhysArrs.find? (fun p => p.1 == "Tbar")).isSome = true
    ∧ tbarGE tSrc 2 3 0 ≠ 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [tbar_tables_disagree_at_bit_four.1]
  norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_loop_bounds_are_positive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.empty_env_zeroes_every_loop_bound
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnvG_is_not_empty
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysArrs_binds_every_name

/-! ## §6. ★★★★★★ M10 — THE SEAM AT THIS ENVIRONMENT.

⚠ **EVERYTHING IN §6 IS CONDITIONAL ON TASK A.**  The hypothesis
`ProgramChannelMatchesMeasuredOracleAt … idealPhysEnvG idealPhysArrs …` IS Task A's channel
identification, at this environment.  It is carried, never discharged, and this file gives no
evidence that it is true. -/

/-- **★★★★★★ M10 — THE WHOLE-PROGRAM SEAM AGAINST `P_phys`, AT THE LAYOUT-MATCHED ENVIRONMENT.**

`ge2021IdealQFTFullShor` instantiated at `(idealEnvG ↦ idealPhysEnvG, arrs ↦ idealPhysArrs)` lowers
to a `BaseCom` at the common width `fullDimM`, and that `BaseCom`'s channel from `|0…0⟩` realises
`P_phys` — GIVEN Task A.

`fuel` is a PARAMETER, deliberately: `Circ.instantiate`'s `.seq` arm spends one unit per nesting
level and an under-fuelled instantiation is SILENTLY partial, so pinning an unverified constant here
would be the vacuity this file exists to avoid. -/
theorem m10_seam_at_idealPhysEnv (genv : GadgetEnv) (fuel : Nat) (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (hTaskA : ProgramChannelMatchesMeasuredOracleAt genv idealPhysEnvG idealPhysArrs fuel S
      wEmax wMmax cm rest ginv y_inv_inv params off) :
    ProgramLoweringRealisesPhysAt genv idealPhysEnvG idealPhysArrs fuel S wEmax wMmax cm rest
      restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB off :=
  programLowering_realises_phys_of_channel_matches_at genv idealPhysEnvG idealPhysArrs fuel S
    wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv params hwX hwY hnXeq hnYeq hb1
    hbudget2 hstc hA hB off hTaskA

/-- ⚠★★★★★ **THE `∃ c` HALF IS FREE AT THIS ENVIRONMENT TOO — given `hcall`.**

`Semantics.idealQFT_program_lowers_at` is `lowerReadyUC`-based and holds at EVERY variable
environment, fuel, dimension and offset, provided the instantiation is call-free.  So M10's
existential is never satisfied by a `.getD Com.cskip` fallback: the whole content is the marginal
equation.

⚠ `hcall` is a HYPOTHESIS.  Discharging it at `bits = 63` needs `Circ.instantiate` on a term roughly
an order of magnitude larger than at `fullEnvG` (`MatchedEnvLayout` §6 records the same for the
frozen program), and that cost is UNMEASURED here.  It is not assumed to be free: the next theorem
shows the shape is reachable. -/
theorem program_lowers_at_idealPhysEnv (S : EHWeldSetting) (wEmax wMmax cm rest fuel off : Nat)
    (hcall : (idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs fuel).hasCall = false) :
    ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      (idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs fuel).toBaseCom idealPhysArrs
        (fullDimM S wEmax wMmax cm rest) idealPhysEnvG off = some c :=
  Option.isSome_iff_exists.mp
    (idealQFT_program_lowers_at idealPhysEnvG idealPhysArrs
      (fullDimM S wEmax wMmax cm rest) fuel off hcall)

/-- ⚠★★★★ **THE `hcall` SHAPE IS SATISFIABLE** — kernel-checked at the SHIPPED environment
(`Semantics.idealQFT_hcall_is_satisfiable`), so `program_lowers_at_idealPhysEnv`'s hypothesis is not
an unreachable shape.  It says NOTHING about `idealPhysEnvG`; the 63-bit instance remains open. -/
theorem hcall_shape_is_reachable :
    (idealProgAt idealEnvLive idealEnvG arrs 60000).hasCall = false :=
  idealQFT_hcall_is_satisfiable

/-- ★★★★★ **WHAT M10 BUYS, AT THIS ENVIRONMENT.**  Any realiser inherits Track A's `s`-run
separating quantum-mass floor VERBATIM.  Reuses `MeasuredOracleTarget`'s theorem — no analytic
content is restated. -/
theorem m10_realiser_inherits_the_floor (genv : GadgetEnv) (fuel : Nat) (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (s : ℕ) (dev : ℝ)
    (hfloor : (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i,
          P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
            (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB (J i))
    (hseam : ProgramLoweringRealisesPhysAt genv idealPhysEnvG idealPhysArrs fuel S wEmax wMmax
      cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB off) :
    ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      (idealProgAt genv idealPhysEnvG idealPhysArrs fuel).toBaseCom idealPhysArrs
          (fullDimM S wEmax wMmax cm rest) idealPhysEnvG off = some c
      ∧ (1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
        ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i,
            physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB c (J i) := by
  obtain ⟨c, hc, hreal⟩ := hseam
  exact ⟨c, hc, realiser_inherits_the_separating_mass_floor S wEmax wMmax cm rest restDim wY wX
    nX nY ginv y_inv_inv hb1 hbudget2 hstc hA hB s dev hfloor c hreal⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.m10_seam_at_idealPhysEnv
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.program_lowers_at_idealPhysEnv
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.hcall_shape_is_reachable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.m10_realiser_inherits_the_floor

/-! ## §7. ⚠ SCOPE, AS THEOREMS — so §1–§6 cannot be over-read. -/

/-- ⚠★★★★★ **THIS IS NOT AN INSTANTIATED PROGRAM, AND THE RECORD BAND MOVED.**

§3–§5 prove the ENVIRONMENT's invariants.  They establish nothing about `ge2021IdealQFTFullShor` at
this environment: not `wellScoped`, not `callsWellFormed`, not `hasCall = false`, not
`wellTypedWithin`.  And every seam theorem pinned to `fullEnvG`'s record band `[500, 506)` — which
`Seam/RecordBandSeam` fixes by `rfl` — is aimed at the SHIPPED environment and must be restated
here, where the band is `[1500, 1506)` (it was `[1300, 1306)` before the 2026-08-13 address-zone
re-spacing — see `MatchedEnvLayout` §3).

Stated as a theorem, in `MatchedEnvLayout` §6's discipline, so §3 is not read as "the matched
program exists". -/
theorem idealPhysEnv_is_not_an_instantiated_program :
    physEnvOf idealPhysEnvG "recBase" ≠ 500
    ∧ physEnvOf idealPhysEnvG "recBase" = 1500
    ∧ physEnvOf idealPhysEnvG "bits" ≠ physEnvOf idealEnvG "bits" := by
  refine ⟨?_, rfl, ?_⟩
  · show (1500 : Nat) ≠ 500; norm_num
  · show (63 : Nat) ≠ 6; norm_num

/-- ⚠★★★★★★ **CLEARING THE FLOOR IS NOT PROVING THE SEAM.**

The honest summary of this file, in one statement: the width floor is cleared here and violated at
the shipped environment (conjuncts (i)–(ii)) — and that is a fact about `bits`, which appears
NOWHERE in `RealisesPhys`.  Conjunct (iii) is the reminder: the seam is
`programLowering_realises_phys_of_channel_matches_at`'s CONCLUSION and needs Task A's antecedent,
which nothing here supplies. -/
theorem clearing_the_floor_is_not_the_seam :
    9 ≤ physEnvOf idealPhysEnvG "bits"
    ∧ ¬ (9 ≤ physEnvOf idealEnvG "bits")
    ∧ InstancesAreReconciled matchedS (physEnvOf idealPhysEnvG "bits") := by
  refine ⟨idealPhysEnv_clears_the_width_floor, ?_, idealPhysEnv_reconciles_the_instances⟩
  rw [shipped_idealEnv_bits]
  norm_num

/-- **THE STEP §2 DOES NOT TAKE, NAMED — so the gap sits in the kernel, not in a docstring.**

The tempting upgrade of §2 is: *"the widths disagree, therefore the channels disagree, therefore
Task A's hypothesis is FALSE at `idealEnvG`."*  This `Prop` is that inference, written down. -/
def WidthGapRefutesTheChannel (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (V : VarEnv) (C : BaseCom (fullDimM S wEmax wMmax cm rest)) : Prop :=
  S.bits ≠ physEnvOf V "bits" →
    BaseCom.c_eval C (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))
      ≠ BaseCom.c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
          (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))

/-- ⚠★★★★★★ **AND IT IS FALSE — REFUTED, NOT MERELY UNPROVED.**

Take `C := measuredUnaryPipeline` itself.  Its channel equals its own channel by `rfl`, while §2's
`shipped_idealEnv_is_below_the_width_floor` supplies the width disagreement from the capstone's own
hypotheses.  So the antecedent holds and the consequent fails, at the SHIPPED environment and at
every capstone-admissible parameter tuple.

⇒ **§2 cannot be upgraded into a refutation of Task A's hypothesis by this route, and nobody should
try.**  A register-width mismatch is a reason to move the environment; it carries no information
whatsoever about `c_eval`.  Recorded as a theorem because this repo has shipped
right-conclusion/wrong-cause before. -/
theorem width_gap_does_not_refute_the_channel (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hb1 : 1 ≤ cm + rest)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    ¬ WidthGapRefutesTheChannel S wEmax wMmax cm rest ginv y_inv_inv params idealEnvG
        (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params) := by
  intro h
  exact h (shipped_idealEnv_is_below_the_width_floor S wEmax wMmax cm rest hwEmax hwMmax hb1 hbits)
    rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.idealPhysEnv_is_not_an_instantiated_program
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.clearing_the_floor_is_not_the_seam
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv.width_gap_does_not_refute_the_channel

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
