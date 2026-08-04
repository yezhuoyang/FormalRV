/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.EndToEnd
  ══════════════════════════════════════════════════
  ★★★ THE SEAM.  The FIRST module in the repository that imports BOTH the frozen GE2021 program
  layer and the GE2021 circuit corpus.

  Measured before this file existed:

      for f in $(grep -rl "import FormalRV.Shor.Program" --include=*.lean FormalRV/); do
        grep -q "import FormalRV.Audit.GidneyEkera2021" "$f"; done     -->  ZERO files

  That was the structural blocker: every (P)<->(C) weld in the repo lived at the GADGET tier
  (adder, QROM, `relocAdder`, readout), and no module could even STATE a relation between the
  program and the paper-level capstone, because no module saw both.  A perfect gadget weld
  composed to nothing.

  ## What this module does, and what it deliberately does not

  It does NOT prove the frozen program is correct.  It converts "there is no seam" into **one named
  obligation with two fields**, kernel-checked, with everything above it transported.

  The architecture is copied wholesale from `Audit/GidneyEkera2021/Capstone/GE2021CapstoneBundles.lean`,
  which is how the circuit-side end-to-end was assembled in the first place: ten category-pure
  `Prop` bundles, a bundled capstone consuming them, and a `nonweakening_signature_identical`
  check proving the refactor lost nothing.  Here the same shape is applied one layer out — the ten
  bundles are passed straight through, and the ONLY new hypothesis is `ProgramSeam`.

  ## `ProgramSeam` — the whole remaining gap, in two fields

  * `lowers` — the frozen program LOWERS: `(prog.toBaseCom aenv dim env 0).isSome = true`.
    ⚠ Not bookkeeping.  `Circ.toBaseCom!` is `.getD Com.cskip`, and `comReady` is provably NOT a
    sound totality guard (`CircBaseComBridge.comReady_not_sound`, `ctrlH_toBaseCom_bang_is_cskip`):
    without this field the distribution below is the distribution of `Com.cskip` and every
    conclusion is a theorem about doing nothing.
  * `realizes` — the program's outcome distribution IS `P_phys`.  This is the real content, and it
    is where all the remaining work lives (see the honest scope note below).

  ## ⚠ HONEST SCOPE — what `realizes` will cost, and why it is not near

  Three independent obstructions, all verified from source, none of which this module hides:

  1. **`P_phys` is about a DIFFERENT circuit from the frozen program.**
     `EHResourceRealCircuitPhys.lean:57-69` builds it from `liftedTwoRegQFT` — the COHERENT
     two-register QFT on a REVERSIBLE oracle.  The frozen program is a MEASURED oracle plus a
     semi-classical IQFT.  These are not the same object, and `realizes` as stated would be false
     for the paper-faithful reading; the paper-faithful circuit-side capstone is
     `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`, which has ZERO instantiations and no
     joint non-vacuity witness.  **Choosing which capstone to anchor to is a decision, not a proof.**
  2. **The frozen program has no composite semantics at all.**  `gLaRwAt`, `gMultiplyAddRw`,
     `gMultiplicationRw`, `gModExpRwLoaded` have no value theorem at any parameters.
  3. **The rails erase the physics.**  `Circ.applyNat` and `Circ.denote` send `.H _ => id` and
     `.Rz _ _ => id` (`GateLang.lean:243,244,926,927`), and `Circ.Z`/`Circ.CZ`/`Circ.cphase` are
     all `Rz`-based (`:200,:202,:204`).  `Circ.toBaseCom` is the only faithful rail, which is why
     `realizes` is stated over it — and it has no compositional-semantics theorem and no `forRange`
     lowering rule yet.

  So this module's value is structural: it makes the gap ONE Prop in ONE place instead of an
  absence, and it makes every downstream conjunct transport the moment that Prop is discharged.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.FullProgram.Layout
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircProgramSeam
import FormalRV.Contract.Instances.BaseComIR
import FormalRV.Shor.MeasuredQPE
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021CapstoneBundles
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021Seam

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Shor.MeasuredQPE (partialMeasDensity)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
open FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)

set_option autoImplicit false

/-! ## §1. The frozen program's OUTCOME DISTRIBUTION

Defined on the ONLY H-faithful rail the language has.  `Circ.toBaseCom` keeps `H`, `Rz`, `measure`
and `cif`; the three basis rails do not, so a distribution defined through them would be the
distribution of a circuit with no Hadamards and no phases. -/

/-! ## §2. ★★★★★ THE SEAM OBLIGATION — PROMOTED, and re-exported here

`progOutcomeDist` and `ProgramSeam` were defined in THIS file, and both were entirely paper-agnostic:
they mention only a `Circ`, its lowering to `BaseCom`, and the induced control-register distribution.
Gidney2025 needs the same seam, so they now live in `ProgramAdapters/CircProgramSeam.lean` and this
file is an `export` shim — M1's precedent, where `Weld` moved to `CircEGateWeld.lean` and the paper
module kept its consumers textually unchanged.

⇒ ONE seam definition repo-wide.  Each paper supplies only its own TRANSPORT (§3 below), which is the
part that actually mentions its capstone.  The four anti-vacuity theorems moved with the definitions;
`seam_is_object_swap_only`, `programSeam_satisfiable`, `lowers_is_load_bearing` and
`comReady_does_not_imply_lowers` are re-exported so existing citations still resolve. -/

export FormalRV.Shor.ProgramAdapters.CircProgramSeam
  (progOutcomeDist ProgramSeam seam_is_object_swap_only programSeam_satisfiable
   lowers_is_load_bearing comReady_does_not_imply_lowers)

/-! ## §3. ★★★ THE TRANSPORT

Given the ten circuit-side bundles, the paper's Assumption 1, and the seam, the FROZEN PROGRAM's
own outcome distribution satisfies all five conjuncts of the circuit-side end-to-end.

The proof is `seam.realizes ▸ <the bundled capstone>` — nothing else.  That is the point: the
capstone is not restated, re-derived or weakened; it is transported along one equality. -/

/-- **★★★ THE FROZEN PROGRAM INHERITS THE END-TO-END RESULT — modulo the seam.**

Conjuncts, exactly the circuit-side five: (i) the `s`-run separating success-mass floor, (ii) its
strict positivity, (iii) the expected-shots law, (iv) classical Ekerå–Håstad recovery of the short
discrete log on every separating good tuple, (v) deterministic RSA factor extraction. -/
theorem ge2021_program_end_to_end_of_seam
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s a b' : Nat) (P_deviant : ℝ)
    (hnw : EHNoWrap S)
    (sched : EHWindowSchedule S wEmax nX nY wX wY)
    (size : EHCosetSizing S wEmax wMmax cm rest)
    (dimb : EHDimBridge S wEmax wMmax cm rest restDim)
    (seamFit : EHExpCosetFit wEmax wMmax cm rest nX nY wX wY)
    (minv : EHModularInverses S ginv y_inv_inv)
    (tgt : EHTargetWordSplit S w numWin)
    (nrm : EHInputNormalized S nX nY wX wY)
    (pad : EHPadBeatsFloor S wMmax cm rest nX nY s wX wY)
    (rgm : EHMultiRunRegime S s)
    (fac : EHRSAFactorStructure S a b')
    -- the PROGRAM side:
    (prog : Circ) (env : VarEnv) (aenv : ArrEnv) (dim : Nat) (rho : DensityMat dim)
    (pseam : ProgramSeam prog env aenv dim (S.ℓ + S.m) rho
      (P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
        size.hb1 (weldSetting_pos_N S) S.h_N size.hbudget2 dimb.hstc sched.hA sched.hB)) :
    let Pprog := progOutcomeDist prog env aenv dim (S.ℓ + S.m) rho
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev
        ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, Pprog (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, Pprog (J i))
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro Pprog dev
  have hP : Pprog = P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      size.hb1 (weldSetting_pos_N S) S.h_N size.hbudget2 dimb.hstc sched.hA sched.hB :=
    pseam.realizes
  rw [hP]
  exact ge2021_from_zero_end_to_end_bundled S wEmax wMmax cm rest restDim wY wX nX nY w numWin
    ginv y_inv_inv s a b' P_deviant hnw sched size dimb seamFit minv tgt nrm pad rgm fac

/-! ## §4. NON-WEAKENING — the transported statement IS the capstone's

In the style of `GE2021CapstoneBundles.nonweakening_signature_identical`: the point of a seam is
that it changes the OBJECT and nothing else.  §4 makes that machine-checked rather than asserted —
under the seam the two distributions are literally equal, so the transported conjuncts are the
circuit-side conjuncts. -/



/-! ## §5. ANTI-VACUITY — the seam is not a disguised `False`, and it is not free

A hypothesis nobody can satisfy makes §3 empty, and `#verify_clean` cannot see that.  Equally, a
hypothesis EVERYONE satisfies would mean the seam asserts nothing.  Both are ruled out. -/



/-! ## §5. ANTI-VACUITY — PROMOTED with the definitions

`lowers_is_load_bearing` and `comReady_does_not_imply_lowers` are paper-agnostic and now live in
`CircProgramSeam` §4; the `export` above re-exports them, so the gates below still resolve.

⚠ ONE GE2021-SPECIFIC CAVEAT, preserved because it would otherwise be lost in the move:
`comReady_does_not_imply_lowers` says nothing about `ge2021FullShorInst`.  Establishing whether the
SHIPPED GE2021 program lowers is a separate `by decide` that nobody has run — genuinely open work
rather than a formality. -/

end FormalRV.Shor.ProgramAdapters.GE2021Seam

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Seam.ge2021_program_end_to_end_of_seam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Seam.seam_is_object_swap_only
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Seam.programSeam_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Seam.lowers_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Seam.comReady_does_not_imply_lowers
