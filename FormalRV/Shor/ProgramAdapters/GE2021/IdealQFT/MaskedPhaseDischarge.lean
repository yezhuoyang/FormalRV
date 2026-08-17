/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge
  ═══════════════════════════════════════════════════════════════════════════════
  ★ CERTIFICATE tier.  **`maskedPhaseFlips`' ACTION, DISCHARGED AT SHIPPED PARAMETERS.**

  `GadgetSpecLedger.e_maskedPhaseFlips.action` states:

      "π on (ppLow+mL, ppHigh+mH) exactly when table bit mH of Tbar[tOff+mL] is set and BOTH wires
       are set; 0 otherwise"

  and cites `Unlookup/PhaseStage.mpfBody_channel_npar` as evidence, with `status := .statedOnly`.

  ## ⚠ WHY `.statedOnly` WAS THE HONEST STATUS

  `mpfBody_channel_npar` is a real, strong theorem — it identifies the body's CHANNEL, not merely its
  basis action, which is what a phase gadget requires.  But it carries **eight hypotheses**
  (`hkL`, `hkH`, `hlo`, `hhi`, `hmk`, `hdlo`, `hdhi`, `hne`) and, before this module,
  it had **ZERO CONSUMERS** repo-wide: it appeared only as a citation STRING in the ledger and on a
  `#verify_clean` line.  So nobody had ever exhibited parameters at which its hypotheses hold, and a
  theorem whose hypotheses are never discharged is indistinguishable from one whose hypotheses are
  unsatisfiable.  That is this repo's documented "checker clause never instantiated" shape.

  ⇒ This module supplies the missing instantiation.  It is what turns the citation into a discharge.

  ## The discipline

  The SPEC came first and is not touched here: it is fixed in `GadgetSpecLedger` §2a
  (`MaskedPhaseFlipsAngle`) and in the ledger entry's `action.statement` above.  This module only
  DISCHARGES, on the real syntactic gadget — `mpfBody` is the library body, anchored by
  `GadgetAntiVacuityArith.mpfBody_is_library`.

  ## ⚠ NON-VACUITY — the two ways this could have said nothing

  A masked-`CZ` product is trivial if the mask never fires (then the channel is all `SKIP`, i.e. the
  identity, and the identification is contentless) or if it always fires (then the `if` is not
  discriminating and the TABLE plays no role).  §2 rules out BOTH, at the SHIPPED `Tbar`:
  measured over the `2×2` grid, the mask is `[(0,0,true), (0,1,false), (1,0,true), (1,1,false)]`.

  ## ★ SCOPE

  ONE parameter point (`kL = kH = 1`, phase bands at 10 and 20, table slice 0, `dim = 64`), chosen
  to be shipped-SHAPED and non-degenerate rather than realistic.  It is a witness that the eight
  hypotheses are jointly satisfiable and that the channel identification bites — not a `∀`-statement.
  Widening it is the next step and needs the slice argument `ge2021Unlookup` does not yet take
  (`GadgetSpecLedger` records that defect separately).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PhaseStage
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge

open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies (mpfBody)

/-! ## §1. THE SHIPPED PARAMETER POINT -/

/-- Empty variable environment: every parameter is supplied as a literal, so nothing is free. -/
def E : VarEnv := []

/-- ★ The SHIPPED array environment — `GidneyPrograms.arrs`, which is where `Tbar` is bound.  Using
the shipped `arrs` rather than a hand-built table is what makes §2's mask measurement meaningful. -/
def A : ArrEnv := GidneyPrograms.arrs

/-- The mask the gadget actually reads at this parameter point: table bit `mH` of `Tbar[0 + mL]`. -/
def mskC : Nat → Nat → Bool := fun a b =>
  mpfMaskAt A (("mH", (0:Nat) + b) :: ("mL", (0:Nat) + a) :: E) (.lit 0)

/-! ## §2. ⚠ NON-VACUITY FIRST — the mask discriminates

Stated BEFORE the discharge so the discharge cannot be read as content-free. -/

/-- ★ The mask FIRES at the shipped `Tbar`, so the identified channel is NOT all-`SKIP`. -/
theorem mask_actually_fires : ∃ a b, mskC a b = true := ⟨0, 0, rfl⟩

/-- ★ …and it is NOT constantly true, so the `if` is discriminating and the TABLE is load-bearing. -/
theorem mask_is_not_constant : ∃ a b, mskC a b = false := ⟨0, 1, rfl⟩

/-! ## §3. ★★★★★★ THE DISCHARGE -/

/-- ★★★★★★ **`maskedPhaseFlips`' ACTION, ON THE REAL SYNTACTIC GADGET.**

The shipped `mpfBody` lowers, and its channel IS the flat `npar` of masked `CZ`s: phase π on
`(10 + mL, 20 + mH)` exactly when the shipped `Tbar` bit is set, and nothing otherwise.

★ This is the FIRST instantiation of `mpfBody_channel_npar` in the repo, so it is the first evidence
that its eight hypotheses are jointly satisfiable. -/
theorem mpf_channel_at_shipped_params : ∃ C : BaseCom 64,
    (mpfBody (.lit 1) (.lit 1) (.lit 10) (.lit 20) (.lit 0)).toBaseCom A 64 E 0 = some C
    ∧ BaseCom.c_equiv C (Com.embedU (BaseUCom.npar (2 ^ 1 * 2 ^ 1)
        (fun i => if mskC (i / 2 ^ 1) (i % 2 ^ 1)
                  then BaseUCom.CZ (0 + (10 + i / 2 ^ 1)) (0 + (20 + i % 2 ^ 1))
                  else (BaseUCom.SKIP : BaseUCom 64)))) :=
  mpfBody_channel_npar 64 (by norm_num) A E 0 (.lit 1) (.lit 1) (.lit 10) (.lit 20) (.lit 0)
    1 1 10 20 mskC rfl (fun _ => rfl) (fun _ _ => by simp; rfl) (fun _ _ => by simp; rfl)
    (fun _ _ => rfl)
    (fun a b _ _ => by omega) (fun a b _ _ => by omega) (fun a b _ _ => by omega)

/-- …and the lowering is `some`, so §3 is not a statement about `none`. -/
theorem mpf_lowers : ∃ C : BaseCom 64,
    (mpfBody (.lit 1) (.lit 1) (.lit 10) (.lit 20) (.lit 0)).toBaseCom A 64 E 0 = some C := by
  obtain ⟨C, hC, _⟩ := mpf_channel_at_shipped_params
  exact ⟨C, hC⟩

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge.mask_actually_fires
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge.mask_is_not_constant
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge.mpf_channel_at_shipped_params
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MaskedPhaseDischarge.mpf_lowers
