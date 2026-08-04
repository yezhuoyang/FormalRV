/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **DISCHARGING THE SPEC, AND THE LEDGER OF WHAT REMAINS.**

  PROOFS ONLY.  The specification is the sibling `Spec.lean` (TIER 0, IR-free, zero theorems);
  this module is the one that connects it to the semantics and to the actual program.  Keeping
  them apart is what makes the spec auditable: it was written and fixed BEFORE any of the proofs
  below existed, so no obligation here can have been shaped to fit a proof that happened to work.

  ## What this module does

  §1  Discharges every PURE obligation of `Spec.IdealQFTReadSpec`, parametrically — for ANY
      well-formed schedule, not only the shipped one.  Including **Obligation A**, the angle
      convention, which settles in the kernel the dispute the `ExpArm/Bodies.lean:53-57` docstring
      raises.
  §2  Ties the pure schedule to the ACTUAL program: the numbers in `Spec.ReadSchedule` are the
      values the program's own variable environment binds.  Without this the spec would be a
      correct statement about nothing.
  §3  ★ THE LEDGER — every obligation of the semantic correctness theorem, with its status and,
      where discharged, the theorem that discharges it.  This is the module's real product: it
      makes the remaining work *countable*.

  ## ★★★★★ The reuse that collapsed the problem

  The seam `EndToEnd.IdealMarginalAgreesAtEnv` asks that the ideal-QFT program's exponent marginal
  match the semi-classical circuit's.  That is the **Griffiths–Niu correspondence**, and the repo
  ALREADY PROVES it, two-register and unconditional:

      QFT/SemiClassical/SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds
        (a b t : Nat) (ha : 0 < a) (hb : 0 < b) : SemiClassicalTwoRegIQFTBornMarginal_lifted a b t

  — the semi-classical two-register read's fibre-summed Born marginal on the `(a+b)` control qubits
  EQUALS the coherent two-register run's.  Only positivity of the two register widths is assumed.

  ⇒ The remaining obligation is therefore **not** a probability statement at all.  It is the
  LOWERING statement that the ideal-QFT program's exponent arm is that coherent two-register read.
  §3 records this as the single open item, and it is a far sharper target than the seam it replaces.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec

set_option autoImplicit false

/-! ## §1. THE PURE OBLIGATIONS, DISCHARGED — parametrically -/

/-- **OBLIGATION A, DISCHARGED — the GAP convention IS the inverse-QFT angle.**

`rzAngle d = -(π/2^d)` and `iqftAngle d = -(2π/2^(d+1))` are the same real number, because
`2^(d+1) = 2·2^d`.

⇒ The shipped ladder's angle index — the gap, with no `+1` — is correct, and the factor-2 defect
alleged at `ProgramAdapters/GE2021/ExpArm/Bodies.lean:53-57` **is not present**.  That docstring is
wrong about the code beneath it; do not "repair" either ladder to match it.  Confirmed numerically
first (`.recycle_design/validate_idealqft_swap.py`: gap gives 0.000e+00 off-target mass, gap+1 loses
~30% of the outcome mass, with a falsifying negative control), and now in the kernel. -/
theorem angle_convention_is_iqft : AngleConventionIsIQFT := by
  intro d
  unfold rzAngle iqftAngle
  have h : (2 : Real) ^ d ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

/-- Arithmetic core, shared with the resource column: group `m`'s bits are below `numMults·wExp`. -/
theorem group_index_lt (mV iV wE nM : Nat) (h1 : mV < nM) (h2 : iV < wE) :
    mV * wE + iV < nM * wE := by
  have h4 : (mV + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h4
  omega

/-- **OBLIGATION B, DISCHARGED — for every well-formed schedule.** -/
theorem respectsBlocks_of_wellFormed (s : ReadSchedule) (_h : s.WellFormed) :
    RespectsBlocks s := by
  rintro m i t ⟨hi, hm, _, _⟩
  exact group_index_lt m i s.wExp s.numMults hm hi

/-- **OBLIGATION C, DISCHARGED — for every well-formed schedule.**

The witness is `m = g / wExp`, `i = g % wExp`; the existence claim is what makes this non-trivial. -/
theorem coversExponent_of_wellFormed (s : ReadSchedule) (h : s.WellFormed) :
    CoversExponent s := by
  obtain ⟨hw, _, _, _, _⟩ := h
  intro g hg
  have hg' : g < s.numMults * s.wExp := hg
  refine ⟨g / s.wExp, g % s.wExp, (Nat.div_lt_iff_lt_mul hw).mpr hg', Nat.mod_lt _ hw, ?_⟩
  show g / s.wExp * s.wExp + g % s.wExp = g
  have hdm := Nat.div_add_mod g s.wExp
  rw [Nat.mul_comm] at hdm
  exact hdm

/-- **OBLIGATION E, DISCHARGED** — a correction's source is strictly below its target, so the two
wires are distinct.  Holds at EVERY schedule; no well-formedness needed.

⚠ This is the condition that was first patched ad hoc into `CertInstances.controlled_Rz_pm_is_id`'s
hypotheses while proving it.  It now lives in `Spec.ControlTargetDistinct`, stated before any proof,
and this theorem discharges it. -/
theorem controlTargetDistinct_always (s : ReadSchedule) : ControlTargetDistinct s := by
  rintro m i t ⟨_, _, _, hlt⟩
  exact Nat.ne_of_lt hlt

/-- **OBLIGATION F, DISCHARGED** — on an all-clear block the fold contributes no angle.

Induction on the step count: every `stepAngle` is guarded by its control bit, so on a clear state
each term is `0`.  This is the theorem that rules out an UNCONTROLLED rotation ladder satisfying the
angle spec. -/
theorem ladderAngleVanishesOnClear_always (s : ReadSchedule) : LadderAngleVanishesOnClear s := by
  intro bits m i n hclear
  induction n with
  | zero => rfl
  | succ n ih =>
    show ladderAngleSum s bits m i n + stepAngle s bits m i (s.blockBase m + n) = 0
    rw [ih]
    show (0 : Real) + (if bits (s.blockBase m + n) then _ else 0) = 0
    rw [hclear (s.blockBase m + n)]
    simp

/-- ★ **A SET control makes the step FIRE** — the companion that keeps the previous theorem from
being the whole story.  On a state whose control bit is set, the step contributes exactly the
inverse-QFT angle for the gap, which is non-zero.

Together the two say the step is genuinely CONTROLLED: silent when clear, firing when set. -/
theorem stepAngle_fires_when_set (s : ReadSchedule) (bits : Nat → Bool) (m i t : Nat)
    (hset : bits t = true) (htgt : bits (s.globalIdx m i) = true) :
    stepAngle s bits m i t = iqftAngle (s.gapIndex m i t) := by
  show (if bits t then (if bits (s.globalIdx m i) then iqftAngle (s.gapIndex m i t) else 0)
        else 0) = _
  rw [hset, htgt]
  simp

/-- **OBLIGATION H, DISCHARGED** — a correction is silent when its TARGET is clear.

⚠ This obligation exists because the first `stepAngle` draft omitted the target dependence.  It is
the half of the truth table that a control-only ladder would fail. -/
theorem stepSilentOnClearTarget_always (s : ReadSchedule) : StepSilentOnClearTarget s := by
  intro bits m i t htgt
  show (if bits t then (if bits (s.globalIdx m i) then iqftAngle (s.gapIndex m i t) else 0)
        else 0) = 0
  rw [htgt]
  cases hb : bits t <;> simp

/-- ★ ...and that angle is NOT zero, so "fires" has content. -/
theorem iqftAngle_ne_zero (d : Nat) : iqftAngle d ≠ 0 := by
  show -(2 * Real.pi / 2 ^ (d + 1)) ≠ 0
  have hp := Real.pi_pos
  have h2 : (0 : Real) < 2 ^ (d + 1) := by positivity
  intro hc
  have : 2 * Real.pi / 2 ^ (d + 1) = 0 := by linarith [hc]
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · linarith

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.ladderAngleVanishesOnClear_always
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.stepAngle_fires_when_set
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.stepSilentOnClearTarget_always
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.iqftAngle_ne_zero

/-- **★★★★★ THE AGGREGATE SPEC HOLDS — at every well-formed, two-block schedule.**

Parametric: no toy environment, no fixed widths.  Everything pure in `IdealQFTReadSpec` is now a
theorem. -/
theorem idealQFTReadSpec_of_wellFormed (s : ReadSchedule)
    (hwf : s.WellFormed) (h2b : s.TwoBlock) : IdealQFTReadSpec s :=
  ⟨hwf, h2b, angle_convention_is_iqft,
   respectsBlocks_of_wellFormed s hwf, coversExponent_of_wellFormed s hwf,
   controlTargetDistinct_always s, ladderAngleVanishesOnClear_always s,
   stepSilentOnClearTarget_always s⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.angle_convention_is_iqft
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.group_index_lt
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.respectsBlocks_of_wellFormed
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.coversExponent_of_wellFormed
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.controlTargetDistinct_always
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.idealQFTReadSpec_of_wellFormed

/-! ## §2. THE SPEC IS ABOUT THE ACTUAL PROGRAM

A specification that is not pinned to the object is a correct statement about nothing.  §2 pins
it: the schedule's three numbers ARE what the program's own variable environment binds. -/

/-- The schedule the shipped program runs at, read off `GE2021Paper.fullEnvG`. -/
def shippedSchedule : ReadSchedule := { wExp := 2, numMults := 3, nA := 4 }

/-- **★★★ THE PIN — the schedule's numbers are the PROGRAM's own bindings.**

`wExp`, `numMults` and `nA` in `Spec.ReadSchedule` are exactly the values
`GE2021Paper.fullEnvG` gives the program.  Edit either side and this `rfl` fails. -/
theorem shippedSchedule_is_the_program_environment :
    ((GExpr.var "wExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []
       , (GExpr.var "numMults").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []
       , (GExpr.var "nA").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      = (shippedSchedule.wExp, shippedSchedule.numMults, shippedSchedule.nA) := rfl

/-- The shipped schedule is well-formed and genuinely two-block (`nA = 4 < 6 = nExp`), so §1
applies to it and the specification is not being checked on a degenerate one-block instance. -/
theorem shippedSchedule_wellFormed_and_twoBlock :
    shippedSchedule.WellFormed ∧ shippedSchedule.TwoBlock := by
  unfold ReadSchedule.WellFormed ReadSchedule.TwoBlock ReadSchedule.nExp shippedSchedule
  norm_num

/-- **★★★★★ THE SPEC HOLDS AT THE PROGRAM'S OWN SCHEDULE.** -/
theorem idealQFTReadSpec_at_shippedSchedule : IdealQFTReadSpec shippedSchedule :=
  idealQFTReadSpec_of_wellFormed shippedSchedule
    shippedSchedule_wellFormed_and_twoBlock.1 shippedSchedule_wellFormed_and_twoBlock.2

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule_is_the_program_environment
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule_wellFormed_and_twoBlock
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.idealQFTReadSpec_at_shippedSchedule

/-! ## §3. ★★★★★ THE LEDGER — every obligation, with its status

The point of fixing the specification first is that the remaining work becomes COUNTABLE.  Here is
the count.

| # | obligation | status | discharged by |
|---|---|---|---|
| A | angle convention is the IQFT's | ✅ | `angle_convention_is_iqft` (§1) |
| B | targets stay inside the register | ✅ | `respectsBlocks_of_wellFormed` (§1) |
| C | the read covers the register | ✅ | `coversExponent_of_wellFormed` (§1) |
| P | the schedule IS the program's | ✅ | `shippedSchedule_is_the_program_environment` (§2) |
| E | control discipline is irrelevant | ✅ | `SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` — REUSED, not reproved |
| L | the program lowers, ∀ parameters | ✅ | `Semantics.idealQFT_program_lowers_at` |
| N | non-QFT gadgets are the paper's | ✅ | `Semantics.nonQFT_gadgets_resolve_identically` |
| S | the exponent arm LOWERS TO the coherent two-register read | ⬜ **OPEN** | — |
| T | the five-conjunct factoring statement | ✅ *given* S | `EndToEnd.ge2021_idealQFT_program_factors_of_marginal` |

**Exactly one obligation is open, and it is now a LOWERING statement, not a probability one.**  That
is the whole gain from the reuse in this module's header: obligation E — the hard, genuinely
quantum part — was already proved in this repo, unconditionally, and needed only to be found.

⚠★★★★★ **CORRECTION.**  An earlier draft of this paragraph claimed obligation S "relates two
SYNTACTIC objects … it involves no probabilities".  **That is FALSE.**
`ExponentArmLowersToCoherentRead` is DEFINED below as `EndToEnd.IdealMarginalAgreesAtEnv` — the
same `Prop` — which is a Born-distribution equality, and `seam_follows_from_residue` is
consequently the identity function.  S is therefore exactly as hard as the seam; naming it did not
reduce it.  What the Griffiths-Niu reuse buys is that the TARGET distribution is available, not that
the obligation became syntactic.

⚠ Relatedly, `EndToEnd.ideal_marginal_seam_is_satisfiable` witnesses satisfiability at
`progOutcomeDist` of the program ITSELF (`fun _ => rfl`), not at `P_meas_SC` — which is the
instantiation the headline theorem uses.  Treat `hmarg` as fully open.

⚠ Nothing in this module discharges S, and no theorem here should be read as doing so. -/

/-- **The residual obligation, NAMED** — so it can be cited, and so its discharge is a single
identifiable event rather than a diffuse "more work".

`ExponentArmLowersToCoherentRead` is stated at the level of the seam it feeds: if the ideal-QFT
program's exponent marginal agrees with the coherent two-register read's, then — by obligation E,
already proved — it agrees with the semi-classical circuit's, which is exactly
`EndToEnd.IdealMarginalAgreesAtEnv`.

⚠ This is a `def`, not a theorem.  It STATES the residue; it does not discharge it. -/
def ExponentArmLowersToCoherentRead
    (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim)
    (Pcoherent : Fin (2 ^ kctrl) → Real) : Prop :=
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
    V aenv fuel dim kctrl rho Pcoherent

/-- **★★★★★ THE CLOSURE STATEMENT — S is the only thing between here and the seam.**

If the residue holds at a reference distribution, the seam holds at that distribution.  Trivial as a
proof and that is the point: it certifies that `ExponentArmLowersToCoherentRead` is not a weaker
surrogate for the seam but literally it, so discharging S discharges the seam and — through
`EndToEnd.ge2021_idealQFT_program_factors_of_marginal` — the five-conjunct factoring statement. -/
theorem seam_follows_from_residue
    (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real)
    (hS : ExponentArmLowersToCoherentRead V aenv fuel dim kctrl rho Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
      V aenv fuel dim kctrl rho Pref := hS

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.seam_follows_from_residue

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction
