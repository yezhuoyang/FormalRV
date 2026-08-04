/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Certified
  ─────────────────────────────────────────────────────────
  ★ TIER 6 — THE AGGREGATE for `gLoop1`.  One structure, one field per obligation.

  ## Why a structure and not a conjunction

  The repo's own lesson, twice over.  `Contract.Obligation` §8 says an aggregate "merely COLLECTS
  certificates that already exist… a consumer that needs only cost must be able to require only
  cost".  And this folder's `Spec.Valid` began life as a ten-way `∧`, which meant consumers reached
  its clauses through `h.2.2.2.2.2.2.1` and adding one clause SILENTLY re-indexed every existing
  projection — a spec change turning into a wrong proof.

  A structure fixes both: each obligation has a NAME, so a missing supplier is a missing FIELD (a
  compile error naming the thing that is absent) rather than a shifted index.  This is the
  obligation-BUNDLE pattern the project handoff's M6 asks for.

  ## ★★★ WHAT THIS BUNDLE DOES **NOT** CONTAIN, and why that is the honest shape

  **No functional correctness.**  TIER 5 is deliberately absent.  The owner's standing directive is
  that below PPM the parametric program is verified for well-typedness / wiring / resource /
  system-invariants and **not** denotational equality; and `Contracts.lean` records the measurement
  that makes the alternative impossible anyway (`decide` on the instantiated `gLoop1` overflows the
  kernel stack at the smallest valid configuration).

  **No unconditional cost.**  `Circ.cost?` returns `none` on an un-inlined `Circ.call`, so
  `gLoop1`'s Toffoli count is `numWin ×` its body's *given the five callee counts* — which are the
  CALLEES' tier-4 obligation, not this gadget's.  The bundle therefore carries the cost column as a
  FUNCTION of that hypothesis (`toffOfCallees`), so the residual is visible in the type rather than
  buried in a docstring.

  ⇒ A reader can see, from the field list alone, exactly what `gLoop1` is certified for and exactly
  what is still owed.  That is the whole point of the tier.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Ancilla
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Cost

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Certified

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec
open FormalRV.Shor.ProgramAdapters.Gidney2025

set_option autoImplicit false

/-! ## §1. The bundle -/

/-- **★★★ `gLoop1` CERTIFIED** — every obligation Tiers 2–3 discharge, as named fields.

Read the field list as the gadget's contract:

  * `valid`      — the layout is well-formed and NON-DEGENERATE (positive window width and count,
                   `2^winW` product wires, a stride-3 accumulator band, a long enough table);
  * `addresses`  — every address handed to a callee is a wire of its declared register (TIER 2);
  * `footprint`  — nothing addressed escapes the declared width, INCLUDING the carry workspace;
  * `noAlias`    — the address register never overlaps the window being read, so the copy is a COPY;
  * `rows`       — every table row read is inside the table;
  * `release`    — ★ the X-basis measure-and-clear cannot touch the accumulator, the exponent, the
                   address or the product register (TIER 3). -/
structure LoopOneCertified (c : LoopOneCfg) : Prop where
  /-- The layout is valid and non-degenerate. -/
  valid : c.Valid
  /-- Every callee address is in its declared register. -/
  addresses : c.AddressesInLayout
  /-- Nothing addressed escapes the declared footprint. -/
  footprint : c.AddressesBelowFootprint
  /-- The address register never aliases the window being read. -/
  noAlias : c.NoAliasing
  /-- Every table row read is inside the table. -/
  rows : c.RowsInTable
  /-- ★ The release cannot touch anything that must survive. -/
  release : Ancilla.ReleaseSafe c

/-- **★★★ THE WHOLE BUNDLE FOLLOWS FROM THE LAYOUT ALONE.**

Every field is discharged from `c.Valid` — no circuit is evaluated, no callee fact is assumed, and
no field is left to the caller.  That is what makes the spec-driven order pay: the obligations were
stated over the layout, so the layout is all their proofs need. -/
theorem certified (c : LoopOneCfg) (h : c.Valid) : LoopOneCertified c where
  valid := h
  addresses := Layout.addressesInLayout c h
  footprint := Layout.addressesBelowFootprint c h
  noAlias := Layout.noAliasing c h
  rows := Layout.rowsInTable c h
  release := Ancilla.releaseSafe c h

/-! ## §2. The cost column, as an explicit residual

Not a field of §1, because it is not unconditional.  Making it a separate named theorem taking the
callee hypothesis is the point: the type says what is owed. -/

/-- **★★ THE TOFFOLI COUNT, GIVEN THE CALLEES.**  `gLoop1`'s count is `numWin · bodyToff c` as soon
as one window's count is supplied — and one window's count is `cxCascade` (0) + `lookupPP`
(`2^winW − winW − 1`) + `gidneyAddNoCarry` (`D − 1`) + `mxDescending` (0).

★ THE HYPOTHESIS IS THE RESIDUAL.  Discharging it means proving those four callee counts, which is
each callee's own tier-4 job.  It is stated here so a consumer cannot mistake the loop identity for
a closed count. -/
theorem toffOfCallees (c : LoopOneCfg) (env : VarEnv) (aenv : ArrEnv) (body : Circ)
    (f : Nat → Cost)
    (hnum : (GExpr.lit c.numWin).eval env aenv = c.numWin)
    (hb : ∀ k, body.costN? 0 (("j", (0 : Nat) + k) :: env) aenv = some (f k))
    (hT : ∀ k, (f k).toff = Cost.bodyToff c) :
    (((Circ.forRange "j" (GExpr.lit 0) (GExpr.lit c.numWin) body).costN? 0 env aenv).map (·.toff))
      = some (Cost.loopToff c) :=
  Cost.loop_toff_paper c env aenv body f hnum hb hT

/-! ## §3. ★★ NON-VACUITY — the bundle is inhabited, at TWO layouts

The project rule is that a certificate ends with a witness at concrete non-degenerate parameters.
Two are given, because one was not enough: `cfg1` sits at `winW = 1` where the lookup is FREE, and it
satisfied the UNDERSTATED footprint that `cfg2` exposed (`Spec.band_hi_ge_load_hi`). A single witness
would have hidden an eighth spec bug. -/

/-- The bundle at the one-window layout. -/
theorem cfg1_certified : LoopOneCertified Layout.cfg1 := certified _ Layout.cfg1_valid

/-- ★★ The bundle at the NON-DEGENERATE layout: two 3-bit windows, so the lookup genuinely costs. -/
theorem cfg2_certified : LoopOneCertified Layout.cfg2 := certified _ Layout.cfg2_valid

/-- ★ …and at that layout the Toffoli count is positive — the certification does not rest on the
`winW = 1` degeneracy. -/
theorem cfg2_toff_pos : 0 < Cost.loopToff Layout.cfg2 :=
  Cost.loopToff_pos Layout.cfg2 Layout.cfg2_valid Layout.cfg2_winW_ge_two

/-- ★★ The count at `cfg2`, explicitly: two windows × (`2^3 − 3 − 1` lookup + `3 − 1` adder) = 12. -/
theorem cfg2_toff_value : Cost.loopToff Layout.cfg2 = 12 := by decide

/-! ## §4. ★ The bundle can FAIL — three refutations

An aggregate that cannot fail certifies nothing.  Each control below breaks exactly one clause of the
spec, and each was written because the corresponding clause was MISSING from an earlier draft. -/

/-- ★ Aliased address register — rejected (omission found at TIER 2). -/
theorem cfgAlias_uncertified : ¬ LoopOneCertified Layout.cfgAlias :=
  fun hb => Layout.cfgAlias_not_valid hb.valid

/-- ★ Product register too small for a table row — rejected (omission (2)). -/
theorem cfgEmptyPP_uncertified : ¬ LoopOneCertified Layout.cfgEmptyPP :=
  fun hb => Layout.cfgEmptyPP_not_valid hb.valid

/-- ★★ Contiguous accumulator — rejected (omission (1), the stride-3 finding).  This is the control
that matters most: under the first draft's register model this layout was VALID. -/
theorem cfgFlatDlog_uncertified : ¬ LoopOneCertified Layout.cfgFlatDlog :=
  fun hb => Layout.cfgFlatDlog_not_valid hb.valid

/-- ★ Table too short for the rows the loop reads — rejected (omission (3)). -/
theorem cfgShortTable_uncertified : ¬ LoopOneCertified Layout.cfgShortTable :=
  fun hb => Layout.cfgShortTable_not_valid hb.valid

/-! ## §5. ★★ `gLoop2Step` CERTIFIED — the second gadget's bundle

Note the field list DIFFERS from `LoopOneCertified`, and that is the finding: `gLoop1` releases its
addend by X-basis measurement (a `ResetSafe`-shaped obligation) while `gLoop2Step` restores it via a
load/unload sandwich and measures only the carry.  A single fixed workspace-role record for the folder
would have mis-stated one of them. -/

/-- **★★★ `gLoop2Step` CERTIFIED.** -/
structure LoopTwoStepCertified (c : LoopTwoStepCfg) : Prop where
  /-- The step is well-formed: `cl ≤ n` (tenth bug — `cl = n` is a step both loops RUN), a positive
  modulus, `modulus < 2^cl` so neither the forward nor the inverse constant truncates (thirteenth bug),
  and `2 ≤ n` so the adder's hardcoded wires stay in band (twelfth bug). -/
  valid : c.Valid
  /-- ★ The add-back's write set does not contain its own control. -/
  flagReadOnly : c.FlagReadOnly
  /-- The add-back writes a subset of what the subtract writes. -/
  widthsNest : c.WidthsNest
  /-- The flag is a wire the subtract produces. -/
  flagInSubBand : c.FlagInSubBand
  /-- ★ Neither the load/unload sandwich nor the carry release disturbs the flag. -/
  flagUndisturbed : c.FlagUndisturbed

/-- **★★★ THE BUNDLE FOLLOWS FROM THE LAYOUT ALONE** — as with `gLoop1`, every field from `Valid`. -/
theorem stepCertified (c : LoopTwoStepCfg) (h : c.Valid) : LoopTwoStepCertified c where
  valid := h
  flagReadOnly := Layout.flagReadOnly c
  widthsNest := Layout.widthsNest c
  flagInSubBand := Layout.flagInSubBand c
  flagUndisturbed := Ancilla.flagUndisturbed c

/-- ★ The bundle at the concrete step, with its exact Toffoli count `2n = 8`. -/
theorem step1_certified : LoopTwoStepCertified Layout.step1 :=
  stepCertified _ Layout.step1_valid

theorem step1_toff_value : Cost.stepToff Layout.step1 = 8 := Cost.step1_toff

/-- ★★ …and the count is `2n` in general, so unlike `gLoop1` this gadget is NEVER free. -/
theorem step_toff_closed (c : LoopTwoStepCfg) (h : c.Valid) : Cost.stepToff c = 2 * c.n :=
  Cost.stepToff_eq c h

/-! ### ★ Refutations -/

/-- ★★ CORRECTED: `cl = n` is a step both loops RUN, so it is a WITNESS, not a refutation.  The old
`stepDegenerate_uncertified` refuted a legitimate configuration and only "passed" because `Valid` was
wrong (`Spec.lean`, tenth bug). -/
theorem stepAtFloor_certified : LoopTwoStepCertified Layout.stepAtFloor :=
  stepCertified _ Layout.stepAtFloor_valid

/-- ★★★ A one-bit add-back is REJECTED — the adder's hardcoded wires would escape its band. -/
theorem stepTooNarrow_uncertified : ¬ LoopTwoStepCertified Layout.stepTooNarrow :=
  fun hb => Layout.stepTooNarrow_not_valid hb.valid

/-- ★ The genuine control: `cl > n` is produced by no iteration. -/
theorem stepBelowFloor_uncertified : ¬ LoopTwoStepCertified Layout.stepBelowFloor :=
  fun hb => Layout.stepBelowFloor_not_valid hb.valid

/-- ★★ A modulus that does not fit its own `cl` — rejected.  The subtracted constant TRUNCATES to `0`
in `Nat` (`Layout.stepOverflow_threshold_truncates`) and the gadget becomes a silent no-op that still
type-checks: a VALUE degeneracy, the first of its kind here.  See `stepThresholdTooBig_uncertified` for
the one-bit-narrower version of the same defect, which the pre-thirteenth-bug spec ACCEPTED. -/
theorem stepOverflow_uncertified : ¬ LoopTwoStepCertified Layout.stepOverflow :=
  fun hb => Layout.stepOverflow_not_valid hb.valid

/-! ## §6. ★★★★★ `gLoop2` / `gUnloop2` CERTIFIED — the first RELATIONAL bundle

The two previous bundles certify a gadget in isolation.  This one certifies a PAIR: `gUnloop2` must
undo `gLoop2`.  So its fields are of two kinds — the per-iteration bundles (every step of both loops is
a certified step) and the relational facts (same widths, inverse constants, same wires).

★ THE FIELD LIST IS WHAT MAKES THE CLAIM HONEST.  Dropping `invertsPointwise` would leave a bundle
that certifies both loops individually while saying nothing about their composition — which is exactly
the state the development was in before the thirteenth bug was found, when `gUnloop2Step`'s gated
add-back could silently be the identity with every per-step obligation green. -/

/-- **★★★★★ `gLoop2` / `gUnloop2` CERTIFIED AS AN INVERSE PAIR.** -/
structure LoopTwoCertified (c : Spec.LoopTwoCfg) : Prop where
  /-- The loop is well-formed: at least one iteration, a modulus that fits its own `cl`
  (thirteenth bug), and `2 ≤ cl` so no iteration is too narrow for the adder (twelfth bug). -/
  valid : c.Valid
  /-- ★ The loop is NON-EMPTY — no obligation below is vacuous. -/
  itersPos : 0 < c.iters
  /-- ★★ Every `gLoop2` step is a certified step, so all five step-level obligations hold at every
  iteration. -/
  forwardStepsCertified : ∀ t, t < c.iters → LoopTwoStepCertified (c.stepAt (c.loop2N t))
  /-- ★★ …and every `gUnloop2` step likewise. -/
  inverseStepsCertified : ∀ t, t < c.iters → LoopTwoStepCertified (c.stepAt (c.unloop2N t))
  /-- ★★★ THE RELATIONAL FIELD: at every iteration the mirror step runs at the same width and emits
  the two's-complement constant at each of the two widths, both non-degenerate. -/
  invertsPointwise : ∀ t, t < c.iters →
    (c.stepAt (c.unloop2N (c.iters - 1 - t))).n = (c.stepAt (c.loop2N t)).n ∧
    (c.stepAt (c.loop2N t)).addBackConst
        + (c.stepAt (c.unloop2N (c.iters - 1 - t))).unAddBackConst
      = 2 ^ (c.stepAt (c.loop2N t)).n ∧
    (c.stepAt (c.loop2N t)).subConst
        + (c.stepAt (c.unloop2N (c.iters - 1 - t))).unSubConst
      = 2 ^ ((c.stepAt (c.loop2N t)).n + 1) ∧
    0 < (c.stepAt (c.loop2N t)).addBackConst ∧
    0 < (c.stepAt (c.unloop2N (c.iters - 1 - t))).unAddBackConst
  /-- ★★★ …and the mirror step operates on the same WIRES, not merely at the same width. -/
  framesMeet : ∀ t, t < c.iters →
    c.unloop2SubFamily (c.iters - 1 - t) = c.loop2SubFamily t
  /-- ★ The forward loop only ever narrows its frame… -/
  forwardCoNested : (c.loop2SubFamily).CoNested
  /-- ★ …and the inverse loop only ever widens it. -/
  inverseNested : (c.unloop2SubFamily).Nested
  /-- ★★★ TIER 3 — THE ANSWER SURVIVES EVERY RELEASE.  At every iteration of the forward loop, no wire
  the measured carry release touches is a wire of the accumulator.  By residue: carries at `≡ 2 mod 3`,
  accumulator at `≡ 1 mod 3`.  Span-disjointness cannot prove this — the two interleave in one band. -/
  accSurvivesRelease : ∀ t, t < c.iters → ∀ w,
    (Ancilla.loop2Carry c t).Mem w → ¬ (Ancilla.loop2Acc c t).Mem w
  /-- ★★ …and likewise at every iteration of the inverse loop. -/
  inverseAccSurvivesRelease : ∀ t, t < c.iters → ∀ w,
    (c.stepAt (c.unloop2N t)).stepCarry.Mem w → ¬ (c.stepAt (c.unloop2N t)).acc.Mem w
  /-- ★★ TIER 3 — THE RELEASE IS CONFINED: every carry wire is inside the step's own `3(n+1)` band, so
  no iteration's release can reach another register. -/
  carryConfined : ∀ t, t < c.iters → ∀ w,
    (Ancilla.loop2Carry c t).Mem w → (c.stepAt (c.loop2N t)).subBand.Mem w
  /-- ★★★ TIER 4 — THE TOFFOLI TOTAL, in closed form.  A SUM over the shrinking schedule, not
  `iters ×` a per-step count: the register narrows each pass, so the product would be wrong.  Validated
  against the program's own AST cost walk (`Cost.loop2Toff_rsa` = 572 = `Gidney2025Direct.lean:1826`'s
  `oL2`). -/
  toffClosedForm : Cost.loop2Toff c + c.iters * c.iters = 2 * c.iters * (c.D - 1) + c.iters
  /-- ★★★ TIER 4 — THE INVERSE COSTS THE SAME, because it visits the same widths in the opposite
  order.  Independently confirmed by the program pinning `oU2 == 572` alongside `oL2 == 572`. -/
  inverseCostsSame : Cost.loop2Toff c = Cost.unloop2Toff c
  /-- ★★★★ TIER 4 — AND THE CIRCUIT IS NEVER MORE EXPENSIVE THAN THE PAPER'S OWN ROW, which prices
  every pass at the widest width.  The residual is the paper's uniform-width ACCOUNTING, and it errs in
  the paper's disfavour — so the program is paper-faithful as a circuit while being cheaper than the
  paper's ledger. -/
  withinPaperBudget : Cost.loop2Toff c ≤ Cost.paperLoop2Toff c

/-- **★★★★★ THE WHOLE PAIR FOLLOWS FROM THE LOOP LAYOUT ALONE.**  As with both earlier gadgets, every
field is discharged from `Valid` — including the relational ones.  That is the payoff of putting the
schedule algebra in TIER 0: "`gUnloop2` inverts `gLoop2`" needs no circuit and no semantics, because at
this tier it is a statement about widths and constants. -/
theorem loopCertified (c : Spec.LoopTwoCfg) (h : c.Valid) : LoopTwoCertified c where
  valid := h
  itersPos := Spec.LoopTwoCfg.iters_pos h
  forwardStepsCertified := fun _ ht => stepCertified _ (Spec.LoopTwoCfg.loop2_step_valid h ht)
  inverseStepsCertified := fun _ ht => stepCertified _ (Spec.LoopTwoCfg.unloop2_step_valid h ht)
  invertsPointwise := fun _ ht => Spec.LoopTwoCfg.inverts_pointwise h ht
  framesMeet := fun _ ht => Spec.LoopTwoCfg.families_meet_at_reversed_index h ht
  forwardCoNested := Spec.LoopTwoCfg.loop2SubFamily_coNested c
  inverseNested := Spec.LoopTwoCfg.unloop2SubFamily_nested c
  accSurvivesRelease := fun t _ w hcar hacc => Ancilla.loop2_acc_survives_release c t hcar hacc
  inverseAccSurvivesRelease := fun t _ w hcar hacc =>
    Ancilla.unloop2_acc_survives_release c t hcar hacc
  carryConfined := fun t _ w hcar => Ancilla.loop2_carry_in_band c t hcar
  toffClosedForm := Cost.loop2Toff_closed c h
  inverseCostsSame := Cost.loop2Toff_eq_unloop2Toff c h
  withinPaperBudget := Cost.paper_row_overcharges c h

/-- ★ The bundle at the concrete five-iteration loop. -/
theorem loop2cfg_certified : LoopTwoCertified Layout.loop2cfg :=
  loopCertified _ Layout.loop2cfg_valid

/-! ### ★ Refutations -/

/-- ★★★ `cl = 1` is REJECTED, and that is a finding about the PROGRAM's parameters: both loops run a
step at `n = cl`, so at `cl ≤ 1` the transcription emits a one-bit add-back whose adder writes off the
end of its band (`Layout.loopCfgNarrow_reaches_width_one`). -/
theorem loopCfgNarrow_uncertified : ¬ LoopTwoCertified Layout.loopCfgNarrow :=
  fun hb => Layout.loopCfgNarrow_not_valid hb.valid

/-- ★★★★★ A modulus too wide for its own `cl` is REJECTED — the thirteenth bug at the loop level.
Without the clause, `gUnloop2`'s gated add-back at the widest step has constant `0`
(`Layout.loopCfgFatModulus_inverse_degenerates`), so the inverse loop would not invert the forward one
while every per-step wiring and cost obligation stayed green. -/
theorem loopCfgFatModulus_uncertified : ¬ LoopTwoCertified Layout.loopCfgFatModulus :=
  fun hb => Layout.loopCfgFatModulus_not_valid hb.valid

/-- ★★ An EMPTY loop is REJECTED: at `cl = D` there are no iterations and every per-iteration field
above would hold vacuously.  The `itersPos` field is what makes this refutable rather than a bundle
that certifies nothing. -/
theorem loopCfgEmpty_uncertified : ¬ LoopTwoCertified Layout.loopCfgEmpty :=
  fun hb => Layout.loopCfgEmpty_not_valid hb.valid

/-- ★★★★★ …and the vacuity is REAL, which is the point of carrying `itersPos`: the empty loop
satisfies every per-iteration field, so a bundle without `itersPos` would CERTIFY it.  Machine-checked
rather than asserted — this repo has shipped exactly this defect before
(`Capstone/CleanJointWitness.lean` §6). -/
theorem loopCfgEmpty_satisfies_every_per_iteration_field :
    (∀ t, t < Layout.loopCfgEmpty.iters →
      LoopTwoStepCertified (Layout.loopCfgEmpty.stepAt (Layout.loopCfgEmpty.loop2N t))) ∧
    (∀ t, t < Layout.loopCfgEmpty.iters →
      LoopTwoStepCertified (Layout.loopCfgEmpty.stepAt (Layout.loopCfgEmpty.unloop2N t))) := by
  refine ⟨fun t ht => absurd ht ?_, fun t ht => absurd ht ?_⟩ <;>
    · rw [Layout.loopCfgEmpty_really_empty]; omega

/-- ★★ A step-level bundle that the too-big threshold breaks — the numbers `step1` used to carry. -/
theorem stepThresholdTooBig_uncertified : ¬ LoopTwoStepCertified Layout.stepThresholdTooBig :=
  fun hb => Layout.stepThresholdTooBig_not_valid hb.valid


/-! ### ★★★★★ THE AGGREGATE IS NOW COMPLETE FOR GADGET 3

Every tier's obligation, discharged from `Valid` alone — wiring, ancilla cleanness, resource, and the
relational inversion.  That is what the hierarchy was for: the easy columns first, then the hard one,
then one record that carries all of them and cannot be assembled without each. -/

/-- ★★★★ The concrete loop's full ledger, read off the bundle. -/
theorem loop2cfg_full_ledger :
    Cost.loop2Toff Layout.loop2cfg = Cost.unloop2Toff Layout.loop2cfg ∧
    Cost.loop2Toff Layout.loop2cfg ≤ Cost.paperLoop2Toff Layout.loop2cfg ∧
    0 < Layout.loop2cfg.iters :=
  ⟨loop2cfg_certified.inverseCostsSame, loop2cfg_certified.withinPaperBudget,
   loop2cfg_certified.itersPos⟩

/-- ★★★★★ AND THE ORACLE CHECK RIDES ON THE BUNDLE: at the RSA configuration the certified total is
`572`, which is exactly what the program's own AST cost walk reports (`oL2 == oU2 == 572`,
`Gidney2025Direct.lean:1826`).  A TIER-4 number validated against the emitted circuit rather than
against a callee's docstring — the only such number in this folder. -/
theorem rsa_loop2_certified_matches_program_cost_walk :
    LoopTwoCertified Cost.rsaLoop2 ∧
    Cost.loop2Toff Cost.rsaLoop2 = 572 ∧
    Cost.unloop2Toff Cost.rsaLoop2 = 572 :=
  ⟨loopCertified _ Cost.rsaLoop2_valid, Cost.loop2Toff_rsa.1, Cost.loop2Toff_rsa.2⟩

/-- ★★★ …and the empty-loop refutation still stands with the enlarged field list, so adding the ancilla
and resource columns did not make the bundle vacuously satisfiable. -/
theorem loopCfgEmpty_still_uncertified : ¬ LoopTwoCertified Layout.loopCfgEmpty :=
  fun hb => Layout.loopCfgEmpty_not_valid hb.valid


/-! ## §7. ★★★★★ THE BLOCKER CENSUS — what stands between this folder and a semantic-correctness theorem

An aggregate tier that lists only what it HAS certified is an overclaim by omission.  This section is
the complement: everything known to stand in the way, each item either carrying a machine-checked
witness in this folder or named explicitly as having none.

## ★ GADGET COVERAGE, counted

The frozen program defines SIXTEEN gadgets.  Adapter coverage as of 2026-07-29:

  * **SEVEN have a full tier column** — `gLoop1`, `gLoop2`, `gLoop2Step`, `gUnloop2`, `gUnloop2Step`,
    and now `gLoop3Step`, `gLoop3`: TIER 2 wiring, TIER 3 ancilla, TIER 4 resource, TIER 6 aggregate.
  * **FOUR have TIER 4 plus findings** — `gLoop4Step`, `gLoop4`, `gUnloop3Step`, `gUnloop3`: their
    Toffoli totals are established AND validated against the program's own AST walk (`Cost` §7:
    `785 = oL4`, `13028 = oU3`), and their defects and frame requirements are named in `Spec`/`Layout` —
    but they have no `Cfg`, no `Valid`, and no wiring obligations yet.
    ⚠ The `Cfg` is deliberately deferred, NOT merely unfinished: a wiring-shaped one would certify all
    four surviving vent sites as correct (§16's census is why), so the separating obligation has to come
    first.
  * **FIVE have NOTHING** — `gGradientPrep`, `gradLoadC`, `gradKickbackC`, `gQftStage`, `gQftMeasure`:
    the readout family.  Not reachable from `gApproxModexp`, reachable from `gShor`.

  ## ★ FIVE STAGE TOTALS ARE NOW ORACLE-VALIDATED

  `Cost.four_validated_stage_totals` collects them: `loop2 = unloop2 = 572`, `loop3 = 3522`,
  `loop4 = 785`, `unloop3 = 13028` — every one matching `Gidney2025Direct.lean:1833`'s AST walk over the
  instantiated term, and `loop1` matching the paper's row exactly in the file's own guard.  At the start
  of this work every number in this tier was read off a callee's DOCSTRING.

## ★★★ BLOCKERS WITH A GATED WITNESS IN THIS FOLDER

Enumerated in the theorem below, so the list cannot drift from what is actually proved.

## ★★★★★ BLOCKERS WITH NO WITNESS HERE, and why

  * **B-A — THE ADDER'S AND-ANCILLA RELEASE BASIS.**  Modelled in `Spec` §19 and gated in `Layout` §17
    as a DISCIPLINE (`mzDiscipline` vs `powerProductDiscipline`), not as a pattern match on the emitted
    gate list.  A real check needs `Circ`, which this folder does not import.  This is the ROOT CAUSE:
    it moots every X-basis release and every vent in the file physically, and it is present in every
    adder.
  * **B-B — VENT MASK PROVENANCE.**  `Spec` §16 models the five sites; ONE IS NOW FIXED IN THE PROGRAM
    (`gUnloop3`'s cleanup vent, `Gidney2025Direct.lean:1149-1163` — see `Layout` §18, where the pre-fix
    model is retained as a regression control), and three remain refuted.  The general provenance
    obligation ("the release this vent pays for is the one that wrote the slots") is a statement about a
    gate-list ORDER, not about a layout.  Needs `Circ`.
    ⚠ AND THE FIX MOVED NO GUARD: the program rebuilt with all 43+ `#guard`s passing before and after,
    which is the guard gap measured rather than asserted.
  * **B-C — THE LOOP4 WINDOW TRUNCATION.**  `Spec` §15 states both obligations and refutes the paper's
    own parameters.  The repair is a TIER-1 obligation — "the emitted `cxCascade` width equals the
    truncated window's width" — and the frozen program fails it whenever `winW ∤ register`.  ⚠ The two
    obligations must NOT both become `Valid` clauses: they conflict at RSA-2048 (25 vs 22), which would
    make `Valid` uninhabited and every theorem over it vacuous.
  * **B-D — THE INERT `Circ.Z`.**  `Circ.Z q ⨾ Circ.mz q = Circ.mz q` as a CHANNEL.  That is a
    denotational statement, above the PPM line, and outside this folder by the layered-syntax directive.
  * **B-E — THE READOUT FAMILY.**  Five gadgets, zero coverage.  Its safety currently rests on a
    two-slot margin held by an arithmetic coincidence in `layoutD` (`gradB = 0`, `expB = 76` against the
    adder's top slot `74`), stated in prose and nowhere as a clause.
  * **B-F — NO SEMANTIC CHAIN EXISTS TO EXTEND.**  `Audit/Gidney2025/Capstone/CleanChainVacuity.lean`
    derives `False` kernel-clean and IS in the default build root (`FormalRV.lean:92`).  So there is no
    G25 semantic result to build on — a semantic theorem would have to be constructed, not refactored. -/

/-- ★★★★★ **THE BLOCKERS THAT DO CARRY A MACHINE-CHECKED WITNESS.**  Each conjunct is discharged by a
gated theorem elsewhere in this folder, so this census cannot claim more than is proved.

★ Every one of these is a REFUTATION — a configuration or discipline the spec rejects.  That is the
honest shape of a blocker list: not "we have not proved X" but "here is the object that fails". -/
theorem semantic_blockers_with_witnesses :
    -- B-1  the adder escapes its own band at width 1, and the program reaches it at `cl ≤ 1`
    (¬ Layout.stepTooNarrow.Valid) ∧
    (¬ Spec.CalleeFootprint.Covers (3 * 1) (Spec.loop1Calls 1)) ∧
    -- B-2  the loop4 last window overruns BOTH the logical register and the declared band, at the
    --      RSA-2048 parameter set.  ⚠ The TRANSCRIPTION's defect: the paper's python truncates its
    --      window slice and needs no such clause (see `Spec` §15's attribution note).
    (¬ Spec.rsaScan4.LogicalFits ∧ ¬ Spec.rsaScan4.BandFits) ∧
    -- B-3  four of five vent sites are refuted, symbolically in every layout base and width
    (∀ accBase f : Nat, ¬ (Spec.ventLoop4 accBase f).Correct) ∧
    -- ★ site 4 is now FIXED in the program; the pre-fix model is kept as a regression control and the
    -- post-fix site is GREEN.  Both are stated so the repair stays attributable.
    (∀ resBase ell : Nat, ¬ (Spec.ventCleanup resBase ell).Correct) ∧
    (∀ resBase ell : Nat, (Spec.ventCleanupFixed resBase ell).Correct) ∧
    -- B-4  the adder's carry release is not a faithful AND-release, while the repo's own
    --      `powerProductRelease` is — so the obligation is satisfiable and the failure is real
    (¬ Spec.mzDiscipline.FaithfulForAnd ∧ Spec.powerProductDiscipline.FaithfulForAnd) ∧
    -- B-5  the keystone's flag and the comparator's flag collide on the slot the enclosing `cif` tests
    (∀ bits : Nat, (Spec.SlotReg.mk (Spec.keystoneFlag bits) 1 1).Collides
      (Spec.SlotReg.mk (Spec.comparatorFlag (bits + 1)) 1 1)) :=
  ⟨Layout.stepTooNarrow_not_valid,
   Layout.loop1_frame_fails_at_one,
   Layout.loop4_last_window_overruns,
   fun accBase f => Spec.ventLoop4_red accBase f,
   fun resBase ell => Spec.ventCleanup_red resBase ell,
   fun resBase ell => Spec.ventCleanupFixed_green resBase ell,
   Layout.carry_release_red_powerproduct_green,
   fun bits => Layout.keystone_and_comparator_collide_on_the_branch_slot bits⟩

/-- ★★★★ …AND THE CENSUS IS NOT VACUOUS: the five gadgets that DO have a tier column are certified, at
both an invented witness and the program's real prime data.  A blocker list is only meaningful beside a
non-empty achievement list. -/
theorem certified_beside_the_blockers :
    LoopOneCertified Layout.cfg1 ∧
    LoopOneCertified Layout.cfg2 ∧
    LoopTwoStepCertified Layout.step1 ∧
    LoopTwoCertified Layout.loop2cfg ∧
    LoopTwoCertified Cost.rsaLoop2 ∧
    Spec.realStep.Valid ∧ Spec.realLoop.Valid :=
  ⟨cfg1_certified, cfg2_certified, step1_certified, loop2cfg_certified,
   loopCertified _ Cost.rsaLoop2_valid, Spec.realStep_valid, Spec.realLoop_valid⟩

/-! ## §8. ★★★★★ GADGET 4 CERTIFIED — `gLoop3Step` and `gLoop3`

The fourth bundle, and the first over a gadget whose address is assembled from two DIFFERENT registers.

★★★★★ WHAT THIS BUNDLE DELIBERATELY OMITS, and why the omission is the honest part.

There is **no vent field**.  `Spec` §16's census refutes four of the five `ventPhaseup` sites, and one
of them (`gLoop4Step:993`) is in this gadget's sibling.  A field asserting vent correctness would be
FALSE; a field asserting vent *incorrectness* would make the bundle uninhabitable.  The vent obligation
is about a gate-list ORDER (`SlotSchedule.LastWriter`), not about a layout, so it belongs to a tier this
folder does not reach.  Recorded here rather than silently left out.

★ Likewise there is no field for `gUnloop3`'s pass-2 arithmetic zeroing: that is a VALUE fact about
`lookup3a`'s contents and is not checkable from the AST.  It is marked UNVERIFIED in `Spec` §23's notes
and must not be smuggled in via a swap-count theorem — a swap count says nothing about which band is
live. -/

/-- **★★★ `gLoop3Step` CERTIFIED.**  Note the field list differs again from the three earlier bundles:
this gadget has TWO address sources and a frame obligation, and no flag. -/
structure LoopThreeStepCertified (c : Spec.LoopThreeStepCfg) : Prop where
  /-- The layout is well-formed: strides, capacities, the `2·w3` address, the keystone frame, both
  window capacities, one-cube table coverage, and ten pairwise disjointness clauses. -/
  valid : c.Valid
  /-- ★★★ The two address halves are DISJOINT — otherwise the two cascades overwrite each other's bits
  and the concatenated address is garbage. -/
  halvesDisjoint : ∀ x, c.addrLow.Mem x → ¬ c.addrHigh.Mem x
  /-- ★★ …and together they COVER the address register, so the concatenation is exact. -/
  halvesCover : ∀ x, c.addr.Mem x → c.addrLow.Mem x ∨ c.addrHigh.Mem x
  /-- ★★★ Every `Q_dlog` window read is inside `Q_dlog`, at stride 3. -/
  dlogWindowsContained : ∀ j x, j < c.numWinA → (c.dlog.window c.w3 j).Mem x → c.dlog.Mem x
  /-- ★★★ …and every `Q_result` window read is inside `Q_result`. -/
  resWindowsContained : ∀ k x, k < c.numWinB → (c.res.window c.w3 k).Mem x → c.res.Mem x
  /-- ★★★★★ The helper band covers BOTH keystone callees — `gidneyModAddBack ell` and
  `gidneyCompare (ell+1)`, which reach the SAME top wire. -/
  keystoneFrameCovered : Spec.CalleeFootprint.Covers c.help.count c.helpCallees
  /-- ★★★ The address register aliases neither source, so each cascade is a genuine COPY. -/
  noAliasing : ∀ x, c.addr.Mem x → ¬ c.dlog.Mem x ∧ ¬ c.res.Mem x
  /-- ★★★ The address is disjoint from the helper band, so the lookup cannot overwrite its own
  address. -/
  addrDisjointFromHelp : ∀ x, c.addr.Mem x → ¬ c.help.Mem x
  /-- ★★ TIER 3 — the helper's addend and value bands are RESIDUE-disjoint, so the per-step release
  cannot touch the band the swap carries forward. -/
  helpBandsDisjoint : ∀ x, c.helpAddend.Mem x → ¬ c.helpValue.Mem x
  /-- ★★★★★ TIER 3 — the per-step X-basis release touches nothing that must survive. -/
  releaseSafe : ∀ x, c.helpAddend.Mem x → ¬ c.MustSurviveStep x

/-- **★★★★★ THE WHOLE BUNDLE FROM `Valid` ALONE**, as with every earlier gadget. -/
theorem stepThreeCertified (c : Spec.LoopThreeStepCfg) (h : c.Valid) :
    LoopThreeStepCertified c where
  valid := h
  halvesDisjoint := fun _ hlo hhi => Spec.LoopThreeStepCfg.addr_halves_disjoint c hlo hhi
  halvesCover := fun _ hx => Spec.LoopThreeStepCfg.addr_halves_cover c h hx
  dlogWindowsContained := fun j x hj hx => Spec.LoopThreeStepCfg.dlog_window_in_dlog c h j x hj hx
  resWindowsContained := fun k x hk hx => Spec.LoopThreeStepCfg.res_window_in_res c h k x hk hx
  keystoneFrameCovered := Spec.LoopThreeStepCfg.help_covers_keystone c h
  noAliasing := fun _ haddr => Spec.LoopThreeStepCfg.no_aliasing c h haddr
  addrDisjointFromHelp := fun _ haddr hhelp =>
    Spec.LoopThreeStepCfg.addr_disjoint_from_help c h haddr hhelp
  helpBandsDisjoint := fun _ ha hv => Spec.LoopThreeStepCfg.helpAddend_helpValue_disjoint c ha hv
  releaseSafe := fun _ ha => Spec.LoopThreeStepCfg.step_release_safe c h ha

/-- **★★★★★ `gLoop3` CERTIFIED** — the loop, its swap, its cube map and its cost. -/
structure LoopThreeCertified (c : Spec.LoopThreeCfg) : Prop where
  valid : c.Valid
  /-- ★ At least one round, so nothing below is vacuous. -/
  roundsPos : 0 < c.rounds
  /-- ★★★★★ Every step of the double loop is a certified step — the place the CORRECTED table bound is
  used (the startup consumes cube `0`, so the table needs `numWinA·numWinB + 1` cubes). -/
  stepsCertified : ∀ j k, j < c.numWinA → k < c.numWinB → LoopThreeStepCertified (c.stepAt j k)
  /-- ★★★ The swap's operands have equal width and stride — `accYSwapG` is a swap only if they do. -/
  swapCongruent : c.resVal.count = c.helpVal.count ∧ c.resVal.stride = c.helpVal.stride
  /-- ★★★ …and they are disjoint, so it exchanges two distinct registers. -/
  swapDisjoint : ∀ x, c.resVal.Mem x → ¬ c.helpVal.Mem x
  /-- ★★★★★ THE PER-ROUND CLEAR PRESERVES THE ANSWER.  ★ This, and NOT any swap-count equality, is the
  load-bearing fact about the swap: the clear runs in the same round as the swap, so `Q_helper`'s value
  band is `|0⟩` at every round boundary and the live register is round-INDEPENDENT. -/
  roundClearPreservesAnswer : ∀ x, c.helpVal.Mem x → ¬ c.resVal.Mem x
  /-- ★★★ Every step's table read fits — the corrected bound, per step. -/
  stepReadsFit : ∀ j k, j < c.numWinA → k < c.numWinB →
    c.stepTOff j k + 2 ^ (2 * c.w3) ≤ c.tableLen
  /-- ★★★★ TIER 4 — the Toffoli total, and the residual against the paper's row is exactly `2` per
  step (the keystone runs at `ell+1`; the row charges `ad ell`). -/
  toffResidual : Cost.loop3Toff c = Cost.paperLoop3Toff c + 2 * Cost.loop3Steps c

/-- **★★★★★ AND THE WHOLE LOOP BUNDLE FROM `Valid` ALONE.** -/
theorem loopThreeCertified (c : Spec.LoopThreeCfg) (h : c.Valid) : LoopThreeCertified c where
  valid := h
  roundsPos := Spec.LoopThreeCfg.rounds_pos h
  stepsCertified := fun _ _ hj hk => stepThreeCertified _ (Spec.LoopThreeCfg.stepAt_valid c h hj hk)
  swapCongruent := Spec.LoopThreeCfg.swap_operands_congruent c
  swapDisjoint := fun _ hr hh => Spec.LoopThreeCfg.swap_operands_disjoint c h hr hh
  roundClearPreservesAnswer := fun _ hh hr =>
    Spec.LoopThreeCfg.round_clear_preserves_answer c h hh hr
  stepReadsFit := fun _ _ hj hk => Spec.LoopThreeCfg.step_read_fits c h hj hk
  toffResidual := Cost.loop3_residual_is_two_per_step c (by have := Spec.LoopThreeCfg.ell_ge h; omega)

/-! ### The bundles at the witnesses -/

theorem cfg3_certified : LoopThreeStepCertified Layout.cfg3 :=
  stepThreeCertified _ Layout.cfg3_valid

theorem loop3cfg_certified : LoopThreeCertified Layout.loop3cfg :=
  loopThreeCertified _ Layout.loop3cfg_valid

/-- ★★★★ …and at the `rsaD` configuration, where the cost is the oracle-validated `3522`. -/
theorem rsaLoop3_certified : LoopThreeCertified Cost.rsaLoop3 :=
  loopThreeCertified _ Cost.rsaLoop3_valid

theorem rsaLoop3_certified_cost : Cost.loop3Toff Cost.rsaLoop3 = 3522 := Cost.loop3Toff_rsa.1

/-! ### ★ Refutations — the seven controls, all uncertified -/

theorem cfg3NarrowHelp_uncertified : ¬ LoopThreeStepCertified Layout.cfg3NarrowHelp :=
  fun hb => Layout.cfg3NarrowHelp_not_valid hb.valid

theorem cfg3SmallPP_uncertified : ¬ LoopThreeStepCertified Layout.cfg3SmallPP :=
  fun hb => Layout.cfg3SmallPP_not_valid hb.valid

theorem cfg3ShortTable_uncertified : ¬ LoopThreeStepCertified Layout.cfg3ShortTable :=
  fun hb => Layout.cfg3ShortTable_not_valid hb.valid

theorem cfg3AddrWrongWidth_uncertified : ¬ LoopThreeStepCertified Layout.cfg3AddrWrongWidth :=
  fun hb => Layout.cfg3AddrWrongWidth_not_valid hb.valid

theorem cfg3FlatDlog_uncertified : ¬ LoopThreeStepCertified Layout.cfg3FlatDlog :=
  fun hb => Layout.cfg3FlatDlog_not_valid hb.valid

theorem cfg3AliasAddr_uncertified : ¬ LoopThreeStepCertified Layout.cfg3AliasAddr :=
  fun hb => Layout.cfg3AliasAddr_not_valid hb.valid

theorem cfg3TooFewWindows_uncertified : ¬ LoopThreeStepCertified Layout.cfg3TooFewWindows :=
  fun hb => Layout.cfg3TooFewWindows_not_valid hb.valid

/-- ★★★★★ …and the one-cube-short table is uncertified AT THE LOOP LEVEL, which is where the
fourteenth defect lives. -/
theorem loop3cfgShortTable_uncertified : ¬ LoopThreeCertified Layout.loop3cfgShortTable :=
  fun hb => (Layout.loop3_short_table_shows_the_off_by_one_cube.2.2.1) hb.valid

end FormalRV.Shor.ProgramAdapters.Gidney2025.Certified

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.toffOfCallees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg1_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg2_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg2_toff_pos
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg2_toff_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfgAlias_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfgEmptyPP_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfgFlatDlog_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfgShortTable_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepCertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.step1_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.step1_toff_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.step_toff_closed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepAtFloor_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepTooNarrow_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepBelowFloor_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepOverflow_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loop2cfg_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCfgNarrow_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCfgFatModulus_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCfgEmpty_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCfgEmpty_satisfies_every_per_iteration_field
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepThresholdTooBig_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loop2cfg_full_ledger
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.rsa_loop2_certified_matches_program_cost_walk
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopCfgEmpty_still_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.semantic_blockers_with_witnesses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.certified_beside_the_blockers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.stepThreeCertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loopThreeCertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loop3cfg_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.rsaLoop3_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.rsaLoop3_certified_cost
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3NarrowHelp_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3SmallPP_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3ShortTable_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3AddrWrongWidth_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3FlatDlog_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3AliasAddr_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.cfg3TooFewWindows_uncertified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Certified.loop3cfgShortTable_uncertified
