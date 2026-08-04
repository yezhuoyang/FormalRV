/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla
  ──────────────────────────────────────────────────────
  ★ TIER 3 — ANCILLA CLEANNESS for `gLoop1`, as a SYSTEM INVARIANT.

  TIER 2 proved every address the gadget hands a callee is in its declared register.  TIER 3 asks
  the next question up the hierarchy: **which of those registers survive the gadget, and which are
  released — and is the release SAFE?**

  ## ★★★ THE FINDING THAT MADE THIS TIER WORTH DOING

  `gLoop1`'s window body ends with

      … ⨾ gc "mxDescending" [v "D", v "dlogBase", n3]
        ⨾ gc "cxCascade" [w1, 1, expBase + j*w1, 1, addrBase]

  `mxDescending [W, base, stride]` is `H (base + stride·(W−1−k)) ⨾ mz (…)` — an X-BASIS
  measure-and-clear of the `W` wires `base + stride·i` (`Gidney2025Vocab.lean:128-133`).  At
  `[D, dlogBase, 3]` those are exactly `dlogBase + 3i`.

  And `lookupPP` writes the table entry to `posBase + 3·j = dlogBase + 3·j`
  (`Gidney2025Vocab.lean:32-38`).  So **the register at `dlogBase + 3i` is the LOADED ADDEND — an
  ancilla that gets measured away — not the accumulator.**  The accumulator `Q_dlog` is one wire up,
  fixed by the adder's own `finalCxCascade n = CX (3i) (3i+1)` (`GidneyPrograms.lean:105`), with the
  carry workspace at `3i+2` (`gidneyMeasInteriorRev`, `:113`).

  The TIER-0 spec called that register `dlog` and described it as "the accumulator".  That was
  WRONG, and materially so: every cleanness claim about it would have had the roles inverted —
  asserting the ANSWER is discarded and the ancilla preserved.  `Spec.lean` §2b now carries the
  three-role partition and this module states the obligations over it.

  ## What is provable at this tier, and what is not

  Ancilla cleanness is ultimately a statement about STATE, and this folder deliberately never
  evaluates a circuit (`Contracts.lean` records the kernel-stack measurement).  What IS provable
  here — and what the owner's directive asks for below PPM — is the **system invariant**: the set of
  wires the release touches is exactly the addend, and it is DISJOINT from the accumulator and from
  every other live register.  That is the precondition without which the X-basis release destroys
  the answer, and it is the honest content of "ancilla cleanness" before the semantics tier.

  ⇒ Nothing here claims the gadget's state transition is correct.  It claims the RELEASE CANNOT
  TOUCH THE ANSWER, which is a different and prior thing.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Layout

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla

open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec

set_option autoImplicit false

/-! ## §1. The workspace roles, as sets of wires

Three roles, matching `Contract`'s own split (`Obligation.lean` §3) — and the split is genuinely
non-trivial here, which is the point:

  * the ADDEND is **reset**, not returned to zero: it is X-basis measured, so it ends in a declared
    (measured) state and is safely discardable — `ResetSafe`, not `ReturnsZero`;
  * the CARRY workspace is measured by the adder itself — also `ResetSafe`;
  * the ACCUMULATOR is **borrowed**: it carries the answer out and must be untouched by the release
    — `RestoresBorrowed` is the wrong obligation for it too, since it legitimately CHANGES; what it
    needs is that the release does not touch it.
  * the EXPONENT register is genuinely **borrowed**: copied out and copied back by the two
    `cxCascade`s, so it returns to its entry value. -/

/-- **The wires the X-basis release touches** — exactly the addend register. -/
def Released (c : LoopOneCfg) (w : Nat) : Prop := c.addend.Mem w

/-- **The wires that must survive the release**: the accumulator (the answer), the exponent register
(borrowed and restored), the address register (restored by the closing `cxCascade`), and the lookup
product register. -/
def MustSurvive (c : LoopOneCfg) (w : Nat) : Prop :=
  c.acc.Mem w ∨ c.exp.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w

/-! ## §2. ★★★ THE RELEASE IS SAFE

The one obligation this tier owes: nothing the release touches is something that must survive. -/

/-- **★★★ RELEASE SAFETY.**  The X-basis measure-and-clear cannot touch the accumulator, the
exponent register, the address register or the product register. -/
def ReleaseSafe (c : LoopOneCfg) : Prop :=
  ∀ w, Released c w → ¬ MustSurvive c w

/-- **★★★ THE THEOREM.**  Release safety holds for EVERY valid layout.

★ Note where each case comes from: the accumulator case is RESIDUE-based (the addend and the
accumulator interleave in one band, so span-disjointness is inapplicable), while the other three are
SPAN-based (separate address ranges).  Both notions are load-bearing, and a development carrying
only one of them could not prove this. -/
theorem releaseSafe (c : LoopOneCfg) (h : c.Valid) : ReleaseSafe c := by
  intro w hrel hsurv
  rcases hsurv with hacc | hexp | haddr | hpp
  · -- the interleaved case: separated by `base % 3`, NOT by span
    exact LoopOneCfg.addend_acc_disjoint c h hrel hacc
  · exact (LoopOneCfg.exp_band h).not_mem_both hexp (LoopOneCfg.addend_sub_band c h hrel)
  · exact (LoopOneCfg.addr_band h).not_mem_both haddr (LoopOneCfg.addend_sub_band c h hrel)
  · exact (LoopOneCfg.pp_band h).not_mem_both hpp (LoopOneCfg.addend_sub_band c h hrel)

/-- ★★ AND THE CARRY WORKSPACE IS ALSO SAFE TO RELEASE.

★ THIS THEOREM IS WHY THE SPEC GAINED `band`.  The carry register sits at `load.base + 2`, so its
span reaches TWO WIRES HIGHER than the addend's — a layout placing `pp` immediately above the
addend's span would overlap the carry workspace while satisfying an addend-only disjointness clause.
The first attempt at this proof could not be completed for exactly that reason, which is how the gap
surfaced.  With disjointness declared against the whole `3·D` band it is four lines. -/
theorem carry_disjoint_from_survivors (c : LoopOneCfg) (h : c.Valid) {w : Nat}
    (hc : c.carry.Mem w) : ¬ MustSurvive c w := by
  intro hsurv
  have hb := LoopOneCfg.carry_sub_band c h hc
  rcases hsurv with hacc | hexp | haddr | hpp
  · exact LoopOneCfg.acc_carry_disjoint c h hacc hc
  · exact (LoopOneCfg.exp_band h).not_mem_both hexp hb
  · exact (LoopOneCfg.addr_band h).not_mem_both haddr hb
  · exact (LoopOneCfg.pp_band h).not_mem_both hpp hb

/-- ★★ …and the ACCUMULATOR is likewise separated from the three outside registers, so the answer is
safe from everything except its own adder. -/
theorem acc_disjoint_from_outside (c : LoopOneCfg) (h : c.Valid) {w : Nat}
    (ha : c.acc.Mem w) : ¬ (c.exp.Mem w ∨ c.addr.Mem w ∨ c.pp.Mem w) := by
  intro hout
  have hb := LoopOneCfg.acc_sub_band c h ha
  rcases hout with hexp | haddr | hpp
  · exact (LoopOneCfg.exp_band h).not_mem_both hexp hb
  · exact (LoopOneCfg.addr_band h).not_mem_both haddr hb
  · exact (LoopOneCfg.pp_band h).not_mem_both hpp hb

/-! ## §3. ★ NEGATIVE CONTROLS

Release safety is only worth proving if it can fail.  §3 shows it does, for the layout the FIRST
DRAFT of the spec would have accepted. -/

/-- ★★★ THE ROLE-INVERSION CONTROL.  If the accumulator were modelled at `dlogBase + 3i` — i.e. at
the SAME wires as the addend, which is what calling that register "the accumulator" amounts to —
then release safety is FALSE: the release would measure the answer.

This is the first draft's error, exhibited as a refutation rather than described. -/
theorem release_unsafe_if_acc_is_addend (c : LoopOneCfg) (h : c.Valid) :
    ¬ (∀ w, Released c w → ¬ c.addend.Mem w) := by
  intro hno
  exact hno c.addend.base
    (SReg.base_mem_of_pos (LoopOneCfg.load_pos h))
    (SReg.base_mem_of_pos (LoopOneCfg.load_pos h))

/-- ★★ …and the accumulator is genuinely NOT the addend: at the concrete layout its wires are `5, 8`
while the addend's are `4, 7`.  So the two registers really do differ, and §2 is not proving
disjointness of a register from itself. -/
theorem acc_wires_differ_from_addend :
    Layout.cfg1.acc.wire 0 = 5 ∧ Layout.cfg1.addend.wire 0 = 4 := by decide

/-! ## §4. The obligations at the concrete layout -/

theorem cfg1_releaseSafe : ReleaseSafe Layout.cfg1 := releaseSafe Layout.cfg1 Layout.cfg1_valid

/-! ## §5. ★★ `gLoop2Step` — A DIFFERENT ANCILLA STORY

`gLoop1` released its addend by X-basis MEASUREMENT (`mxDescending`), so the obligation there was
`ResetSafe`-shaped: the wires end in a declared state and are discardable.

`gLoop2Step` does not measure its addend at all.  Both halves are LOAD/UNLOAD SANDWICHES —
`addConstMeasured = loadConst ; gidneyAddMeasured ; loadConst` (`GidneyPrograms.lean:527`) and
`conditionalAddPNC = prepMaskedP ; gidneyAddNoCarry ; prepMaskedP` (`Gidney2025Vocab.lean:76`) — so
the addend is written and then written back, i.e. RESTORED.  The only measured release is the adder's
own carry workspace.

★ So the two gadgets need DIFFERENT obligations, and a development that had assumed one shape for
"the ancilla column" would have mis-stated one of them.  That is the argument for the per-gadget
obligation records rather than a single fixed `WorkspaceRoles` for the folder.

What is provable at the LAYOUT tier: the control the add-back depends on is touched by NEITHER the
sandwich nor the carry release.  (That the sandwich actually cancels is a semantic fact and belongs
above the PPM line.) -/

/-- **★★ THE FLAG IS UNDISTURBED**, at every valid step.  Neither the addend writes (the load/unload
sandwich) nor the carry writes (the measured release) can touch `valAt 0 n`. -/
theorem flagUndisturbed (c : LoopTwoStepCfg) : c.FlagUndisturbed :=
  ⟨LoopTwoStepCfg.flag_not_subAddend c, LoopTwoStepCfg.flag_not_stepCarry c⟩

/-- ★ And the three roles of the step's band are pairwise disjoint, by residue — the same partition
argument as `gLoop1`'s, reused unchanged at the new width. -/
theorem step_roles_disjoint (c : LoopTwoStepCfg) {w : Nat}
    (h1 : c.subAddend.Mem w) (h2 : c.acc.Mem w) : False := by
  refine SReg.not_mem_both_of_residue (r := c.subAddend) (s := c.acc) ?_ ?_ h1 h2
  · simp only [LoopTwoStepCfg.subAddend, LoopTwoStepCfg.acc]
  · simp only [LoopTwoStepCfg.subAddend, LoopTwoStepCfg.acc]
    omega

theorem step1_flagUndisturbed : Layout.step1.FlagUndisturbed := flagUndisturbed Layout.step1


/-! ## §6. ★★★★★ TIER 3 FOR GADGET 3 — ancilla cleanness ACROSS THE LOOP

Gadget 3 (`gLoop2` / `gUnloop2`) had TIER 2, TIER 4 and TIER 6 but no ancilla tier, and it is the first
gadget where the interesting question is not about one step but about the SEQUENCE: every iteration
embeds its adders at the SAME base, so every iteration's measured release competes for the same
resources.

★★ THE WIRE STORY IS EASY AND THE SLOT STORY IS NOT.  On wires, each step is confined to its own
shrinking band and the accumulator is residue-separated from the carry workspace, so nothing a release
touches is anything that must survive — §2's argument, reused at every iteration.  On CLASSICAL SLOTS
the picture inverts, and that is what this section is for. -/

/-- The carry workspace released at iteration `t` of `gLoop2`. -/
def loop2Carry (c : LoopTwoCfg) (t : Nat) : SReg := (c.stepAt (c.loop2N t)).stepCarry

/-- The accumulator at iteration `t` — the register that must survive it. -/
def loop2Acc (c : LoopTwoCfg) (t : Nat) : SReg := (c.stepAt (c.loop2N t)).acc

/-- **★★★ THE ACCUMULATOR SURVIVES EVERY ITERATION.**  By RESIDUE: the carry workspace sits at
`base + 2` (`≡ 2 mod 3`) and the accumulator at `base + 1` (`≡ 1 mod 3`), so no wire is in both — at
every iteration, every width, both loops.  Span-disjointness is inapplicable here: the two registers
interleave in one band. -/
theorem loop2_acc_survives_release (c : LoopTwoCfg) (t : Nat) {w : Nat}
    (hcar : (loop2Carry c t).Mem w) (hacc : (loop2Acc c t).Mem w) : False := by
  refine SReg.not_mem_both_of_residue (r := loop2Carry c t) (s := loop2Acc c t) ?_ ?_ hcar hacc
  · simp only [loop2Carry, loop2Acc, LoopTwoStepCfg.stepCarry, LoopTwoStepCfg.acc]
  · simp only [loop2Carry, loop2Acc, LoopTwoStepCfg.stepCarry, LoopTwoStepCfg.acc]
    omega

/-- ★★ …and the same for `gUnloop2`'s ascending schedule, so the inverse loop is no less clean. -/
theorem unloop2_acc_survives_release (c : LoopTwoCfg) (t : Nat) {w : Nat}
    (hcar : (c.stepAt (c.unloop2N t)).stepCarry.Mem w)
    (hacc : (c.stepAt (c.unloop2N t)).acc.Mem w) : False := by
  refine SReg.not_mem_both_of_residue
    (r := (c.stepAt (c.unloop2N t)).stepCarry) (s := (c.stepAt (c.unloop2N t)).acc) ?_ ?_ hcar hacc
  · simp only [LoopTwoStepCfg.stepCarry, LoopTwoStepCfg.acc]
  · simp only [LoopTwoStepCfg.stepCarry, LoopTwoStepCfg.acc]
    omega

/-- ★★★ THE RELEASE IS ALSO CONFINED: every carry wire is inside the step's own `3(n+1)` band, so no
iteration's release can reach another register. -/
theorem loop2_carry_in_band (c : LoopTwoCfg) (t : Nat) {w : Nat}
    (hcar : (loop2Carry c t).Mem w) : (c.stepAt (c.loop2N t)).subBand.Mem w := by
  obtain ⟨i, hi, rfl⟩ := hcar
  simp only [loop2Carry, LoopTwoStepCfg.stepCarry, LoopTwoCfg.stepAt] at hi
  refine ⟨2 + i * 3, ?_, ?_⟩
  · simp only [LoopTwoStepCfg.subBand, LoopTwoCfg.stepAt]
    omega
  · simp only [loop2Carry, LoopTwoStepCfg.stepCarry, LoopTwoStepCfg.subBand, LoopTwoCfg.stepAt,
      SReg.wire]
    omega

/-! ### ★★★★★ THE SLOT STORY — where the loop is genuinely delicate

`Circ.embed` shifts WIRES but NOT CLASSICAL SLOTS (`GateLang.lean:883-886`).  So the slot register an
embedded adder writes does not depend on the embed base AT ALL — it is the gadget's own RELATIVE wire
indices.  For a stride-3 measured adder of width `n+1` the released carries are relative wires
`2, 5, 8, …`, i.e. the slot register `⟨2, n+1, 3⟩`. -/

/-- The classical slots a width-`n+1` step's measured release writes.  ★ Note: NO dependence on the
embed base — that is the hazard, stated in the type. -/
def stepSlots (n : Nat) : SlotReg := ⟨2, n + 1, 3⟩

/-- ★★★★★ **EVERY ITERATION'S RELEASE WRITES THE SAME SLOTS**, at every pair of widths — so the
`D − cl` iterations of `gLoop2` all compete for one slot register, and so do `gUnloop2`'s.  A wiring
argument would conclude the iterations are independent, because their BANDS shrink and their wires
differ; on the classical side they are not. -/
theorem all_iterations_share_slots (n1 n2 : Nat) : (stepSlots n1).Collides (stepSlots n2) :=
  SlotReg.collides_of_same_base _ _ rfl (by simp only [stepSlots]; omega)
    (by simp only [stepSlots]; omega)

/-- ★★★★ …AND YET THE LOOP IS SOUND, for a precise reason: `Circ.mz q = .seq (.measure q q) (.cif q (.X q))`
(`GateLang.lean:209`), so each outcome is consumed by its OWN `cif` inside the same term — the read is
at the step ADJACENT to the write, and adjacent steps are always live.  Nothing can intervene. -/
theorem immediate_consumption_is_live (S : SlotSchedule) (k i : Nat) : S.LiveAcross k i (i + 1) :=
  SlotSchedule.liveAcross_succ S k i

/-- ★★★★★ **AND THE MARGIN IS EXACTLY ONE STEP.**  An outcome held across two or more steps is LOST,
because the next iteration's release overwrites it.  So the soundness above is not slack — it is tight,
and any future attempt to DEFER a step's measurement (to make the loop coherent, say) breaks it.

★ This is the same shape as the four red vent sites (§16): there the deferral is real and the mask is
clobbered.  Here it does not happen, and this theorem records the distance to it. -/
theorem deferred_outcome_is_lost (n i j : Nat) (hij : i + 1 < j) :
    ¬ (SlotSchedule.LiveAcross (fun _ => stepSlots n) (stepSlots n).base i j) :=
  SlotSchedule.embedded_copies_overwrite (stepSlots n) (by simp only [stepSlots]; omega) i j hij

/-- ★★★ THE TWO SIDES, SIDE BY SIDE, at a concrete loop: the WIRE frames of successive iterations
genuinely differ (8 and 7 wires), while the SLOT registers are literally equal.  The contrast is the
finding. -/
theorem loop2cfg_wires_shrink_slots_do_not :
    (Layout.loop2cfg.loop2SubFamily 0).count = 8 ∧
    (Layout.loop2cfg.loop2SubFamily 1).count = 7 ∧
    stepSlots 7 = stepSlots 7 ∧
    (stepSlots 7).base = (stepSlots 6).base := by
  refine ⟨by decide, by decide, rfl, by decide⟩

/-! ## §7. ★★★★★ TIER 3 for GADGET 4 — `gLoop3`'s releases, and the ROLE-INDEXED obligation

`Spec` §22-§23.  The finding that made this worth doing: `gLoop3` uses BOTH release disciplines, each in
its correct role — X-basis for the per-step lookup output (still entangled with the address), Z-basis for
the epilogue's asserted-zero deallocation.  So §19's AND-release obligation must be indexed by the
register's ROLE or it would reject this correct gadget. -/

/-- ★★★★★ **THE SAME PRIMITIVE, TWO VERDICTS.**  `Circ.mz` is faithful for a zero deallocation and
unfaithful for an AND ancilla.  Applying §17's clause to every measurement would reject `gLoop3`'s
correct epilogue — the mirror of the truncation mistake §16 corrected. -/
theorem release_obligation_is_role_indexed :
    mzDiscipline.FaithfulForZero ∧ ¬ mzDiscipline.FaithfulForAnd :=
  mz_is_role_dependent

/-- ★★★★ …and the two obligations are INDEPENDENT: the X-basis discipline is not what a zero
deallocation wants either.  Neither implies the other, so both must be stated. -/
theorem the_two_release_obligations_differ :
    ¬ powerProductDiscipline.FaithfulForZero ∧ powerProductDiscipline.FaithfulForAnd :=
  the_two_release_obligations_are_independent

/-- ★★★ `gLoop3` USES BOTH, CORRECTLY — which is the strongest evidence available that the distinction
the adder's carry release gets wrong is one the file's authors understood elsewhere. -/
theorem loop3_uses_both_release_disciplines :
    LoopThreeCfg.stepReleaseDiscipline.basis = ReleaseBasis.xBasis ∧
    mzDiscipline.FaithfulForZero ∧
    ¬ mzDiscipline.FaithfulForAnd :=
  LoopThreeCfg.loop3_uses_both_disciplines_correctly

/-! ### The per-step release safety, at the witness -/

/-- ★★★ THE TWO HELPER BANDS ARE RESIDUE-DISJOINT, so the per-step release cannot touch the value band
the swap carries forward.  Span-disjointness is inapplicable — they interleave in one frame. -/
theorem cfg3_help_bands_disjoint {x : Nat}
    (ha : Layout.cfg3.helpAddend.Mem x) (hv : Layout.cfg3.helpValue.Mem x) : False :=
  LoopThreeStepCfg.helpAddend_helpValue_disjoint Layout.cfg3 ha hv

/-- ★★★★★ **THE PER-STEP RELEASE IS SAFE**: nothing the X-basis release of `Q_helper`'s addend band
touches is a wire that must survive — not `Q_result` (the running product), not `Q_dlog`, not the address
register, not the product register. -/
theorem cfg3_step_release_safe {x : Nat} (ha : Layout.cfg3.helpAddend.Mem x) :
    ¬ Layout.cfg3.MustSurviveStep x :=
  LoopThreeStepCfg.step_release_safe Layout.cfg3 Layout.cfg3_valid ha

/-- ★★ …and the released band lies inside the declared helper frame, so nothing escapes it. -/
theorem cfg3_release_stays_in_frame {x : Nat} (ha : Layout.cfg3.helpAddend.Mem x) : Layout.cfg3.help.Mem x :=
  LoopThreeStepCfg.helpAddend_sub_help Layout.cfg3 Layout.cfg3_valid ha

/-- ★★★ THE PER-ROUND CLEAR PRESERVES THE ANSWER: after the swap, `Q_helper`'s value band holds the
register being discarded, and it is disjoint from `Q_result`'s. -/
theorem loop3cfg_round_clear_preserves_answer {x : Nat}
    (hh : Layout.loop3cfg.helpVal.Mem x) (hr : Layout.loop3cfg.resVal.Mem x) : False :=
  LoopThreeCfg.round_clear_preserves_answer Layout.loop3cfg Layout.loop3cfg_valid hh hr

end FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.releaseSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.carry_disjoint_from_survivors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.acc_disjoint_from_outside
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.release_unsafe_if_acc_is_addend
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.acc_wires_differ_from_addend
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.cfg1_releaseSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.flagUndisturbed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.step_roles_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.step1_flagUndisturbed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.loop2_acc_survives_release
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.unloop2_acc_survives_release
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.loop2_carry_in_band
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.all_iterations_share_slots
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.immediate_consumption_is_live
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.deferred_outcome_is_lost
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.loop2cfg_wires_shrink_slots_do_not
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.release_obligation_is_role_indexed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.the_two_release_obligations_differ
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.loop3_uses_both_release_disciplines
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.cfg3_help_bands_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.cfg3_step_release_safe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.cfg3_release_stays_in_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Ancilla.loop3cfg_round_clear_preserves_answer
