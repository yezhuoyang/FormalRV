/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Layout
  ──────────────────────────────────────────────────────
  ★ TIER 2 — WELL-TYPEDNESS and WIRING for `gLoop1`, the first theorems the Gidney-2025
  parametric program has ever had.

  `Shor/Program/Gidney2025Direct.lean` carries **0 theorems and 0 lemmas** — its own header says so
  — and its sixteen gadgets have zero adapter theorems between them.  This module discharges the
  two easiest genuine obligations, in `Contract` vocabulary, on the INSTANTIATED term:

    * `LayoutSafe` at `CircIR.typedWithin`  — every wire index is inside the declared footprint;
    * `LayoutSafe` at `ConfinedToLayout`     — every wire is inside the declared BAND (also pins
      the lower end, so a gadget writing below its own registers is caught);
    * `SpaceBound`                            — the gadget fits in the declared number of wires.

  ## ★★★ THIS MODULE IMPORTS NO IR — and that is the result, not a shortcut

  `Circ.wires` swallows `Circ.call` (`GateLang.lean:705`, catch-all `| _ => []`) and every direct
  gadget is built from calls, so "which wires does the term mention" is the WRONG question: the
  answer is `[]` for any layout.  The right question is whether every ADDRESS the gadget hands a
  callee lies in the declared register — a statement about the LAYOUT.

  ⇒ TIER 2's whole wiring column is therefore provably independent of the IR: this file's import
  closure is `Spec.lean` alone (811 jobs, Mathlib order + linarith).  `scripts/check_layering.py`
  enforced it: the first draft put the obligations in the `Circ`-importing module and the checker
  flagged the R10 upward edge.  The linter was right and the design is better for it.

  ## ★ Old note, kept because the measurement matters

  `Circ.wires` swallows `Circ.call` (`GateLang.lean:705`, catch-all `| _ => []`), and every direct
  gadget is built from calls.  So a wiring theorem about an UN-instantiated body is a theorem about
  the empty wire list.  Each result below is therefore accompanied by `noResidualCall`, and §3 adds
  a NEGATIVE CONTROL: a footprint one wire too small is REFUTED, so the positive results are not
  passing because the wire list is empty.

  That pairing is the whole methodological content of this file, and it is what `Certified.lean`
  will require before bundling anything.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Spec
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Layout

open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. A concrete, VALID, non-degenerate layout

Small enough that the instantiated term is a kernel-checkable object, and non-degenerate in the
sense `Spec.Valid` demands: a positive window width and a positive window count, so no statement
below can be satisfied by an empty program. -/

/-- One 1-bit exponent window; address, product and dlog bands stacked above it, pairwise
disjoint. -/
def cfg1 : LoopOneCfg :=
  { numWin := 1, winW := 1
    exp  := SReg.flat 0 1          -- 1 exponent wire  [0,1)
    addr := SReg.flat 1 1          -- 1 address wire   [1,2)
    pp   := SReg.flat 2 2          -- 2^winW = 2 product wires [2,4)
    load := ⟨4, 2, 3⟩              -- ★ STRIDE 3: wires 4 and 7, span [4,8)
    tOff := 0
    tableLen := 2 }

/-- **The layout is VALID** — decidable, so this is the spec checking itself. -/
theorem cfg1_valid : cfg1.Valid := by decide

/-- ★ …and NON-DEGENERATE: the exponent register genuinely has wires. -/
theorem cfg1_exp_nonempty : 0 < cfg1.exp.count := LoopOneCfg.exp_nonempty cfg1 cfg1_valid

/-- ★★ THE ACCUMULATOR REALLY IS INTERLEAVED: its two wires are `4` and `7`, not `4` and `5`.
This is the consolidated spec's omission (1), made concrete — under the first draft's contiguous
model `dlog` would have been `{4,5}` and every disjointness fact about it would have been wrong. -/
theorem cfg1_addend_wires : cfg1.load.wire 0 = 4 ∧ cfg1.load.wire 1 = 7 := by decide

/-- …so its SPAN is 4 wires, not 2. -/
theorem cfg1_addend_span : cfg1.load.span = 4 := by decide

/-- The declared footprint of `cfg1`. -/
theorem cfg1_footprint : cfg1.footprint = 10 := by decide

/-! ### ★★ A SECOND, NON-DEGENERATE WITNESS

`cfg1` sits at `winW = 1`, where the lookup is FREE (`Cost.lookupToff 1 = 0`) — so it exercises no
lookup cost and, as it turned out, satisfied the UNDERSTATED footprint too.  Writing this second
configuration is what found the eighth spec bug (`Spec.band_hi_ge_load_hi`'s docstring).

`cfg2`: two 3-bit windows, so the lookup costs `2^3 − 3 − 1 = 4` Toffoli per window. -/

/-- Two 3-bit exponent windows; an 8-wire product register (one per table row); a 3-wire accumulator
band of `3·3 = 9` wires. -/
def cfg2 : LoopOneCfg :=
  { numWin := 2, winW := 3
    exp  := SReg.flat 0 6          -- numWin*winW = 6 wires  [0,6)
    addr := SReg.flat 6 3          -- one window             [6,9)
    pp   := SReg.flat 9 8          -- 2^3 = 8 rows           [9,17)
    load := ⟨17, 3, 3⟩             -- addend wires 17,20,23; band [17,26)
    tOff := 0
    tableLen := 16 }               -- numWin * 2^winW = 16 rows

theorem cfg2_valid : cfg2.Valid := by decide

/-- ★ Its footprint is the BAND top, `26` — under the pre-fix `hi` it would have been `24`, excluding
the last accumulator and carry wires. -/
theorem cfg2_footprint : cfg2.footprint = 26 := by decide

/-- ★★ AND IT EXERCISES THE LOOKUP: `winW = 3 ≥ 2`, so the Toffoli count is genuinely positive and
the `winW = 1` degeneracy is not what the certification rests on. -/
theorem cfg2_winW_ge_two : 2 ≤ cfg2.winW := by decide

/-- ★ `cfg1`'s accumulator has `D = 2`, exactly the minimum the adder's hardcoded wires need — so the
twelfth-bug bound is exercised at its boundary by an existing witness, not only by a control. -/
theorem cfg1_load_at_minimum : cfg1.load.count = 2 := by decide

/-! ## §2. ★★★ THE THREE TIER-2 OBLIGATIONS, ∀ LAYOUT

Proved for EVERY valid layout, not just at `cfg1` — `cfg1` exists only to witness that `Valid` is
inhabited (§1) and to drive the negative control (§3).  Nothing below evaluates a circuit; every
step is a TIER-0 fact.  That is what "spec-driven" buys: the wiring column never touches the IR. -/

/-- **★★★ ADDRESSES IN LAYOUT.**  Every address `gLoop1` hands a callee, at every window, is a wire
of the register the layout declares for it. -/
theorem addressesInLayout (c : LoopOneCfg) (h : c.Valid) : c.AddressesInLayout := by
  intro j hj
  refine ⟨fun x hx => LoopOneCfg.window_in_exp c h j hj hx, ?_,
    SReg.base_mem_of_pos (LoopOneCfg.addr_nonempty c h),
    fun S hS => LoopOneCfg.product_wire_in_pp c h S hS,
    fun i hi' => LoopOneCfg.load_wire c h i hi'⟩
  -- the window base is the exponent register's `j*winW`-th wire
  refine ⟨j * c.winW, ?_, rfl⟩
  have hle : (j + 1) * c.winW ≤ c.numWin * c.winW :=
    Nat.mul_le_mul_right _ (by omega)
  have hsm : (j + 1) * c.winW = j * c.winW + c.winW := Nat.succ_mul _ _
  have := LoopOneCfg.exp_cap h
  have := LoopOneCfg.winW_pos h
  omega

/-- **★★ ADDRESSES BELOW THE FOOTPRINT.**  `SpaceBound`'s content at this tier: nothing the gadget
addresses escapes the declared width. -/
theorem addressesBelowFootprint (c : LoopOneCfg) (h : c.Valid) : c.AddressesBelowFootprint := by
  intro j hj
  obtain ⟨_, hbase, ha, hp, hd⟩ := addressesInLayout c h j hj
  exact ⟨LoopOneCfg.mem_lt_hi c (Or.inl hbase),
         LoopOneCfg.mem_lt_hi c (Or.inr (Or.inl ha)),
         fun S hS => LoopOneCfg.mem_lt_hi c (Or.inr (Or.inr (Or.inl (hp S hS)))),
         -- ★ the addend case goes through the BAND, so the footprint covers the carry workspace too
         fun i hi' => LoopOneCfg.mem_lt_hi c
           (Or.inr (Or.inr (Or.inr (LoopOneCfg.addend_sub_band c h (hd i hi')))))⟩

/-- **★★ ROWS IN TABLE** — the obligation the consolidated spec added (omission (3)). -/
theorem rowsInTable (c : LoopOneCfg) (h : c.Valid) : c.RowsInTable :=
  fun j hj S hS => LoopOneCfg.row_in_table c h j S hj hS

/-- **★★★ NO ALIASING.**  The address register never overlaps the window being copied out of the
exponent register — so `cxCascade` is a genuine COPY, not a self-write.  This is the first
obligation here that a plausible-looking layout could FAIL, which is what makes it worth proving. -/
theorem noAliasing (c : LoopOneCfg) (h : c.Valid) : c.NoAliasing := by
  intro j hj x hexp haddr
  exact LoopOneCfg.addr_disj_window c h j hj hexp haddr

/-! ## §3. ★ NEGATIVE CONTROLS

An obligation that cannot fail is worth nothing.  §3 exhibits layouts that VIOLATE each of the two
non-trivial obligations, so §2 is on the record as having content. -/

/-- A layout with the address register OVERLAPPING the exponent register.  It is exactly `cfg1`
with `addr` moved onto the exponent band. -/
def cfgAlias : LoopOneCfg :=
  { numWin := 1, winW := 1, exp := SReg.flat 0 1, addr := SReg.flat 0 1
    pp := SReg.flat 2 2, load := ⟨4, 2, 3⟩, tOff := 0, tableLen := 2 }

/-- ★ It is REJECTED by the spec — the disjointness clause catches it. -/
theorem cfgAlias_not_valid : ¬ cfgAlias.Valid := by decide

/-- ★★ …and the aliasing is REAL, not merely unproven: wire `0` is in both the window and the
address register.  So `NoAliasing` genuinely fails for this layout, and §2's proof of it had to use
disjointness rather than being true for free. -/
theorem cfgAlias_really_aliases :
    ¬ cfgAlias.NoAliasing := by
  intro hno
  -- wire `0` is the window's 0th wire AND the address register's 0th wire
  exact hno 0 (by decide) 0
    (SReg.wire_mem (cfgAlias.exp.window cfgAlias.winW 0) 0 (by decide))
    (SReg.wire_mem cfgAlias.addr 0 (by decide))

/-- A layout whose lookup-product register is EMPTY — the degeneracy the spec grew a clause for
when TIER 2 demanded it (`Spec.Valid`, the `0 < pp.width` conjunct). -/
def cfgEmptyPP : LoopOneCfg :=
  { numWin := 1, winW := 1, exp := SReg.flat 0 1, addr := SReg.flat 1 1
    pp := SReg.flat 2 1, load := ⟨4, 2, 3⟩, tOff := 0, tableLen := 2 }

/-- ★ Rejected by the spec, as it must be: an empty product register would make every wiring
obligation about it vacuously true. -/
theorem cfgEmptyPP_not_valid : ¬ cfgEmptyPP.Valid := by decide

/-- ★★ A layout whose ACCUMULATOR IS MODELLED CONTIGUOUSLY (stride 1) — the first draft's model.
It is REJECTED, so the stride-3 clause is load-bearing and not decoration. -/
def cfgFlatDlog : LoopOneCfg :=
  { numWin := 1, winW := 1, exp := SReg.flat 0 1, addr := SReg.flat 1 1
    pp := SReg.flat 2 2, load := SReg.flat 4 2, tOff := 0, tableLen := 2 }

theorem cfgFlatDlog_not_valid : ¬ cfgFlatDlog.Valid := by decide

/-- ★★ A layout whose TABLE IS TOO SHORT for the rows the loop reads — omission (3)'s control. -/
def cfgShortTable : LoopOneCfg :=
  { numWin := 1, winW := 1, exp := SReg.flat 0 1, addr := SReg.flat 1 1
    pp := SReg.flat 2 2, load := ⟨4, 2, 3⟩, tOff := 0, tableLen := 1 }

theorem cfgShortTable_not_valid : ¬ cfgShortTable.Valid := by decide

/-! ## §4. The obligations hold at the concrete layout

Instances of §2, so `cfg1` is a genuine inhabitant of all three obligations at once — the local
analogue of a joint witness. -/

theorem cfg1_addressesInLayout : cfg1.AddressesInLayout := addressesInLayout cfg1 cfg1_valid

theorem cfg1_addressesBelowFootprint : cfg1.AddressesBelowFootprint :=
  addressesBelowFootprint cfg1 cfg1_valid

theorem cfg1_noAliasing : cfg1.NoAliasing := noAliasing cfg1 cfg1_valid

theorem cfg1_rowsInTable : cfg1.RowsInTable := rowsInTable cfg1 cfg1_valid

/-! ### The same four obligations at the NON-DEGENERATE witness -/

theorem cfg2_addressesInLayout : cfg2.AddressesInLayout := addressesInLayout cfg2 cfg2_valid
theorem cfg2_addressesBelowFootprint : cfg2.AddressesBelowFootprint :=
  addressesBelowFootprint cfg2 cfg2_valid
theorem cfg2_noAliasing : cfg2.NoAliasing := noAliasing cfg2 cfg2_valid
theorem cfg2_rowsInTable : cfg2.RowsInTable := rowsInTable cfg2 cfg2_valid

/-! ## §5. ★★★ `gLoop2Step` — the long-division step

Second gadget.  The register algebra (`SReg`, residue disjointness, band containment) is REUSED
unchanged from `gLoop1`; only the layout record and the obligations are new — which is what the
TIER-0 split was for. -/

/-- **★★★ THE FLAG IS READ-ONLY FOR THE ADD-BACK**, at every valid step.  The gated add-back reads
`valAt 0 n` as its control and writes only addend slots below bit `n`.  If its write set reached the
flag the gate would consume its own control — so this is the obligation the step's correctness rests
on, and it holds by RESIDUE (flag at `base+1 (mod 3)`, addend wires at `base (mod 3)`). -/
theorem flagReadOnly (c : LoopTwoStepCfg) : c.FlagReadOnly :=
  LoopTwoStepCfg.flag_not_addAddend c

/-- **★★ THE TWO WIDTHS NEST** — the add-back writes a subset of what the subtract writes. -/
theorem widthsNest (c : LoopTwoStepCfg) : c.WidthsNest :=
  fun _ hm => LoopTwoStepCfg.addAddend_sub_subAddend c hm

/-- **★★ THE FLAG IS PRODUCED BY THE SUBTRACT** — it is inside the subtract's `3(n+1)`-wire band. -/
theorem flagInSubBand (c : LoopTwoStepCfg) : c.FlagInSubBand :=
  LoopTwoStepCfg.flag_mem_subBand c

/-! ### A concrete step, and the numbers

⚠⚠ CORRECTED 2026-07-29 — THIS WITNESS WAS IN A BROKEN REGIME, and six `#verify_clean` gates carried
it there.  It was `modulus = 5` at `cl = 2`, giving threshold `5·2^2 = 20`.  That satisfied the old
clause (`20 ≤ 2^5 = 32`) but NOT `20 < 2^4 = 16` — so `gUnloop2Step`'s gated add-back constant
`2^n − threshold` truncated to `0` in `Nat` and the inverse step was the IDENTITY.  See
`Spec.LoopTwoStepCfg.old_witness_degenerates`, which certifies the degeneracy at the old numbers, and
`stepThresholdTooBig` below, which keeps them as a NEGATIVE control.

`n = 4`, `cl = 2`, `modulus = 3`: threshold `= 3·2^(4−2) = 12 < 16 = 2^4`, so both step constants are
non-degenerate and `modulus < 2^cl` holds (`3 < 4`). -/

def step1 : LoopTwoStepCfg := { n := 4, cl := 2, modulus := 3, base := 0 }

theorem step1_valid : step1.Valid := by decide

/-- ★ The flag is wire `13 = 3·4 + 1` — the accumulator slot at bit 4, NOT an addend slot. -/
theorem step1_flag : step1.flag = 13 := by decide

/-- ★★ The two widths really differ: the subtract spans 5 bits (`[0,15)` of wires), the add-back 4
(`[0,12)`), so the flag at 13 is inside the former and outside the latter's write set. -/
theorem step1_widths :
    step1.subAddend.count = 5 ∧ step1.addAddend.count = 4 ∧ step1.subBand.count = 15 := by decide

theorem step1_flagReadOnly : step1.FlagReadOnly := flagReadOnly step1
theorem step1_widthsNest : step1.WidthsNest := widthsNest step1
theorem step1_flagInSubBand : step1.FlagInSubBand := flagInSubBand step1

/-! ### ★ NEGATIVE CONTROLS -/

/-- ⚠⚠ CORRECTED 2026-07-29 — THIS WAS A WRONG CONTROL, and the error is instructive.

`{n := 4, cl := 4}` was presented here as a degenerate non-step, "the loop's exit condition".  **It is
a step both loops really run**: `gUnloop2` passes `n := cl + t` from `t = 0`
(`Gidney2025Direct.lean:866-868`) so its FIRST step has `n = cl`, and `gLoop2` passes
`n := (D-1) - t` (`:832-834`) so its LAST does.  At `n = cl` the threshold is `modulus·2^0 = modulus`.

So it is a POSITIVE witness, and the old `stepDegenerate_not_valid` was refuting a legitimate
configuration — a control that "passed" only because the spec was wrong.  Kept, renamed, and turned
the right way round. -/
def stepAtFloor : LoopTwoStepCfg := { n := 4, cl := 4, modulus := 5, base := 0 }

theorem stepAtFloor_valid : stepAtFloor.Valid := by decide

theorem stepAtFloor_certifiable : stepAtFloor.FlagReadOnly := flagReadOnly stepAtFloor

/-- ★ A GENUINE control instead: `cl > n` is impossible — no loop iteration produces it, and the
shift `n − cl` would truncate to `0`, making the threshold `modulus` at the wrong width. -/
def stepBelowFloor : LoopTwoStepCfg := { n := 2, cl := 5, modulus := 3, base := 0 }

theorem stepBelowFloor_not_valid : ¬ stepBelowFloor.Valid := by decide

/-- ★★★★★ THE TWELFTH-BUG CONTROL.  A one-bit add-back is REJECTED, because `gidneyAddNoCarry 1`
writes relative wires 3 and 4 while its band is only `3·1 = 3` wires — it scribbles off the end of its
own register.  The write comes from the UNCONDITIONAL `gidneyMeasFirstRev`
(`Gidney2025Vocab.lean:71`), whose body `CX 2 4 ⨾ CX 2 3 ⨾ mz 2` (`GidneyPrograms.lean:119-120`) has
no width parameter at all.

⚠ AND THE PROGRAM REACHES THIS CONFIGURATION.  `gLoop2` runs a final step at `n = cl`
(`Gidney2025Direct.lean:832-834`), so at `cl = 1` it emits exactly this step.  The spec refuses it and
is right to; that means the transcription has a small-`n` gap, which the repo's own reference adder
does NOT (`MeasuredAdderDef.lean:138-141` branches `0 => I`, `1 => First`). -/
def stepTooNarrow : LoopTwoStepCfg := { n := 1, cl := 1, modulus := 1, base := 0 }

theorem stepTooNarrow_not_valid : ¬ stepTooNarrow.Valid := by decide

/-- ★★ …and the escape is arithmetic, not a matter of taste: at `n = 1` the band is `[0,3)` and the
adder's hardcoded targets include `3` and `4`. -/
theorem narrow_adder_escapes_band : 3 * 1 = 3 ∧ ¬ (3 < 3 * 1) ∧ ¬ (4 < 3 * 1) := by decide

/-- ★ At `n = 2` the band is `[0,6)` and the same wires are contained — so the bound `2 ≤ n` is TIGHT,
not conservative. -/
theorem width_two_contains_adder : 3 < 3 * 2 ∧ 4 < 3 * 2 := by decide

/-- ★★ A step whose MODULUS DOES NOT FIT ITS OWN `cl`: `cl = 0` claims a zero-bit modulus while
`modulus = 9`.  REJECTED.  ⚠ RE-DOCUMENTED 2026-07-29: this used to be described as a threshold
overflowing the SUBTRACT's width (`9·2^4 = 144 > 32 = 2^5`), which was the old clause 2.  Under the
thirteenth-bug clause `modulus < 2^cl` it is rejected earlier and for a better reason — and `cl = 0` is
now unreachable outright, since `modulus < 2^0 = 1` contradicts `0 < modulus`.  The consequence it was
written to demonstrate is unchanged and still recorded below: the subtracted constant truncates to
`0` in `Nat` and the step silently subtracts nothing. -/
def stepOverflow : LoopTwoStepCfg := { n := 4, cl := 0, modulus := 9, base := 0 }

theorem stepOverflow_not_valid : ¬ stepOverflow.Valid := by decide

/-- ★★ …and the truncation is REAL, not hypothetical: at those parameters the subtracted constant
computes to `0`, so the gadget would be a no-op that still type-checks. -/
theorem stepOverflow_threshold_truncates :
    2 ^ (stepOverflow.n + 1) - stepOverflow.modulus * 2 ^ (stepOverflow.n - stepOverflow.cl) = 0 := by
  decide

/-! ## §6. ★★★ THE EXTENDED ALGEBRA, exercised

`Spec.lean` §5-§9 added the five notions the wide survey showed `SReg` lacks.  A definition nothing
uses is a definition nobody has checked, so each is exercised here — the ones that MATTER being the
slot-collision hazard and the phase-gradient direction. -/

/-- ★★★ THE SLOT HAZARD, CONCRETELY.  Two measured adders embedded at wire offsets `0` and `100` —
a hundred wires apart — write the SAME classical slots, because `Circ.embed` does not shift slots
(`GateLang.lean:883-886`).  Their slot registers are literally equal, so they collide. -/
theorem embedded_adders_collide_on_slots :
    (SlotReg.mk 0 3 3).Collides (SlotReg.mk 0 3 3) :=
  SlotReg.collides_of_same_base _ _ rfl (by decide) (by decide)

/-- ★★ …and the wires DO NOT collide, which is the whole point: a wiring argument would conclude
"independent" and be wrong about the classical side. -/
theorem embedded_adders_wires_disjoint :
    (SReg.mk 0 3 3).Disj (SReg.mk 100 3 3) := by decide

/-- ★★★ A DESCENDING PHASE GRADIENT over 4 wires, and its endpoints. -/
def grad4 : PhaseReg := ⟨SReg.flat 0 4, fun i => 4 - i - 1⟩

theorem grad4_isDescending : grad4.IsDescendingGradient 4 := by
  refine ⟨rfl, fun i _ => rfl⟩

theorem grad4_endpoints : grad4.angleIdx 3 = 0 ∧ grad4.angleIdx 0 = 3 :=
  PhaseReg.descending_endpoints grad4 4 grad4_isDescending (by decide)

/-- ★★ …and the REVERSED ladder is refuted at the same width — the defect `rzSites` could not see. -/
theorem grad4_ascending_refuted :
    ¬ (PhaseReg.mk (SReg.flat 0 4) (fun i => i + 1)).IsDescendingGradient 4 :=
  PhaseReg.ascending_not_descending 4 (by decide)

/-- ★★ `gLoop2`'s DESCENDING register family is co-nested; `gUnloop2`'s ASCENDING one is nested. -/
theorem loop2_family_coNested (base D : Nat) :
    RegFamily.CoNested (fun t => ⟨base, D - t, 3⟩) :=
  coNested_of_descending_count base 3 (fun t => D - t)
    (fun i => by show D - (i + 1) ≤ D - i; omega)

theorem unloop2_family_nested (base cl : Nat) :
    RegFamily.Nested (fun t => ⟨base, cl + t, 3⟩) :=
  nested_of_ascending_count base 3 (fun t => cl + t)
    (fun i => by show cl + i ≤ cl + (i + 1); omega)

/-- ★★ A TABLE-CONTENT write set: a constant with no bits set writes NOTHING — a value degeneracy
that type-checks, the same class as the truncating threshold. -/
theorem empty_constant_writes_nothing (r : SReg) (w : Nat) : ¬ r.filtered (fun _ => false) w :=
  SReg.filtered_empty r

/-- ★ An UNEQUAL split covers its parent, both halves. -/
theorem split_covers (r : SReg) (k w : Nat) :
    ((r.take k).Mem w → r.Mem w) ∧ ((r.drop k).Mem w → r.Mem w) :=
  ⟨SReg.take_sub r k, SReg.drop_sub r k⟩

/-! ## §7. ★★★★★ THE CONTROL AUDIT — every refutation is ATTRIBUTABLE TO ONE CLAUSE

Two of this development's twelve defects were WRONG NEGATIVE CONTROLS — bug 10 (`stepDegenerate`,
refuting a step both loops really run) and bug 11 (`ascending_not_descending`, false at `g = 2`).  That
is the most dangerous class of error in this repo, because **a wrong negative control reads as a
passing gate**: it looks like evidence and is not.  It is also the class `#verify_clean` is blindest
to — a control that refutes the wrong thing is axiom-clean, non-vacuous, and worthless.

Both bugs had one root cause: nobody checked WHICH clause the control actually breaks.  A layout that
fails `Valid` for an UNINTENDED reason "passes" its refutation while testing nothing about the clause
it was written for — and if the intended clause is later deleted, the control keeps passing.  That is
precisely what happened with bug 10: `stepDegenerate_not_valid` was green because of a `cl < n` clause
that should never have existed, and its greenness is what kept the wrong clause alive.

★ So each control below now carries its full CLAUSE VECTOR (`Spec.clauseVec`, tied to `Valid` by
`Spec.valid_iff_clauseVec`).  The vector says two things at once, decidably:

  * exactly WHICH clause fails — the `false` entry's position; and
  * that every OTHER clause HOLDS — so the refutation cannot be an accident of an unrelated failure.

The vector is not a restatement of the control's own definition, which is the trap recorded in
`guard-oracle-must-not-restate-input`: it is computed from `Valid`'s clauses, and `valid_iff_clauseVec`
is what forbids it from drifting away from them. -/

/-- ★★★ `cfgAlias` breaks clause **11** (`exp.Disj addr`) and NOTHING ELSE.  Its strides, capacities,
table coverage and the other five disjointness clauses all hold — so `cfgAlias_really_aliases` is
about aliasing and not about some incidental defect. -/
theorem cfgAlias_clauses :
    cfgAlias.clauseVec =
      [true, true, true, true, true, true, true, true, true, true, true,
       false, true, true, true, true, true] := by decide

/-- ★★ `cfgEmptyPP` breaks clause **8** (`2 ^ winW ≤ pp.count`) and nothing else.  In particular its
product register is still SPAN-DISJOINT from everything, so the refutation is about capacity. -/
theorem cfgEmptyPP_clauses :
    cfgEmptyPP.clauseVec =
      [true, true, true, true, true, true, true, true, false, true, true,
       true, true, true, true, true, true] := by decide

/-- ★★★ `cfgFlatDlog` breaks clause **5** (`load.stride = 3`) and nothing else — the stride-3 finding,
isolated.  This is the one that most needed checking: a contiguous accumulator occupies DIFFERENT
wires, so it would have been easy for the refutation to come from a disjointness clause instead, and
the control would then have said nothing about interleaving at all.  Every disjointness entry is
`true`. -/
theorem cfgFlatDlog_clauses :
    cfgFlatDlog.clauseVec =
      [true, true, true, true, true, false, true, true, true, true, true,
       true, true, true, true, true, true] := by decide

/-- ★★ `cfgShortTable` breaks clause **10** (table coverage) and nothing else. -/
theorem cfgShortTable_clauses :
    cfgShortTable.clauseVec =
      [true, true, true, true, true, true, true, true, true, true, false,
       true, true, true, true, true, true] := by decide

/-- ★★ `stepBelowFloor` breaks clause **0** (`cl ≤ n`) and nothing else.  Note clause 2 HOLDS: at
`cl > n` the shift `n − cl` truncates to `0`, so the threshold check passes — which is exactly why
`cl ≤ n` has to be stated separately and cannot be inferred from the arithmetic. -/
theorem stepBelowFloor_clauses :
    stepBelowFloor.clauseVec = [false, true, true, true] := by decide

/-- ★★★★★ `stepTooNarrow` breaks clause **3** (`2 ≤ n`) and nothing else — the twelfth bug, isolated.
Its `cl ≤ n`, positive modulus and threshold fit all hold, so the refutation is attributable to the
adder's hardcoded wires 3 and 4 and to nothing else. -/
theorem stepTooNarrow_clauses :
    stepTooNarrow.clauseVec = [true, true, true, false] := by decide

/-- ★★ `stepOverflow` breaks clause **2** (the threshold fit) and nothing else. -/
theorem stepOverflow_clauses :
    stepOverflow.clauseVec = [true, true, false, true] := by decide

/-! ### ★★★ The audit's two summary claims -/

/-- ★★★★★ **EVERY CONTROL IN THIS FILE BREAKS EXACTLY ONE CLAUSE.**  The audit in one decidable
statement: no control is refuted for two reasons at once (which would leave it ambiguous which clause
it tests), and none for zero (which is bug 10). -/
theorem every_control_breaks_exactly_one_clause :
    cfgAlias.clauseVec.count false = 1 ∧
    cfgEmptyPP.clauseVec.count false = 1 ∧
    cfgFlatDlog.clauseVec.count false = 1 ∧
    cfgShortTable.clauseVec.count false = 1 ∧
    stepBelowFloor.clauseVec.count false = 1 ∧
    stepTooNarrow.clauseVec.count false = 1 ∧
    stepOverflow.clauseVec.count false = 1 := by decide

/-- ★★★★★ **AND THE CONTROLS BREAK SEVEN DISTINCT CLAUSES.**  Without this, four controls could all be
isolating the same clause while appearing to cover four — the coverage analogue of bug 10.  The
`LoopOneCfg` controls hit clauses 5, 8, 10, 11; the `LoopTwoStepCfg` controls hit 0, 2, 3 — which is
ALL THREE non-trivial clauses of the step spec plus its non-degeneracy bound. -/
theorem controls_hit_distinct_clauses :
    (cfgAlias.clauseVec.findIdx (· == false) = 11 ∧
     cfgEmptyPP.clauseVec.findIdx (· == false) = 8 ∧
     cfgFlatDlog.clauseVec.findIdx (· == false) = 5 ∧
     cfgShortTable.clauseVec.findIdx (· == false) = 10) ∧
    (stepBelowFloor.clauseVec.findIdx (· == false) = 0 ∧
     stepOverflow.clauseVec.findIdx (· == false) = 2 ∧
     stepTooNarrow.clauseVec.findIdx (· == false) = 3) := by decide

/-! ### ★★★ THE CANARY — the positive witnesses, and the clause that must never come back

`stepAtFloor` is the configuration bug 10 wrongly refuted.  It satisfies EVERY clause.  If a future
edit reintroduces a `cl < n`-style clause, THIS goes red — which is the guard that was missing when
the wrong control was written.  Stated as a clause vector rather than as `Valid` so that the failure
message names the clause. -/

theorem stepAtFloor_clauses_all_true :
    stepAtFloor.clauseVec = [true, true, true, true] := by decide

theorem step1_clauses_all_true :
    step1.clauseVec = [true, true, true, true] := by decide

/-- ★★ …and the same for the two `gLoop1` witnesses: `cfg1` and `cfg2` break nothing.  `cfg2` is the
one that matters, being the non-degenerate witness (`winW = 3`, so the lookup genuinely costs). -/
theorem cfg1_clauses_all_true : cfg1.clauseVec.count false = 0 := by decide

theorem cfg2_clauses_all_true : cfg2.clauseVec.count false = 0 := by decide

/-- ★★★ AND THE VECTORS REALLY DO DECIDE `Valid` — the refutations re-derived through the bridge
rather than by an independent `decide`.  This is what welds the audit to the spec: if a clause vector
above were wrong about which entry is `false`, these would not typecheck. -/
theorem cfgAlias_not_valid_via_clauses : ¬ cfgAlias.Valid :=
  LoopOneCfg.not_valid_of_false_mem cfgAlias (by decide)

theorem cfgFlatDlog_not_valid_via_clauses : ¬ cfgFlatDlog.Valid :=
  LoopOneCfg.not_valid_of_false_mem cfgFlatDlog (by decide)

theorem stepTooNarrow_not_valid_via_clauses : ¬ stepTooNarrow.Valid :=
  LoopTwoStepCfg.not_valid_of_false_mem stepTooNarrow (by decide)

/-! ## §8. ★★★★★ THE THIRTEENTH-BUG CONTROL — a degenerate INVERSE that the old spec accepted

`stepOverflow` (§5) catches a threshold too large for the SUBTRACT's width.  This one catches a
threshold too large for the ADD-BACK's width — one bit narrower, and invisible to the old clause.

⚠ These are the numbers `step1` used to carry as a POSITIVE witness. -/

/-- The old `step1`: `n = 4, cl = 2, modulus = 5` ⇒ threshold `20`, which is `≤ 2^5` but `> 2^4`. -/
def stepThresholdTooBig : LoopTwoStepCfg := { n := 4, cl := 2, modulus := 5, base := 0 }

theorem stepThresholdTooBig_not_valid : ¬ stepThresholdTooBig.Valid := by decide

/-- ★★★★★ AND THE CONSEQUENCE IS A SILENT IDENTITY.  `gUnloop2Step`'s gated add-back constant is
`2^n − threshold`, which at these parameters TRUNCATES TO `0` in `Nat` — so the inverse step adds
NOTHING where the forward step added `12`… but `20`, at width `4`, is itself truncated to `4`.  Both
halves are wrong, and every wiring and cost obligation stayed green throughout. -/
theorem stepThresholdTooBig_inverse_is_identity :
    stepThresholdTooBig.unAddBackConst = 0 ∧ stepThresholdTooBig.addBackConst = 20 := by decide

/-- ★★ …whereas at the REPAIRED witness both constants are non-degenerate and sum to `2^n`. -/
theorem step1_constants_invert :
    step1.addBackConst = 12 ∧ step1.unAddBackConst = 4 ∧
    step1.addBackConst + step1.unAddBackConst = 2 ^ step1.n := by decide

/-- ★★ …and the width-`n+1` pair inverts too: `subConst = 2^5 − 12 = 20`, `unSubConst = 12`. -/
theorem step1_wide_constants_invert :
    step1.subConst = 20 ∧ step1.unSubConst = 12 ∧
    step1.subConst + step1.unSubConst = 2 ^ (step1.n + 1) := by decide

/-- ★ It breaks clause **2** — the same clause as `stepOverflow`, but via a too-large modulus at a
SENSIBLE `cl` rather than a degenerate `cl = 0`.  Recorded explicitly so the two are not mistaken for
one control: they share a clause and exhibit different consequences. -/
theorem stepThresholdTooBig_clauses :
    stepThresholdTooBig.clauseVec = [true, true, false, true] := by decide

/-! ## §9. ★★★★★ GADGET 3 — `gLoop2` / `gUnloop2`

TIER 2 for the third gadget.  Everything here is `Spec.LoopTwoCfg` instantiated: the loop-level
obligations were proved ∀-config in TIER 0, so this section's job is to witness that `Valid` is
inhabited non-degenerately and that the refutations have content. -/

/-- A whole-loop configuration: `D = 8` accumulator bits compressed to `cl = 3`, modulus `5 < 2^3`.
Five iterations, widths `7,6,5,4,3` descending for `gLoop2` and `3,4,5,6,7` ascending for
`gUnloop2`. -/
def loop2cfg : LoopTwoCfg := { D := 8, cl := 3, modulus := 5, base := 0 }

theorem loop2cfg_valid : loop2cfg.Valid := by decide

/-- ★ Five iterations — non-degenerate, and enough that the reversal is not its own fixed point. -/
theorem loop2cfg_iters : loop2cfg.iters = 5 := by decide

/-- ★★ THE TWO SCHEDULES, CONCRETELY: `gLoop2` descends `7,6,5,4,3`; `gUnloop2` ascends `3,4,5,6,7`. -/
theorem loop2cfg_schedules :
    (List.range 5).map loop2cfg.loop2N = [7, 6, 5, 4, 3] ∧
    (List.range 5).map loop2cfg.unloop2N = [3, 4, 5, 6, 7] := by decide

/-- ★★★ …so one is the REVERSE of the other, as lists.  The `∀`-config pointwise statement is
`Spec.LoopTwoCfg.schedule_reversed`; this is the same fact in the form that shows there is no
off-by-one, which a pointwise claim alone can hide. -/
theorem loop2cfg_schedule_is_reverse :
    (List.range 5).map loop2cfg.unloop2N =
      ((List.range 5).map loop2cfg.loop2N).reverse := by decide

/-- ★★ Every width either loop visits is `≥ 2`, so the twelfth-bug bound is met at every iteration —
which at the loop level is just `2 ≤ cl`. -/
theorem loop2cfg_widths_wide_enough :
    ((List.range 5).map loop2cfg.loop2N).all (fun n => 2 ≤ n) = true := by decide

/-- ★★★ AND EVERY STEP OF BOTH LOOPS IS A VALID STEP — the instantiated form of
`loop2_step_valid` / `unloop2_step_valid`, checked by evaluation rather than by the ∀-proof, so the two
agree at a concrete config. -/
theorem loop2cfg_all_steps_valid :
    ((List.range 5).map (fun t => decide (loop2cfg.stepAt (loop2cfg.loop2N t)).Valid)).all id = true ∧
    ((List.range 5).map
      (fun t => decide (loop2cfg.stepAt (loop2cfg.unloop2N t)).Valid)).all id = true := by decide

/-- ★★★★★ THE INVERSION, AT EVERY ITERATION OF THE CONCRETE LOOP.  For each `t`, the mirror
iteration's constants are the two's complements of `t`'s at both widths, and none is `0`. -/
theorem loop2cfg_inverts_at_every_iteration :
    ((List.range 5).map (fun t =>
      let fwd := loop2cfg.stepAt (loop2cfg.loop2N t)
      let inv := loop2cfg.stepAt (loop2cfg.unloop2N (loop2cfg.iters - 1 - t))
      decide (inv.n = fwd.n ∧
              fwd.addBackConst + inv.unAddBackConst = 2 ^ fwd.n ∧
              fwd.subConst + inv.unSubConst = 2 ^ (fwd.n + 1) ∧
              0 < fwd.addBackConst ∧ 0 < inv.unAddBackConst))).all id = true := by decide

/-- ★★ …and the ∀-config theorem applies to it, so the two routes agree. -/
theorem loop2cfg_inverts_forall (t : Nat) (ht : t < loop2cfg.iters) :
    let n := loop2cfg.loop2N t
    let fwd := loop2cfg.stepAt n
    let inv := loop2cfg.stepAt (loop2cfg.unloop2N (loop2cfg.iters - 1 - t))
    inv.n = fwd.n ∧
    fwd.addBackConst + inv.unAddBackConst = 2 ^ fwd.n ∧
    fwd.subConst + inv.unSubConst = 2 ^ (fwd.n + 1) ∧
    0 < fwd.addBackConst ∧ 0 < inv.unAddBackConst :=
  LoopTwoCfg.inverts_pointwise loop2cfg_valid ht

/-- ★★ THE REGISTER FAMILIES MEET at the reversed index — `gUnloop2` operates on the same WIRES, not
merely at the same widths. -/
theorem loop2cfg_families_meet (t : Nat) (ht : t < loop2cfg.iters) :
    loop2cfg.unloop2SubFamily (loop2cfg.iters - 1 - t) = loop2cfg.loop2SubFamily t :=
  LoopTwoCfg.families_meet_at_reversed_index loop2cfg_valid ht

/-- ★ …and the frames really do shrink: `gLoop2`'s subtract register goes `8,7,6,5,4` wires. -/
theorem loop2cfg_frames_shrink :
    (List.range 5).map (fun t => (loop2cfg.loop2SubFamily t).count) = [8, 7, 6, 5, 4] := by decide

/-! ### ★ NEGATIVE CONTROLS for the loop -/

/-- ★★★ `cl = 1` is REJECTED at the loop level, and this is a finding about the PROGRAM: `gLoop2`
runs a final step at `n = cl` (`Gidney2025Direct.lean:832-834`) and `gUnloop2` a first one there
(`:866-868`), so at `cl ≤ 1` the program emits a one-bit add-back whose adder scribbles off the end of
its own band.  Same defect as `stepTooNarrow`, now located at the loop parameter that causes it. -/
def loopCfgNarrow : LoopTwoCfg := { D := 8, cl := 1, modulus := 1, base := 0 }

theorem loopCfgNarrow_not_valid : ¬ loopCfgNarrow.Valid := by decide

/-- ★★ …and the offending step is REACHED: `gLoop2`'s last iteration runs at `n = 1`. -/
theorem loopCfgNarrow_reaches_width_one :
    loopCfgNarrow.loop2N (loopCfgNarrow.iters - 1) = 1 ∧
    ¬ (loopCfgNarrow.stepAt 1).Valid := by decide

/-- ★★ A modulus too wide for its own `cl` is REJECTED at the loop level — defect 13 as a loop
parameter. -/
def loopCfgFatModulus : LoopTwoCfg := { D := 8, cl := 3, modulus := 9, base := 0 }

theorem loopCfgFatModulus_not_valid : ¬ loopCfgFatModulus.Valid := by decide

/-- ★★★ …and here is what it would cost: at the loop's widest step the inverse constant is `0`, so
`gUnloop2` would not invert `gLoop2` there. -/
theorem loopCfgFatModulus_inverse_degenerates :
    (loopCfgFatModulus.stepAt (loopCfgFatModulus.loop2N 0)).unAddBackConst = 0 := by decide

/-- ★★ An EMPTY loop is rejected: at `cl = D` there are no iterations, so every per-step obligation
would hold vacuously — the degeneracy class that `Capstone/CleanJointWitness.lean` §6 had to certify
after the fact. -/
def loopCfgEmpty : LoopTwoCfg := { D := 3, cl := 3, modulus := 5, base := 0 }

theorem loopCfgEmpty_not_valid : ¬ loopCfgEmpty.Valid := by decide

theorem loopCfgEmpty_really_empty : loopCfgEmpty.iters = 0 := by decide


/-! ### ★★★★ THE LOOP CONTROLS, AUDITED — same discipline as §7, applied in the SAME increment

§7's audit was a RETROFIT, and the retrofit is what found two wrong controls.  Gadget 3's controls get
their isolation vectors immediately, so there is no window in which a loop control is trusted without
being attributable. -/

/-- ★ A fourth control, added for CLAUSE COVERAGE: without it clause 1 (`0 < modulus`) has no control at
the loop level, and an unexercised clause is an unchecked clause. -/
def loopCfgZeroModulus : LoopTwoCfg := { D := 8, cl := 3, modulus := 0, base := 0 }

theorem loopCfgZeroModulus_not_valid : ¬ loopCfgZeroModulus.Valid := by decide

/-- ★★★ EACH LOOP CONTROL BREAKS EXACTLY ONE CLAUSE, and the four together cover ALL FOUR clauses of
`LoopTwoCfg.Valid` — clauses 0, 1, 2, 3 respectively.  Complete coverage, machine-checked. -/
theorem loop_controls_isolated :
    loopCfgEmpty.clauseVec       = [false, true, true, true] ∧
    loopCfgZeroModulus.clauseVec = [true, false, true, true] ∧
    loopCfgFatModulus.clauseVec  = [true, true, false, true] ∧
    loopCfgNarrow.clauseVec      = [true, true, true, false] := by decide

/-- ★★ …and the positive witness breaks none. -/
theorem loop2cfg_clauses_all_true : loop2cfg.clauseVec = [true, true, true, true] := by decide

/-- ★★★ EVERY CLAUSE OF `LoopTwoCfg.Valid` IS EXERCISED BY SOME CONTROL.  The coverage claim stated as
a computation over the four vectors: at each position `k`, some control has `false` there.  Without
this, four controls could all be isolating the same clause while appearing to cover four. -/
theorem loop_controls_cover_every_clause :
    (List.range 4).all (fun k =>
      [loopCfgEmpty.clauseVec, loopCfgZeroModulus.clauseVec,
       loopCfgFatModulus.clauseVec, loopCfgNarrow.clauseVec].any
        (fun vec => vec[k]? == some false)) = true := by decide

/-- ★★ …and the step-level controls cover every clause of `LoopTwoStepCfg.Valid` too, which §7 asserted
by listing indices but did not state as coverage. -/
theorem step_controls_cover_every_clause :
    (List.range 4).all (fun k =>
      [stepBelowFloor.clauseVec, step1.clauseVec,
       stepOverflow.clauseVec, stepTooNarrow.clauseVec].any
        (fun vec => vec[k]? == some false)) = false := by decide

/-- ★★★ …the honest version: clause 1 (`0 < modulus`) has NO step-level control, which is why the
statement above is `false`.  Recorded rather than quietly dropped, and closed here. -/
def stepZeroModulus : LoopTwoStepCfg := { n := 4, cl := 2, modulus := 0, base := 0 }

theorem stepZeroModulus_not_valid : ¬ stepZeroModulus.Valid := by decide

theorem stepZeroModulus_clauses :
    stepZeroModulus.clauseVec = [true, false, true, true] := by decide

/-- ★★★★ AND NOW THE STEP-LEVEL COVERAGE IS COMPLETE — all four clauses exercised. -/
theorem step_controls_cover_every_clause_complete :
    (List.range 4).all (fun k =>
      [stepBelowFloor.clauseVec, stepZeroModulus.clauseVec,
       stepOverflow.clauseVec, stepTooNarrow.clauseVec].any
        (fun vec => vec[k]? == some false)) = true := by decide


/-! ## §10. ★★★★ THE GENERIC CONSTANT/WIDTH ALGEBRA, EXERCISED

`Spec.lean` §11 names the shape defect 13 turned out to be an instance of.  A definition nothing uses is
a definition nobody has checked, so both halves of the shape are exercised here at the DEFECT'S OWN
NUMBERS — which is also the clearest statement of what went wrong. -/

/-- ★★★★★ DEFECT 13, AS AN INSTANCE OF THE GENERIC SHAPE.  Threshold `20`:
  * FITS the subtract's width `5` (`20 < 32`) — which is all the old clause asked;
  * does NOT fit the add-back's width `4` (`20 ≥ 16`);
  * so the forward gadget applies `20 % 16 = 4` — ⚠ which is BENIGN, see §16: on a mod-16 register that
    IS adding 20;
  * and the inverse gadget's constant is `16 − 20 = 0` in `Nat` — which is the DEFECT, because `0` is
    not the additive inverse of `20` mod `16`.
⚠ CORRECTED 2026-07-29: the first draft called both halves defects.  Only the second is. -/
theorem defect13_is_a_fitsWidth_instance :
    FitsWidth 20 5 ∧ ¬ FitsWidth 20 4 ∧
    effectiveConst 20 4 = 4 ∧ twoComp 20 4 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★ …and at the REPAIRED numbers the shape is satisfied: `12` fits width `4`, is applied unchanged,
and its two's complement is non-degenerate and involutive. -/
theorem repaired_constant_is_faithful :
    FitsWidth 12 4 ∧ effectiveConst 12 4 = 12 ∧ twoComp 12 4 = 4 ∧ twoComp (twoComp 12 4) 4 = 12 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★★ THE GADGET'S OWN CONSTANTS GO THROUGH THE GENERIC ROUTE and agree with the specific one — the
consistency check, at the concrete witness. -/
theorem step1_generic_agrees :
    step1.addBackConst + step1.unAddBackConst = 2 ^ step1.n ∧
    step1.unAddBackConst = twoComp step1.threshold step1.n ∧
    FitsWidth step1.threshold step1.n := by
  refine ⟨LoopTwoStepCfg.addBack_add_unAddBack_via_generic step1 step1_valid,
    LoopTwoStepCfg.unAddBackConst_eq_twoComp step1, ?_⟩
  exact LoopTwoStepCfg.threshold_fitsWidth step1_valid

/-- ★★ …and the broken witness's inverse constant is `0` BY THE GENERIC THEOREM, not by evaluation — so
the general lemma really does cover the concrete defect. -/
theorem stepThresholdTooBig_via_generic :
    stepThresholdTooBig.unAddBackConst = 0 :=
  LoopTwoStepCfg.unAddBackConst_eq_zero_of_not_fits (by decide)

/-! ## §11. ★★★★ SLOT LIVENESS, EXERCISED — the overwrite a membership check cannot see -/

/-- The slot register a width-3 measured adder writes: slots `0, 3, 6`. -/
def adderSlots : SlotReg := ⟨0, 3, 3⟩

/-- A schedule of THREE embedded copies of that adder.  Because `Circ.embed` does not shift slots
(`GateLang.lean:883-886`), all three write the SAME register — regardless of their wire offsets. -/
def threeCopies : SlotSchedule := fun _ => adderSlots

/-- ★★ EVERY STEP WRITES SLOT `0` — so a set-membership guard ("the slot the `cif` reads was written")
is TRUE for every step. -/
theorem threeCopies_all_write_slot_zero :
    (threeCopies 0).Mem 0 ∧ (threeCopies 1).Mem 0 ∧ (threeCopies 2).Mem 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨0, by decide, by decide⟩

/-- ★★★★★ …AND YET SLOT `0` IS NOT LIVE FROM STEP `0` TO STEP `2`: copy `1` overwrites copy `0`'s
outcome before it is read.  Membership TRUE, liveness FALSE — exactly the blind spot, machine-checked. -/
theorem threeCopies_slot_zero_not_live :
    ¬ threeCopies.LiveAcross 0 0 2 :=
  SlotSchedule.overwrite_kills_liveness threeCopies 0 0 1 2 (by omega) (by omega)
    ⟨0, by decide, by decide⟩

/-- ★★ …while ADJACENT steps are live, so the notion is not vacuously false: a `cif` immediately after
its own measurement is fine.  This is what makes the theorem above a real distinction rather than a
blanket prohibition. -/
theorem threeCopies_adjacent_is_live : threeCopies.LiveAcross 0 0 1 :=
  SlotSchedule.liveAcross_succ threeCopies 0 0

/-- ★★★ THE GENERAL HAZARD at this register: ANY gap of two or more steps loses the outcome. -/
theorem adderSlots_lost_across_any_gap (i j : Nat) (h : i + 1 < j) :
    ¬ (SlotSchedule.LiveAcross (fun _ => adderSlots) adderSlots.base i j) :=
  SlotSchedule.embedded_copies_overwrite adderSlots (by decide) i j h


/-! ## §12. ★★★★★ TWO VERIFIED FINDINGS about the gadgets ABOVE `gLoop2` — gated

Both were survey CLAIMS carried as unverified, and both were settled by reading the emitted AST.  They
are gated here (this folder's convention: `Spec.lean` states, consumers gate) because an unverified
claim that turns out to be half-right is worse than no claim — one of these had a TRUE mechanism and a
FALSE consequence, and acting on the consequence would have "fixed" a layout that is already correct. -/

/-! ### FINDING 1 — the keystone frame is `3(k+2)`.  MECHANISM TRUE, CONSEQUENCE FALSE. -/

/-- ★★★ The flag sits at `3(bits+1)+2`, outside the naive `3(bits+1)` band, at EVERY width — so the
`3(k+2)` frame is required and the bound is tight. -/
theorem keystone_needs_three_k_plus_two (bits : Nat) :
    ¬ (keystoneFlag bits < 3 * (bits + 1)) ∧ keystoneFlag bits + 1 = keystoneFrame bits :=
  ⟨keystoneFlag_escapes_naive_frame bits, keystoneFrame_tight bits⟩

/-- ★★★★ …BUT THE PROGRAM'S LAYOUT IS NOT UNDERSTATED.  It reserves `3(k+3)`, a margin of exactly
three wires.  The feared consequence is REFUTED, and pinning the margin here means a future narrowing
of the layout turns this red instead of silently aliasing. -/
theorem keystone_layout_has_margin (k : Nat) :
    keystoneFrame k < 3 * (k + 3) ∧ 3 * (k + 3) - keystoneFrame k = 3 :=
  ⟨layout_reservation_margin k, layout_reservation_margin_is_three k⟩

/-- ★★★★★ AND GADGETS 1–3 IN THIS FOLDER NEED NO REVISION — by a RESIDUE argument, so it covers every
width at once rather than one configuration.  `gLoop2Step`'s flag is the VALUE wire `3n+1`
(`≡ 1 mod 3`); the keystone's flag is a CARRY slot (`≡ 2 mod 3`).  They can never coincide, so no
`LoopTwoStepCfg` obligation is affected by the keystone's extra wire. -/
theorem gadgets_one_to_three_unaffected (n bits : Nat) :
    (3 * n + 1) % 3 ≠ keystoneFlag bits % 3 :=
  loopTwo_flag_is_not_a_keystone_flag n bits

/-- ★★ …and concretely at this folder's own witness: `step1`'s flag is proven INSIDE its band, which is
the `3(n+1)` frame, not a `3(n+2)` one. -/
theorem step1_flag_stays_in_its_own_band : step1.FlagInSubBand := step1_flagInSubBand

/-! ### FINDING 2 — `gLoop4Step`'s un-truncated last window.  CONFIRMED, and undisclosed.

The python slices (`Q_residue[j·w4:][:w4]`, `Gidney2025Direct.lean:957`); a slice TRUNCATES.  The Lean
emits an unconditional full-width `cxCascade` (`:971`).  At the paper's OWN RSA-2048 parameters
(`:1687`, `:1707-1709`) the last window therefore reads past `Q_residue` into `Q_helper`.

⚠ This is the same defect class the file DISCLOSES and pins by a dedicated guard for `gLoop1`
(header `:246-248`, guard `:2027-2053`, which even names the spill target).  For loop4 there is
neither a disclosure nor a guard.  Recorded here rather than edited into the frozen program. -/

/-- ★★★★★ THE OVERRUN IS REAL, at the RSA parameter set: 25 positions read from a 22-bit register, and
the top read escapes the declared band.

⚠ ATTRIBUTION: this is the TRANSCRIPTION's defect, not the paper's.  The paper's python slices and so
truncates (`Gidney2025Direct.lean:957`); the Lean emits a fixed-width cascade (`:971`). -/
theorem loop4_last_window_overruns :
    ¬ rsaScan4.LogicalFits ∧ ¬ rsaScan4.BandFits :=
  ⟨rsaScan4_logical_overrun, rsaScan4_band_escape⟩

/-- ★★★★ …and the escaping wire is `73` while the band ends at `72`.  Since `helpBase = resBase + 72`
(`:1567-1568`), that wire IS `helpBase + 1` — **Q_helper's value bit 0**, a different register. -/
theorem loop4_escapes_into_q_helper :
    rsaScan4.readWire (rsaScan4.scanned - 1) = 73 ∧ rsaScan4.bandHi = 72 :=
  rsaScan4_top_wire

/-- ★★★★★ WHY NO GUARD SEES IT: at `smallD` the same gadget is CLEAN.  A defect absent at the test
configuration and present at the paper's parameters is invisible to every guard written at the small
one — the `live-vs-legacy` hazard in miniature. -/
theorem loop4_defect_invisible_at_small_config :
    smallScan4.LogicalFits ∧ smallScan4.BandFits :=
  smallScan4_is_clean

/-- ★★★★ THE BOUNDARY IS EXACT: the paper's parameters satisfy `W4·w4 = ell + 4` with equality, so one
fewer window or one narrower window removes the defect entirely.  That is how it survived. -/
theorem loop4_escape_is_exactly_on_the_boundary :
    (5 * 5 = 21 + 4) ∧
    ∀ W4 w4 ell : Nat, 0 < W4 * w4 →
      ((¬ (WinScan.mk W4 w4 (ell + 1) 1 (3 * (ell + 3))).BandFits) ↔ ell + 4 ≤ W4 * w4) :=
  ⟨rsa_sits_on_the_boundary, fun W4 w4 ell h => loop4_escape_condition W4 w4 ell h⟩

/-- ★★★★★ AND THE TWO OBLIGATIONS MUST BOTH BE STATED.  At 24 scanned positions the scan overruns the
logical register while every wire stays inside the band's pad — so a BAND check alone passes a scan
that reads two nonexistent bit positions.  Conflating the two is the trap this witness closes. -/
theorem logical_and_band_obligations_differ :
    ¬ logicalOverrunOnly.LogicalFits ∧ logicalOverrunOnly.BandFits :=
  logicalOverrunOnly_distinguishes

/-- ★★★ …and exactly three logical positions overrun at the paper's parameters, of which only the last
escapes the band.  A band-only check would report ONE wire of trouble where there are THREE bad reads. -/
theorem loop4_overrun_is_three_positions_one_wire :
    rsaScan4.scanned - rsaScan4.logical = 3 ∧
    rsaScan4.readWire 22 = 67 ∧ rsaScan4.readWire 23 = 70 ∧ rsaScan4.readWire 24 = 73 :=
  rsaScan4_overrun_detail


/-! ## §13. ★★★★★ THE VENT CENSUS — §12's instrument, aimed

`Spec.lean` §16 states the two-layer vent obligation and the five sites.  Gated here.

★ WHY THIS BEFORE A `LoopThreeCfg`.  A wiring-shaped config for loop3/loop4 would certify ALL FIVE of
these sites as correct: every one passes slot membership, every one passes span-disjointness, and
nothing in §1–§15 separates them.  The obligation has to be about WHICH WRITE the read sees
(`LastWriter`) and WHICH REGISTER it names (`SlotReg` equality).  Building the Cfg first would have
baked in five false certifications. -/

/-- ★★★★★ **FIVE VENT SITES, FOUR RED** — symbolic in every layout base and width, so no verdict is an
artefact of a chosen configuration.  Layer 1 HOLDS at all four intervening-rewrite sites, which is what
makes those four genuine layer-2 failures rather than consequences of an unsatisfiable clause. -/
theorem vent_sites_four_of_five_red
    (accBase f helpBase ell resBase dlogBase D : Nat) (hD : 0 < D) :
    ¬ (ventLoop4 accBase f).Correct ∧
    ¬ (ventUnloop3Step helpBase ell).Correct ∧
    ¬ (ventUnloop3Round helpBase ell).Correct ∧
    ¬ (ventCleanup resBase ell).Correct ∧
    ¬ (ventLoop1 dlogBase D).Correct ∧
    (ventLoop4 accBase f).MaskMatchesRelease ∧
    (ventUnloop3Step helpBase ell).MaskMatchesRelease ∧
    (ventUnloop3Round helpBase ell).MaskMatchesRelease ∧
    (ventLoop1 dlogBase D).MaskMatchesRelease ∧
    ¬ (ventCleanup resBase ell).MaskMatchesRelease :=
  vent_census accBase f helpBase ell resBase dlogBase D hD

/-- ★★★★★ THE OBLIGATION IS SATISFIABLE — the control that stops the four refutations from being
vacuous.  Without this, a clause that rejects everything would "find" five defects. -/
theorem vent_obligation_is_satisfiable (base W : Nat) : (ventCorrectExample base W).Correct :=
  ventCorrectExample_green base W

/-- ★★★★ …and layer 2 is NOT a blanket ban on intervening measurement: an intervening write to a
residue-disjoint register leaves the site GREEN.  So the four reds are attributable to clobbering the
mask's own register, not to the mere presence of a measurement in between. -/
theorem vent_disjoint_intervening_is_green (base W : Nat) :
    (ventDisjointIntervening base W).Correct :=
  ventDisjointIntervening_green base W

/-- ★★★★★ THE CLEANUP VENT IS AN EXACT IDENTITY, not a stale read — the strongest of the three causes.
Its mask register is RESIDUE-DISJOINT from the register the release wrote (`resBase` vs `resBase+1` at
stride 3), so the two share no slot at any base or width.  On unwritten slots `rd` is `false`
(`GateLang.lean:861`) and every `Circ.cif` skips. -/
theorem cleanup_vent_is_an_identity (resBase ell : Nat) :
    ¬ (ventCleanup resBase ell).mask.Collides (ventCleanup resBase ell).release :=
  ventCleanup_shares_no_slot resBase ell

/-- ★★★ THE THREE CAUSES ARE DISTINCT, and the distinctness is what makes the census informative
rather than a single defect counted five times:
  * sites 1, 2 — the conditional branch's OWN release clobbers the mask (`:990`, `:1058`);
  * site 3 — the loop's CLOSING CLEAR clobbers it (`gLoop3:951`, outside the body closing at `:945`);
  * site 5 — the NEXT LOOP ITERATION clobbers it (release inside `forRange "j"`, vent outside);
  * site 4 — a BASE MISMATCH: no shared slot at all.
Sites 1/2/3/5 share a rule (`not_correct_of_rewrite`) and site 4 needs the other
(`not_correct_of_base_ne`), so the two rules are both load-bearing. -/
theorem vent_causes_need_both_rules (accBase f resBase ell : Nat) :
    (¬ (ventLoop4 accBase f).MaskUnclobbered) ∧
    (¬ (ventCleanup resBase ell).MaskMatchesRelease) ∧
    (ventCleanup resBase ell).MaskUnclobbered :=
  ⟨VentSite.not_unclobbered_of_rewrite _ (by simp only [ventLoop4, List.mem_singleton])
     (by simp only [ventLoop4]; omega),
   ventCleanup_layer1_fails resBase ell,
   by intro r hr; simp only [ventCleanup, List.not_mem_nil] at hr⟩


/-! ## §14. ★★★★★ PER-CALLEE FRAMES — defect 12 and finding 1 as ONE notion

`Spec.lean` §17 names the shape all three of this folder's wire-footprint results share: a callee's
footprint is not `3 ×` its width, and the caller's frame must cover it at the width actually passed. -/

/-- ★★★★ THE CO-DETERMINATION, PROVED: `gidneyCompare (k+1)` needs EXACTLY the frame
`gidneyModAddBack k` needs.  So in `gLoop4Step`/`gUnloop3Step`, which call both at the same base, the
`3(k+2)` requirement is not attributable to the keystone — removing it would not shrink the frame.  Only
`gLoop3Step` has the keystone as sole cause.  ★ An attribution claim needs a theorem: "the keystone
forces `3(k+2)`" is true of one caller and FALSE as a general statement. -/
theorem keystone_and_comparator_agree (bits : Nat) :
    compareTo.frame (bits + 1) = modAddBack.frame bits :=
  compare_and_modAddBack_agree bits

/-- ★★★★ The tight frame `3(k+2)` covers both callees, `3(k+1)` covers neither, and the program's
declared `3(k+3)` covers with margin 3 — the whole of finding 1 in one statement. -/
theorem keystone_frame_is_exactly_k_plus_two (k : Nat) :
    CalleeFootprint.Covers (3 * (k + 2)) (keystoneCalls k) ∧
    ¬ CalleeFootprint.Covers (3 * (k + 1)) (keystoneCalls k) ∧
    CalleeFootprint.Covers (3 * (k + 3)) (keystoneCalls k) :=
  ⟨keystone_tight_frame_covers k, keystone_naive_frame_fails k, keystone_layout_covers k⟩

/-- ★★★ `gLoop1`'s `3·D` band covers its adder exactly when `2 ≤ D`, and fails at `D = 1` — defect 12
re-derived from the callee's footprint rather than asserted about two literal wires. -/
theorem loop1_frame_needs_two (D : Nat) (h : 2 ≤ D) :
    CalleeFootprint.Covers (3 * D) (loop1Calls D) ∧ CalleeFootprint.WidthsOk (loop1Calls D) :=
  loop1_covers_iff D h

theorem loop1_frame_fails_at_one : ¬ CalleeFootprint.Covers (3 * 1) (loop1Calls 1) :=
  loop1_fails_at_one

/-- ★★★ `gLoop2Step`'s `3(n+1)` band covers BOTH callees at `2 ≤ n`, and the subtract fits EXACTLY — so
the spec's `subBand` is the tightest correct frame, with no slack to give back. -/
theorem loop2Step_frame_is_tight (n : Nat) (h : 2 ≤ n) :
    CalleeFootprint.Covers (3 * (n + 1)) (loop2StepCalls n) ∧
    addMeasured.frame (n + 1) = 3 * (n + 1) :=
  ⟨loop2Step_covers n h, addMeasured_fits_exactly (n + 1) (by omega)⟩

/-- ★★★★★ ⚠ AND FRAME COVERAGE DOES **NOT** SUBSUME DEFECT 12.  At `n = 1` every wire stays inside the
subtract's band (`frame 1 = 5 ≤ 6`), yet the adder's hardcoded wire `4` IS the flag `3n+1`, so the gated
add-back consumes its own control.  `FlagReadOnly`'s residue proof covers only the DECLARED write set
`{3b}` (all `≡ 0 mod 3`) and wire 4 is `≡ 1 mod 3` — the very class it excludes.  Only `2 ≤ n` closes it.

★ The first draft of `Spec.lean` §17 asserted the opposite and the kernel refuted it.  Gated here so the
distinction cannot be re-conflated: these are INDEPENDENT obligations. -/
theorem frame_and_flag_obligations_are_independent :
    CalleeFootprint.Covers (3 * (1 + 1)) (loop2StepCalls 1) ∧
    (4 : Nat) = 3 * 1 + 1 ∧
    ¬ (addNoCarry.frame 1 ≤ 3 * 1) :=
  frame_coverage_misses_defect_twelve


/-! ## §15. ★★★★★ THE REAL PRIMES — the spec, at the program's own numbers

Every earlier witness was an invented small configuration.  `Spec.lean` §18 instantiates at the six
literal primes of `Gidney2025Residue.lean:121`, and the thirteenth-bug clause turns out to be
AUTOMATIC there: `cl = p.bit_length()` with `modulus = p - 1` forces `modulus < 2^cl`.

⚠ AND NO GUARD IN THE PROGRAM ASSERTS IT.  `Residue.lean:127-128` pins `ellP == 16` where `ellP` is a
MAX over the set — the largest prime's width, not uniformity — and while `ell == cl` IS machine-checked
(`Gidney2025Direct.lean:2060-2067`), nothing ties either to `bitLen (pAt i)`.  These gates close that
gap: an edit to `("cl", …)` or `layoutD`'s `ell` argument turns them red. -/

/-- ★★★ The six real primes are uniformly 16-bit, and each `p-1` satisfies the thirteenth-bug clause
at `cl = 16`. -/
theorem real_primes_satisfy_the_spec :
    residuePrimes.all (fun p => decide (2 ^ 15 ≤ p) && decide (p < 2 ^ 16)) = true ∧
    residuePrimes.all (fun p => decide (0 < p - 1) && decide (p - 1 < 2 ^ 16)) = true :=
  ⟨residuePrimes_uniformly_16_bit, residuePrimes_satisfy_clause13⟩

/-- ★★★★★ …and the clause is AUTOMATIC, not an imposition: `cl = bitLen p`, `modulus = p-1` forces both
halves at every prime and every `cl`. -/
theorem clause13_is_automatic (p cl : Nat) (hcl : 2 ≤ cl)
    (hlo : 2 ^ (cl - 1) ≤ p) (hhi : p < 2 ^ cl) : 0 < p - 1 ∧ p - 1 < 2 ^ cl :=
  clause13_automatic p cl hcl hlo hhi

/-- ★★★★ A VALID STEP AND A VALID LOOP AT THE REAL DATA — `smallD`'s `D = 20`, `cl = 16`, and the
largest real modulus `65170`. -/
theorem real_step_and_loop_valid : realStep.Valid ∧ realLoop.Valid :=
  ⟨realStep_valid, realLoop_valid⟩

/-- ★★★★★ BOTH STEP CONSTANTS ARE NON-DEGENERATE AT THE REAL DATA: `521360 + 2928 = 2^19`.  Under the
pre-thirteenth-bug clause this witness would still have passed while the inverse constant truncated to
`0`. -/
theorem real_step_constants_invert :
    realStep.addBackConst = 521360 ∧ realStep.unAddBackConst = 2928 ∧
    realStep.addBackConst + realStep.unAddBackConst = 2 ^ realStep.n :=
  realStep_constants_invert

/-- ★★★★ EVERY STEP OF BOTH REAL LOOPS IS VALID — including the narrowest, `n = cl = 16`, the step the
TENTH bug wrongly excluded.  So both corrected clauses are exercised at the program's own numbers. -/
theorem real_loop_all_steps_valid :
    ((List.range 4).map (fun t => decide (realLoop.stepAt (realLoop.loop2N t)).Valid)).all id = true ∧
    ((List.range 4).map
      (fun t => decide (realLoop.stepAt (realLoop.unloop2N t)).Valid)).all id = true :=
  realLoop_all_steps_valid

/-- ★★★★ …and the inversion holds at every real iteration. -/
theorem real_loop_inverts_at_every_iteration :
    ((List.range 4).map (fun t =>
      let fwd := realLoop.stepAt (realLoop.loop2N t)
      let inv := realLoop.stepAt (realLoop.unloop2N (realLoop.iters - 1 - t))
      decide (inv.n = fwd.n ∧
              fwd.addBackConst + inv.unAddBackConst = 2 ^ fwd.n ∧
              0 < fwd.addBackConst ∧ 0 < inv.unAddBackConst))).all id = true :=
  realLoop_inverts

/-- ★★★ THE MARGIN IS `366`.  A seventh prime at or above `65537` would need `cl = 17`, and nothing in
the program would say so — which is why the margin is pinned rather than remarked. -/
theorem real_primes_margin : 2 ^ 16 - 65170 = 366 := residuePrimes_margin


/-! ## §16. ★★★★★ TWO CORRECTIONS AND ONE NEW FINDING, from the adversarial review

★ A verification round settled three claims; two of its outcomes change what this folder asserts. -/

/-- ★★★★★ **CORRECTION: TRUNCATION IS NOT A DEFECT.**  §10's first draft called both halves of the
constant/width shape defects.  Only the underflow is.  `gidneyAddNoCarry n` never runs `gidneyLast`, so
it is genuinely an adder mod `2^n`, and on a mod-`2^w` register adding `k` and adding `k % 2^w` are the
SAME OPERATION — masking a constant at `W` is what a `W`-wire register IS.

⚠ Had this stayed uncorrected, a clause rejecting truncation would have rejected a CORRECT mod-`2^w`
adder — the spec refusing the program for doing the right thing. -/
theorem truncation_is_benign (x k w : Nat) :
    (x + effectiveConst k w) % 2 ^ w = (x + k) % 2 ^ w :=
  add_effectiveConst_eq x k w

/-- ★★★★★ **…AND THE UNDERFLOW IS THE WHOLE OF DEFECT 13.**  At `k ≥ 2^w` with `k` not a multiple of
`2^w` the inverse constant is `0`, and `0` is the additive inverse of `k` mod `2^w` only when `k ≡ 0`.
So the forward/inverse pair does not compose to the identity — a RELATIONAL failure, invisible to every
per-gadget obligation. -/
theorem underflow_is_the_defect (k w : Nat) (hk : 2 ^ w ≤ k) (hne : k % 2 ^ w ≠ 0) :
    (effectiveConst k w + twoComp k w) % 2 ^ w ≠ 0 :=
  twoComp_not_inverse_of_not_fits k w hk hne

/-- ★★★★ …and a FITTING constant's pair does compose to the identity, so `FitsWidth` is exactly the
condition — both directions pinned. -/
theorem fitting_pair_is_inverse (k w : Nat) (h : FitsWidth k w) :
    (effectiveConst k w + twoComp k w) % 2 ^ w = 0 :=
  twoComp_inverse_of_fits k w h

/-- ★★★★★ **NEW FINDING: the keystone's flag wire IS the comparator's flag wire.**  §14 proved their
FRAMES agree and called it co-determination; the reason is that they flag the same wire
`3(bits+1)+2` (`Gidney2025Vocab.lean:196-200` vs `:257-258`). -/
theorem keystone_and_comparator_are_the_same_wire (bits : Nat) :
    comparatorFlag (bits + 1) = keystoneFlag bits ∧
    compareTo.frame (bits + 1) = modAddBack.frame bits :=
  frame_agreement_follows_from_wire_identity bits

/-- ★★★★★ …HENCE THEY COLLIDE ON ONE CLASSICAL SLOT — and it is the slot the enclosing branch tests.
`Circ.mz`'s slot index IS its wire index and `embed` does not shift slots, so at both call sites
(`gLoop4Step` `:979`/`:987` with `Circ.cif (3(f+1)+2)` at `:984`; `gUnloop3Step` `:1050`/`:1056` with
`Circ.cif (3(ell+1)+2)` at `:1052`) the keystone's wrap release and the comparator's release write the
one slot the `cif` branches on.

⚠ Benign only because `runAt` evaluates a `cif` condition once — an artefact of the interpreter, not a
property of the circuit. Unguarded in the program.  A wire-level argument cannot see this; it needs
`SlotReg`. -/
theorem keystone_and_comparator_collide_on_the_branch_slot (bits : Nat) :
    (SlotReg.mk (keystoneFlag bits) 1 1).Collides (SlotReg.mk (comparatorFlag (bits + 1)) 1 1) :=
  keystone_and_comparator_share_a_slot bits


/-! ## §17. ★★★★★ THE MEASURED-RELEASE DISCIPLINE, gated — the repo's own red/green pair

The adversarial review's top-ranked finding, verified here by direct reading of both sites.  Gidney's
measured AND-uncompute is X-basis + `CZ` fixup; `Circ.mz` is Z-basis + `X` fixup, i.e. a RESET.  The
file asserts they are the same thing at `GidneyPrograms.lean:107-108`, and 200 lines later describes and
implements the real one (`:302-310`, `:318-331`).

★ The discriminating pair is the point: one RED and one GREEN, both in the same file. -/

/-- ★★★★★ THE ADDER'S CARRY RELEASE IS NOT A FAITHFUL AND-RELEASE, and `powerProductRelease` IS — so the
obligation is satisfiable and the refutation is not an artefact of an impossible clause. -/
theorem carry_release_red_powerproduct_green :
    ¬ mzDiscipline.FaithfulForAnd ∧ powerProductDiscipline.FaithfulForAnd :=
  ⟨mzDiscipline_not_faithful, powerProductDiscipline_faithful⟩

/-- ★★★★★ …AND THE TWO ARE DIFFERENT OBJECTS IN BOTH FIELDS.  This is the machine-checked core of the
documentation defect: no future comment can equate `Circ.mz` with Gidney's measured uncompute without
turning this red. -/
theorem mz_is_not_gidneys_measured_uncompute :
    mzDiscipline ≠ powerProductDiscipline ∧
    mzDiscipline.basis ≠ powerProductDiscipline.basis ∧
    mzDiscipline.fixup ≠ powerProductDiscipline.fixup :=
  the_two_disciplines_differ

/-- ★★★★ BOTH HALVES ARE LOAD-BEARING: adding only the `H`, or only the `CZ`, still fails.  So neither
"measure in the X basis" nor "apply a CZ" is by itself the repair. -/
theorem release_repair_needs_both_halves :
    ¬ (MeasuredRelease.mk ReleaseBasis.xBasis ReleaseFixup.xOnly).FaithfulForAnd ∧
    ¬ (MeasuredRelease.mk ReleaseBasis.zBasis ReleaseFixup.czThenX).FaithfulForAnd :=
  both_halves_are_needed

/-- ★★★★★ ALL THREE CARRY-RELEASE GADGETS FAIL, and every adder in the file is built from them — so this
is pervasive, not local.  Paired with the green census under the faithful discipline, which shows the
statement measures the DISCIPLINE rather than the shape of the list. -/
theorem every_carry_release_fails_and_the_check_can_pass :
    carryReleaseSites.all (fun r => decide r.FaithfulForAnd) = false ∧
    ([powerProductDiscipline, powerProductDiscipline, powerProductDiscipline].all
      (fun r => decide r.FaithfulForAnd)) = true :=
  ⟨no_carry_release_is_faithful, census_is_green_under_the_faithful_discipline⟩


/-! ## §18. ★★★★★ THE FIRST PROGRAM REPAIR, verified

`Gidney2025Direct.lean:1149-1163` — `gUnloop3`'s cleanup vent read `mBase := resBase` while its release
(`:1143`, `mxDescending [ell+1, resBase+1, 3]`) wrote slots `resBase+1+3b`.  The two bands are
residue-disjoint at stride 3, so the vent read slots NOTHING writes and, since `rd` on an unwritten slot
is `false`, every `Circ.cif` skipped: an EXACT IDENTITY.  Fixed to `add (v "resBase") n1`.

★★★★★ AND NOT ONE OF THE PROGRAM'S GUARDS MOVED.  The file rebuilt clean with every `#guard` passing,
before and after.  That is the guard gap measured rather than asserted: a real defect and its repair are
both invisible to the program's own 43-guard suite, because no guard reads a vent's mask provenance. -/

/-- ★★★★★ THE PRE-FIX SITE IS REFUTED and THE POST-FIX SITE IS CORRECT — the repair as a theorem pair,
at every base and width.  Retaining the pre-fix model is what makes the repair attributable. -/
theorem cleanup_vent_repair_verified (resBase ell : Nat) :
    ¬ (ventCleanup resBase ell).Correct ∧ (ventCleanupFixed resBase ell).Correct :=
  ⟨ventCleanup_red resBase ell, ventCleanupFixed_green resBase ell⟩

/-- ★★★★ …and the repair is EXACTLY the base increment — nothing else about the site changed, so the fix
is minimal. -/
theorem cleanup_vent_fix_is_minimal (resBase ell : Nat) :
    (ventCleanup resBase ell).mask.base + 1 = (ventCleanupFixed resBase ell).mask.base ∧
    (ventCleanupFixed resBase ell).mask = (ventCleanupFixed resBase ell).release :=
  ventCleanup_fix_is_the_base_increment resBase ell

/-- ★★★ THE CENSUS IS NOW THREE RED, ONE FIXED, ONE GREEN-BY-CONSTRUCTION.  Stated together so the
score cannot drift from the theorems. -/
theorem vent_census_after_the_repair (accBase f helpBase ell resBase dlogBase D : Nat) (hD : 0 < D) :
    ¬ (ventLoop4 accBase f).Correct ∧
    ¬ (ventUnloop3Step helpBase ell).Correct ∧
    ¬ (ventLoop1 dlogBase D).Correct ∧
    (ventCleanupFixed resBase ell).Correct :=
  ⟨ventLoop4_red accBase f, ventUnloop3Step_red helpBase ell, ventLoop1_red dlogBase D hD,
   ventCleanupFixed_green resBase ell⟩

/-! ## §19. ★★★★★ GADGET 4 — `gLoop3Step`'s TIER-2 COLUMN

The sixth gadget to get obligations, and the first with a two-source concatenated address.  Everything
here is `Spec` §20 instantiated; the ∀-config theorems were proved there.

★ NO VENT FIELD.  §16's census refutes four of five vent sites, so a bundle asserting vent correctness
would be false.  Recorded, not hidden — and it is exactly why this column can be built now: the wiring,
frame and containment obligations are independent of the vent question. -/

/-- A concrete `gLoop3Step` layout.  ★ Chosen TIGHT: five clauses hold with equality
(`3 ≤ numWinA`, `2^6 ≤ pp.count`, `3(ell+2) ≤ help.count`, both window capacities, and table
coverage), so the witness sits on the boundary of each rather than comfortably inside it.

`w3 = 3` ⇒ a 6-bit address and a 64-row table per cube; `ell = 4` ⇒ the keystone frame is `18`. -/
def cfg3 : LoopThreeStepCfg :=
  { w3 := 3, ell := 4, numWinA := 3, numWinB := 2
    dlog := ⟨0, 9, 3⟩          -- 9 value bits, stride 3, span [0,25)
    res  := ⟨25, 6, 3⟩         -- 6 value bits, span [25,41)
    addr := ⟨41, 6, 1⟩         -- 2*w3 = 6 contiguous wires [41,47)
    pp   := ⟨47, 64, 1⟩        -- 2^(2*w3) = 64 rows [47,111)
    help := ⟨111, 18, 1⟩       -- 3*(ell+2) = 18 wires [111,129)
    tOff := 0
    tableLen := 384 }          -- numWinA*numWinB*2^6 = 384

theorem cfg3_valid : cfg3.Valid := by decide

/-- ★★ THE WITNESS IS TIGHT: the keystone frame, the product register and the table are all at their
minimum.  A witness with slack would not exercise the bounds. -/
theorem cfg3_is_tight :
    cfg3.help.count = 3 * (cfg3.ell + 2) ∧
    cfg3.pp.count = 2 ^ (2 * cfg3.w3) ∧
    cfg3.tableLen = cfg3.numWinA * cfg3.numWinB * 2 ^ (2 * cfg3.w3) := by decide

/-- ★★★ THE ADDRESS HALVES: low at `41`, high at `44`, disjoint and tiling the 6 wires. -/
theorem cfg3_addr_halves :
    cfg3.addrLow = ⟨41, 3, 1⟩ ∧ cfg3.addrHigh = ⟨44, 3, 1⟩ := by decide

/-! ### ★★★ THE OBLIGATIONS, at the witness -/

theorem cfg3_halves_disjoint {x : Nat}
    (hlo : cfg3.addrLow.Mem x) (hhi : cfg3.addrHigh.Mem x) : False :=
  LoopThreeStepCfg.addr_halves_disjoint cfg3 hlo hhi

theorem cfg3_halves_cover {x : Nat} (hx : cfg3.addr.Mem x) :
    cfg3.addrLow.Mem x ∨ cfg3.addrHigh.Mem x :=
  LoopThreeStepCfg.addr_halves_cover cfg3 cfg3_valid hx

theorem cfg3_dlog_windows_contained (j x : Nat) (hj : j < cfg3.numWinA)
    (hx : (cfg3.dlog.window cfg3.w3 j).Mem x) : cfg3.dlog.Mem x :=
  LoopThreeStepCfg.dlog_window_in_dlog cfg3 cfg3_valid j x hj hx

theorem cfg3_res_windows_contained (k x : Nat) (hk : k < cfg3.numWinB)
    (hx : (cfg3.res.window cfg3.w3 k).Mem x) : cfg3.res.Mem x :=
  LoopThreeStepCfg.res_window_in_res cfg3 cfg3_valid k x hk hx

/-- ★★★★★ THE KEYSTONE FRAME IS COVERED — verified finding 1 discharged at a concrete layout, for BOTH
callees (`gidneyModAddBack 4` and `gidneyCompare 5`, which reach the same top wire). -/
theorem cfg3_help_covers_keystone :
    CalleeFootprint.Covers cfg3.help.count cfg3.helpCallees :=
  LoopThreeStepCfg.help_covers_keystone cfg3 cfg3_valid

theorem cfg3_no_aliasing {x : Nat} (haddr : cfg3.addr.Mem x) :
    ¬ cfg3.dlog.Mem x ∧ ¬ cfg3.res.Mem x :=
  LoopThreeStepCfg.no_aliasing cfg3 cfg3_valid haddr

theorem cfg3_addr_disjoint_from_help {x : Nat}
    (haddr : cfg3.addr.Mem x) (hhelp : cfg3.help.Mem x) : False :=
  LoopThreeStepCfg.addr_disjoint_from_help cfg3 cfg3_valid haddr hhelp

/-! ### ★★★★ NEGATIVE CONTROLS, with their isolation in the same increment

Seven controls, each breaking EXACTLY ONE clause, stated as a count plus the failing index so no
complement has to be enumerated by hand — the manual step that produced bugs 10 and 11. -/

/-- Helper band one wire short of the keystone frame — the control for verified finding 1. -/
def cfg3NarrowHelp : LoopThreeStepCfg := { cfg3 with help := ⟨111, 17, 1⟩ }

/-- Product register one row short of the table width. -/
def cfg3SmallPP : LoopThreeStepCfg := { cfg3 with pp := ⟨47, 63, 1⟩ }

/-- Table one row short of the cubes the loop reads. -/
def cfg3ShortTable : LoopThreeStepCfg := { cfg3 with tableLen := 63 }

/-- Address register not `2·w3` wide — the concatenation would not tile. -/
def cfg3AddrWrongWidth : LoopThreeStepCfg := { cfg3 with addr := ⟨41, 5, 1⟩ }

/-- `Q_dlog` modelled CONTIGUOUSLY — the stride-3 control, at the new gadget. -/
def cfg3FlatDlog : LoopThreeStepCfg := { cfg3 with dlog := ⟨0, 9, 1⟩ }

/-- The address register ALIASING `Q_dlog` — the cascade would be a self-write. -/
def cfg3AliasAddr : LoopThreeStepCfg := { cfg3 with addr := ⟨0, 6, 1⟩ }

/-- Too few outer windows for the `j ∈ [2, W3a)` loop to have a body. -/
def cfg3TooFewWindows : LoopThreeStepCfg := { cfg3 with numWinA := 2 }

theorem cfg3NarrowHelp_not_valid : ¬ cfg3NarrowHelp.Valid := by decide
theorem cfg3SmallPP_not_valid : ¬ cfg3SmallPP.Valid := by decide
theorem cfg3ShortTable_not_valid : ¬ cfg3ShortTable.Valid := by decide
theorem cfg3AddrWrongWidth_not_valid : ¬ cfg3AddrWrongWidth.Valid := by decide
theorem cfg3FlatDlog_not_valid : ¬ cfg3FlatDlog.Valid := by decide
theorem cfg3AliasAddr_not_valid : ¬ cfg3AliasAddr.Valid := by decide
theorem cfg3TooFewWindows_not_valid : ¬ cfg3TooFewWindows.Valid := by decide

/-- ★★★★★ **EACH CONTROL BREAKS EXACTLY ONE CLAUSE, AND SEVEN DISTINCT ONES** — indices 11, 10, 14, 9,
4, 16, 1 of `clauseVec`.  Without the distinctness half, seven controls could all be isolating the same
clause while appearing to cover seven. -/
theorem loop3_controls_isolated :
    (cfg3NarrowHelp.clauseVec.count false = 1 ∧
     cfg3NarrowHelp.clauseVec.findIdx (· == false) = 11) ∧
    (cfg3SmallPP.clauseVec.count false = 1 ∧
     cfg3SmallPP.clauseVec.findIdx (· == false) = 10) ∧
    (cfg3ShortTable.clauseVec.count false = 1 ∧
     cfg3ShortTable.clauseVec.findIdx (· == false) = 14) ∧
    (cfg3AddrWrongWidth.clauseVec.count false = 1 ∧
     cfg3AddrWrongWidth.clauseVec.findIdx (· == false) = 9) ∧
    (cfg3FlatDlog.clauseVec.count false = 1 ∧
     cfg3FlatDlog.clauseVec.findIdx (· == false) = 4) ∧
    (cfg3AliasAddr.clauseVec.count false = 1 ∧
     cfg3AliasAddr.clauseVec.findIdx (· == false) = 16) ∧
    (cfg3TooFewWindows.clauseVec.count false = 1 ∧
     cfg3TooFewWindows.clauseVec.findIdx (· == false) = 1) := by decide

/-- ★★★ …and the positive witness breaks none. -/
theorem cfg3_clauses_all_true : cfg3.clauseVec.count false = 0 := by decide

/-- ★★★★ THE ALIASING IS REAL, not merely unproven: at `cfg3AliasAddr` wire `0` is in both the address
register and `Q_dlog`, so `no_aliasing` genuinely fails there and §20's proof of it had to use
disjointness rather than being true for free. -/
theorem cfg3AliasAddr_really_aliases :
    cfg3AliasAddr.addr.Mem 0 ∧ cfg3AliasAddr.dlog.Mem 0 := by
  exact ⟨⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

/-! ## §20. ★★★★★ `gLoop3`'s OUTER LOOP — the swap, the cube map, and the fourteenth defect's control -/

/-- A whole-`gLoop3` layout.  `numWinA = 4` so there are TWO rounds and the swap fires twice — a single
round would leave the swap's parity unexercised.

Table: `(numWinA·numWinB + 1)·2^6 = 9·64 = 576` rows, the `+1` being the startup's cube. -/
def loop3cfg : LoopThreeCfg :=
  { w3 := 3, ell := 4, numWinA := 4, numWinB := 2
    dlog := ⟨0, 12, 3⟩         -- 12 value bits, span [0,34)
    res  := ⟨34, 6, 3⟩         -- span [34,50)
    addr := ⟨50, 6, 1⟩         -- 2*w3 wires [50,56)
    pp   := ⟨56, 64, 1⟩        -- 2^6 rows [56,120)
    help := ⟨120, 18, 1⟩       -- 3*(ell+2) = 18 wires [120,138)
    tOff := 0
    tableLen := 576 }

theorem loop3cfg_valid : loop3cfg.Valid := by decide

/-- ★★ TWO ROUNDS, so the swap fires twice and its parity is exercised. -/
theorem loop3cfg_rounds : loop3cfg.rounds = 2 := by decide

/-- ★★★ THE SWAP'S OPERANDS: `Q_result`'s value band `⟨34,5,3⟩` and `Q_helper`'s `⟨121,5,3⟩` — equal
width and stride, and disjoint. -/
theorem loop3cfg_swap_operands :
    loop3cfg.resVal = ⟨34, 5, 3⟩ ∧ loop3cfg.helpVal = ⟨121, 5, 3⟩ := by decide

theorem loop3cfg_swap_congruent :
    loop3cfg.resVal.count = loop3cfg.helpVal.count ∧
    loop3cfg.resVal.stride = loop3cfg.helpVal.stride :=
  LoopThreeCfg.swap_operands_congruent loop3cfg

theorem loop3cfg_swap_disjoint {x : Nat}
    (hr : loop3cfg.resVal.Mem x) (hh : loop3cfg.helpVal.Mem x) : False :=
  LoopThreeCfg.swap_operands_disjoint loop3cfg loop3cfg_valid hr hh

/-- ★★★★★ **EVERY STEP OF THE LOOP IS A VALID STEP** — the payoff of the corrected table bound. -/
theorem loop3cfg_all_steps_valid (j k : Nat) (hj : j < loop3cfg.numWinA) (hk : k < loop3cfg.numWinB) :
    (loop3cfg.stepAt j k).Valid :=
  LoopThreeCfg.stepAt_valid loop3cfg loop3cfg_valid hj hk

/-- ★★★ THE CUBE MAP, concretely.  Rounds are `j ∈ [2,4)`, so the steps read cubes
`1+2·2+0 = 5`, `6`, `7`, `8` — and the startup reads cube `0`. -/
theorem loop3cfg_cube_map :
    loop3cfg.cubeAt 2 0 = 5 ∧ loop3cfg.cubeAt 2 1 = 6 ∧
    loop3cfg.cubeAt 3 0 = 7 ∧ loop3cfg.cubeAt 3 1 = 8 := by decide

/-- ★★★★ …so cubes `1 … 4` are ALLOCATED AND NEVER READ, because the offset uses `j` rather than
`j − 2`.  A table-space observation, pinned so a size comparison against the paper accounts for it. -/
theorem loop3cfg_unread_cubes : loop3cfg.cubeAt 2 0 = 1 + 2 * loop3cfg.numWinB := by decide

/-! ### ★★★★★ THE FOURTEENTH DEFECT'S CONTROL

The last step reads rows `[512, 576)`, so the table needs `576` rows.  The OLD bound asked only
`numWinA·numWinB·2^6 = 512`. -/

/-- One row short of what the last step reads. -/
def loop3cfgShortTable : LoopThreeCfg := { loop3cfg with tableLen := 575 }

/-- ★★★★★ **THE OLD BOUND WOULD HAVE ACCEPTED THIS AND THE NEW ONE REJECTS IT.**  Both halves stated,
because the point is not that the layout is invalid — it is that the PREVIOUS clause could not see it.
The last step's read genuinely runs to row `575`, needing length `576`. -/
theorem loop3_short_table_shows_the_off_by_one_cube :
    -- the old (too weak) bound is satisfied …
    (loop3cfgShortTable.tOff
      + loop3cfgShortTable.numWinA * loop3cfgShortTable.numWinB
        * 2 ^ (2 * loop3cfgShortTable.w3) ≤ loop3cfgShortTable.tableLen) ∧
    -- … the corrected bound is NOT …
    ¬ (loop3cfgShortTable.tOff
        + (loop3cfgShortTable.numWinA * loop3cfgShortTable.numWinB + 1)
          * 2 ^ (2 * loop3cfgShortTable.w3) ≤ loop3cfgShortTable.tableLen) ∧
    -- … and the layout is therefore refused
    ¬ loop3cfgShortTable.Valid ∧
    -- … while the last step really does read up to row 575
    loop3cfgShortTable.stepTOff 3 1 + 2 ^ (2 * loop3cfgShortTable.w3) = 576 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★★ …and the fixed layout accepts it, so the clause is not merely restrictive. -/
theorem loop3cfg_table_is_tight :
    loop3cfg.tableLen = (loop3cfg.numWinA * loop3cfg.numWinB + 1) * 2 ^ (2 * loop3cfg.w3) := by
  decide

/-! ## §21. ★★★★★ THE READOUT FAMILY gets its first obligation

Five gadgets had ZERO coverage.  `Spec` §24 gives them the one obligation that is both load-bearing and
statable at this tier: the live measurement RECORD must survive the kickback adder, whose internal
measurements write UNSHIFTED classical slots.

★ The file states this in PROSE at `:1543-1568` and `:1258-1261`, and pins `gradBase = 0` for it, but has
no clause.  These gates are that clause. -/

/-- ★★★★★ THE RECORD SURVIVES THE KICKBACK ADDER, at the shipped layout: `expBase = 76`, the adder's
top slot is `71`, margin `5`. -/
theorem readout_record_survives :
    ¬ shippedReadout.adderSlots.Collides shippedReadout.recordSlots ∧
    shippedReadout.expBase = 76 ∧
    shippedReadout.expBase - shippedReadout.adderSlots.slot 23 = 5 :=
  ⟨shippedReadout_record_survives, shippedReadout_numbers.1, shippedReadout_numbers.2.2⟩

/-- ★★★★★ AND IT BREAKS IF THE GRADIENT IS MOVED OFF WIRE 0 — the alternative `:1567` calls "not a
matter of taste".  Because `Circ.embed` does not shift slots, the slot set does NOT move with the
register, so the adder's writes land on the record.  The collision is exhibited, not merely unproven. -/
theorem readout_breaks_if_gradient_moved :
    ¬ readoutGradientOnTop.Valid ∧
    readoutGradientOnTop.adderSlots.Collides readoutGradientOnTop.recordSlots :=
  ⟨readoutGradientOnTop_not_valid, readoutGradientOnTop_really_collides⟩

/-- ★★★★ …and a WIDTH control: at `gradBits + 2` bits the adder's top slot is `77 > 76` and the clause
fails.  So the safety bounds the kickback WIDTH too, not just the base. -/
theorem readout_width_is_bounded :
    ¬ readoutTooWide.Valid ∧ readoutTooWide.adderSlots.slot 25 = 77 :=
  ⟨readoutTooWide_not_valid, readoutTooWide_top_slot⟩

/-! ## §22. ★★★★★ GADGET 5 — `gLoop4Step`'s TIER-2 COLUMN

`Spec` §25 instantiated.  ★ No vent field, same as gadget 4 and for the same reason: §16's census
refutes the vent site in this very gadget. -/

/-- A concrete `gLoop4Step` layout.  `w4 = 3` so the split pair is `2 + 4 = 6` against a `2^3 = 8`
product register; `f = 4` so the keystone frame is `18`; the step reads TWO cubes, `2 · 8 = 16` rows. -/
def cfg4 : LoopFourStepCfg :=
  { w4 := 3, f := 4, numWin := 2, resLogical := 6
    res  := ⟨0, 6, 3⟩          -- 6 value bits, span [0,16)
    acc  := ⟨16, 18, 1⟩        -- 3*(f+2) = 18 wires [16,34)
    addr := ⟨34, 3, 1⟩         -- w4 wires
    pp   := ⟨37, 8, 1⟩         -- 2^w4 = 8 rows
    tOff := 0
    tableLen := 16 }

theorem cfg4_valid : cfg4.Valid := by decide

/-- ★★ TIGHT at four clauses: the window capacity, the keystone frame, the product register and the
two-cube table are all at their minimum. -/
theorem cfg4_is_tight :
    cfg4.numWin * cfg4.w4 = cfg4.resLogical ∧
    cfg4.acc.count = 3 * (cfg4.f + 2) ∧
    cfg4.pp.count = 2 ^ cfg4.w4 ∧
    cfg4.tableLen = 2 * 2 ^ cfg4.w4 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### ★★★ THE OBLIGATIONS, at the witness -/

/-- ★★★★★ THE VENT'S SPLIT PAIR FITS the product register — the obligation the `2 ≤ w4` clause exists
for.  At `w4 = 3`: `2 + 4 = 6 ≤ 8`. -/
theorem cfg4_split_pair_fits :
    2 ^ (cfg4.w4 / 2) + 2 ^ (cfg4.w4 - cfg4.w4 / 2) ≤ cfg4.pp.count :=
  LoopFourStepCfg.split_pair_in_pp cfg4 cfg4_valid

/-- ★★ …and the two halves abut exactly, so the vent's band is contiguous. -/
theorem cfg4_halves_abut : cfg4.ppHigh.base = cfg4.pp.base + cfg4.ppLow.count :=
  LoopFourStepCfg.split_halves_abut cfg4

theorem cfg4_windows_contained (j x : Nat) (hj : j < cfg4.numWin)
    (hx : (cfg4.res.window cfg4.w4 j).Mem x) : cfg4.res.Mem x :=
  LoopFourStepCfg.window_in_res cfg4 cfg4_valid j x hj hx

theorem cfg4_acc_covers_keystone :
    CalleeFootprint.Covers cfg4.acc.count cfg4.accCallees :=
  LoopFourStepCfg.acc_covers_keystone cfg4 cfg4_valid

theorem cfg4_no_aliasing {x : Nat} (haddr : cfg4.addr.Mem x) : ¬ cfg4.res.Mem x :=
  LoopFourStepCfg.no_aliasing cfg4 cfg4_valid haddr

theorem cfg4_two_cubes_fit :
    cfg4.tOff + 2 ^ cfg4.w4 ≤ cfg4.tableLen ∧
    cfg4.tOff + 2 ^ cfg4.w4 + 2 ^ cfg4.w4 ≤ cfg4.tableLen :=
  LoopFourStepCfg.two_cubes_fit cfg4 cfg4_valid

/-! ### ★★★★★ THE LEAN GADGET IS REFUSED AT THE RSA PARAMETER SET

`w4 = 5`, `W4 = 5`, `Q_residue` holding `ell+1 = 22` value bits — so a FIXED-WIDTH scan reads `25`
positions from a `22`-bit register.  Same defect `WinScan`/`rsaScan4` models, now a clause of a gadget
config.

⚠⚠ ATTRIBUTION, because the earlier wording here invited the wrong reading.  The PAPER's python takes
`Q_residue[j*window4:][:window4]` (`Gidney2025Direct.lean:957`); a python slice TRUNCATES, so the paper's
last window is 2 bits wide and its parameters are SOUND.  The LEAN emits an unconditional `w4`-wide
`cxCascade` (`:971`), and that is what this clause refuses.

⇒ The finding is about the TRANSCRIPTION dropping the truncation.  The repair belongs in the Lean. -/

/-- The paper's RSA-2048 loop4 parameters, with an otherwise-valid layout. -/
def rsaStep4 : LoopFourStepCfg :=
  { w4 := 5, f := 33, numWin := 5, resLogical := 22
    res  := ⟨0, 22, 3⟩         -- ell+1 = 22 value bits, span [0,64)
    acc  := ⟨64, 105, 1⟩       -- 3*(f+2) = 105 wires
    addr := ⟨169, 5, 1⟩
    pp   := ⟨174, 32, 1⟩       -- 2^5 rows
    tOff := 0
    tableLen := 64 }           -- 2 * 2^5

/-- ★★★★★ **REFUSED**, and by EXACTLY the window-containment clause (index 10) — every other clause,
including the keystone frame and the two-cube table, holds. -/
theorem rsaStep4_not_valid : ¬ rsaStep4.Valid := by decide

theorem rsaStep4_breaks_only_window_containment :
    rsaStep4.clauseVec.count false = 1 ∧
    rsaStep4.clauseVec.findIdx (· == false) = 10 := by decide

/-- ★★★★ …and the overrun is arithmetic, not a modelling artefact: a fixed-width scan reads
`W4·w4 = 25` positions from a `22`-position register, three too many.  (The paper's truncating slice reads
`22`.) -/
theorem rsaStep4_overrun_is_three :
    rsaStep4.numWin * rsaStep4.w4 = 25 ∧
    rsaStep4.resLogical = 22 ∧
    rsaStep4.numWin * rsaStep4.w4 - rsaStep4.resLogical = 3 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### ★★★★ NEGATIVE CONTROLS, isolated in the same increment -/

/-- `w4 = 1`: the vent's split pair would need THREE wires where the lookup band gives TWO. -/
def cfg4NarrowW4 : LoopFourStepCfg := { cfg4 with w4 := 1, addr := ⟨34, 1, 1⟩ }

/-- Product register one row short of the lookup width. -/
def cfg4SmallPP : LoopFourStepCfg := { cfg4 with pp := ⟨37, 7, 1⟩ }

/-- Accumulator band one wire short of the keystone frame. -/
def cfg4NarrowAcc : LoopFourStepCfg := { cfg4 with acc := ⟨16, 17, 1⟩ }

/-- One window too many — the synthetic form of the RSA overrun. -/
def cfg4Overrun : LoopFourStepCfg := { cfg4 with numWin := 3 }

/-- A table sized for ONE cube where the step reads two. -/
def cfg4OneCube : LoopFourStepCfg := { cfg4 with tableLen := 8 }

theorem cfg4NarrowW4_not_valid : ¬ cfg4NarrowW4.Valid := by decide
theorem cfg4SmallPP_not_valid : ¬ cfg4SmallPP.Valid := by decide
theorem cfg4NarrowAcc_not_valid : ¬ cfg4NarrowAcc.Valid := by decide
theorem cfg4Overrun_not_valid : ¬ cfg4Overrun.Valid := by decide
theorem cfg4OneCube_not_valid : ¬ cfg4OneCube.Valid := by decide

/-- ★★★★★ **EACH BREAKS EXACTLY ONE CLAUSE, AND FIVE DISTINCT ONES** — indices 0, 8, 9, 10, 12.
⚠ `cfg4Overrun` and `rsaStep4` share clause 10 deliberately: one is synthetic, the other is the paper's
actual parameter set, and keeping both records that the clause is not an artefact of an invented
configuration. -/
theorem loop4_controls_isolated :
    (cfg4NarrowW4.clauseVec.count false = 1 ∧
     cfg4NarrowW4.clauseVec.findIdx (· == false) = 0) ∧
    (cfg4SmallPP.clauseVec.count false = 1 ∧
     cfg4SmallPP.clauseVec.findIdx (· == false) = 8) ∧
    (cfg4NarrowAcc.clauseVec.count false = 1 ∧
     cfg4NarrowAcc.clauseVec.findIdx (· == false) = 9) ∧
    (cfg4Overrun.clauseVec.count false = 1 ∧
     cfg4Overrun.clauseVec.findIdx (· == false) = 10) ∧
    (cfg4OneCube.clauseVec.count false = 1 ∧
     cfg4OneCube.clauseVec.findIdx (· == false) = 12) := by decide

theorem cfg4_clauses_all_true : cfg4.clauseVec.count false = 0 := by decide

/-- ★★★★★ THE SPLIT-PAIR BOUND IS TIGHT — it holds from `w4 = 2` up and fails at `1` and `0`, so
`2 ≤ w4` is exactly the right clause and not a conservative one. -/
theorem split_pair_bound_is_tight :
    (2 ^ (2 / 2) + 2 ^ (2 - 2 / 2) ≤ 2 ^ 2) ∧
    ¬ (2 ^ (1 / 2) + 2 ^ (1 - 1 / 2) ≤ 2 ^ 1) ∧
    ¬ (2 ^ (0 / 2) + 2 ^ (0 - 0 / 2) ≤ 2 ^ 0) :=
  ⟨by decide, split_pair_fails_below_two.1, split_pair_fails_below_two.2⟩

end FormalRV.Shor.ProgramAdapters.Gidney2025.Layout

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_exp_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_addend_wires
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_addend_span
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_footprint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.rowsInTable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgFlatDlog_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgShortTable_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_rowsInTable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.addressesInLayout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.addressesBelowFootprint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.noAliasing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgAlias_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgAlias_really_aliases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgEmptyPP_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_addressesInLayout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_addressesBelowFootprint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_noAliasing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_footprint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_winW_ge_two
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_addressesInLayout
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_addressesBelowFootprint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_noAliasing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_rowsInTable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.flagReadOnly
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.widthsNest
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.flagInSubBand
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_flag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_widths
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_flagReadOnly
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_widthsNest
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_flagInSubBand
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepAtFloor_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepAtFloor_certifiable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepBelowFloor_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepOverflow_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepOverflow_threshold_truncates
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.embedded_adders_collide_on_slots
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.embedded_adders_wires_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.grad4_isDescending
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.grad4_endpoints
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.grad4_ascending_refuted
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2_family_coNested
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.unloop2_family_nested
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.empty_constant_writes_nothing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.split_covers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepTooNarrow_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.narrow_adder_escapes_band
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.width_two_contains_adder
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_load_at_minimum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgAlias_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgEmptyPP_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgFlatDlog_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgShortTable_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepBelowFloor_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepTooNarrow_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepOverflow_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.every_control_breaks_exactly_one_clause
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.controls_hit_distinct_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepAtFloor_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg1_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg2_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgAlias_not_valid_via_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfgFlatDlog_not_valid_via_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepTooNarrow_not_valid_via_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepThresholdTooBig_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepThresholdTooBig_inverse_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_constants_invert
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_wide_constants_invert
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepThresholdTooBig_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_iters
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_schedules
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_schedule_is_reverse
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_widths_wide_enough
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_all_steps_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_inverts_at_every_iteration
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_inverts_forall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_families_meet
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_frames_shrink
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgNarrow_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgNarrow_reaches_width_one
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgFatModulus_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgFatModulus_inverse_degenerates
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgEmpty_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgEmpty_really_empty
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loopCfgZeroModulus_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop_controls_isolated
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2cfg_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop_controls_cover_every_clause
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step_controls_cover_every_clause
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepZeroModulus_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepZeroModulus_clauses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step_controls_cover_every_clause_complete
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.defect13_is_a_fitsWidth_instance
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.repaired_constant_is_faithful
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_generic_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.stepThresholdTooBig_via_generic
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.threeCopies_all_write_slot_zero
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.threeCopies_slot_zero_not_live
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.threeCopies_adjacent_is_live
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.adderSlots_lost_across_any_gap
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_needs_three_k_plus_two
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_layout_has_margin
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.gadgets_one_to_three_unaffected
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.step1_flag_stays_in_its_own_band
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_last_window_overruns
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_escapes_into_q_helper
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_defect_invisible_at_small_config
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_escape_is_exactly_on_the_boundary
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.logical_and_band_obligations_differ
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_overrun_is_three_positions_one_wire
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.vent_sites_four_of_five_red
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.vent_obligation_is_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.vent_disjoint_intervening_is_green
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cleanup_vent_is_an_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.vent_causes_need_both_rules
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_and_comparator_agree
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_frame_is_exactly_k_plus_two
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop1_frame_needs_two
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop1_frame_fails_at_one
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop2Step_frame_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.frame_and_flag_obligations_are_independent
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_primes_satisfy_the_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.clause13_is_automatic
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_step_and_loop_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_step_constants_invert
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_loop_all_steps_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_loop_inverts_at_every_iteration
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.real_primes_margin
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.truncation_is_benign
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.underflow_is_the_defect
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.fitting_pair_is_inverse
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_and_comparator_are_the_same_wire
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.keystone_and_comparator_collide_on_the_branch_slot
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.carry_release_red_powerproduct_green
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.mz_is_not_gidneys_measured_uncompute
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.release_repair_needs_both_halves
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.every_carry_release_fails_and_the_check_can_pass
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cleanup_vent_repair_verified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cleanup_vent_fix_is_minimal
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.vent_census_after_the_repair
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_addr_halves
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_halves_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_halves_cover
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_dlog_windows_contained
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_res_windows_contained
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_help_covers_keystone
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_no_aliasing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_addr_disjoint_from_help
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3NarrowHelp_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3SmallPP_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3ShortTable_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3AddrWrongWidth_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3FlatDlog_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3AliasAddr_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3TooFewWindows_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3_controls_isolated
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg3AliasAddr_really_aliases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_rounds
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_swap_operands
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_swap_congruent
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_swap_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_all_steps_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_cube_map
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_unread_cubes
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3_short_table_shows_the_off_by_one_cube
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop3cfg_table_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.readout_record_survives
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.readout_breaks_if_gradient_moved
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.readout_width_is_bounded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_split_pair_fits
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_halves_abut
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_windows_contained
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_acc_covers_keystone
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_no_aliasing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_two_cubes_fit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.rsaStep4_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.rsaStep4_breaks_only_window_containment
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.rsaStep4_overrun_is_three
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4NarrowW4_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4SmallPP_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4NarrowAcc_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4Overrun_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4OneCube_not_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.loop4_controls_isolated
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.cfg4_clauses_all_true
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Layout.split_pair_bound_is_tight
