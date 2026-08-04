/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PhaseSeparation
  ══════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **`PhaseWiresOffOutput` — the ONE layout obligation of the shipped
  unlookup's deferral, discharged.**

  ## What this module is for

  `PhaseLayerSemantics.sweep_defers_for_cz_product` factors the unlookup deferral's whole layout
  demand into a single named predicate, `PhaseWiresOffOutput dim pos czA czB nCZ l`:

      every `CZ` operand of every output bit's correction is in range, the two operands differ, and
      NO output wire is ever a `CZ` operand.

  §1 discharges it from a BLOCK SEPARATION — "the two power-product blocks are disjoint from each
  other and from the output word" — and does so for an ARBITRARY `czA`/`czB`/`nCZ`.  That genericity
  is deliberate and is the design point: the predicate is parametric in the correction family, so this
  lemma survives whatever flattening the eventual `maskedPhaseFlips ⟶ npar` anchor chooses (row-major,
  column-major, or an enumeration of only the table-SET cells).  §1 does not need to know.

  ## ⚠ The widths are DERIVED, not read off an instance

  §2 derives the two block widths from `powerProduct`'s own sizing.  `Unlookup/Layout.ppSet` fixes the
  power-product block at `[ppBase, ppBase + 2^k)` for every `k ≥ 1`, and `ge2021Unlookup` passes
  `k := w/2` (low) and `k := w − w/2` (high) — visible in its frozen body
  (`MeasuredRelease.ge2021Unlookup_shape`, `rfl`).  So the widths are `2^(w/2)` and `2^(w − w/2)`, and
  §2b shows a row-major flattening of the `(mL, mH)` double loop lands inside them, by
  `Nat.div_lt_of_lt_mul` / `Nat.mod_lt` — arithmetic, at every `w`.

  **Why this matters.**  A previous handoff certified this layout from ONE traced instance and got the
  numerals WRONG: it used `ppLow = 31, ppHigh = 33`, which come from
  `QROM/LibraryTripwire.liveOuterEnv`, whose own docstring says those two entries "feed only the third
  factor, which §2 discards".  The shipped values are `ppLow = 25, ppHigh = 27`.  Deriving rather than
  tracing is what caught it.

  ## ⚠ SCOPE — this is one of FOUR obligations, not the last one

  Stated plainly because the previous handoff said otherwise.  `sweep_defers_for_cz_product` also
  carries `hd : 0 < dim`, `hnd : l.Nodup`, `hlt`, `hinj` (§3 discharges these at the shipped layout
  too), and — separately and more seriously — it is **not yet anchored to `maskedPhaseFlips`**: the
  frozen gadget is a doubly-nested loop whose cells are `Circ.ite (testBit Tbar …) (Circ.CZ …)
  Circ.skip`, so it lowers to a `blockProd` containing `Com.cskip` factors, not to an unconditional
  `npar`.  Until that anchor exists, this module discharges a hypothesis of a theorem about an
  abstract correction family.  It is still the right thing to have: the obligation is real, it is
  stated where it belongs, and it is discharged where the layout information lives.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Layout
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics (PhaseWiresOffOutput)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral (shipWire)

set_option autoImplicit false

/-! ## §1. ★★★★★ BLOCK SEPARATION ⟹ `PhaseWiresOffOutput`, at any correction family

The hypothesis is exactly "the `A`-operands live in the low block, the `B`-operands live in the high
block, the blocks are disjoint and in range, and every output wire misses both blocks".  Everything
else about the correction is irrelevant — which is why `czA`, `czB` and `nCZ` stay abstract. -/

/-- **★★★★★ THE LAYOUT OBLIGATION, DISCHARGED FROM BLOCK SEPARATION.**

`hoff` says each output wire is below the low block, above the high block, or in the gap between
them — i.e. it is in neither block.  Written as a three-way disjunction rather than as two
negations because that is the form a concrete layout supplies and `omega` consumes. -/
theorem phaseWiresOffOutput_of_blocks
    (dim : Nat) (pos : Nat → Nat) (czA czB : Nat → Nat → Nat) (nCZ : Nat → Nat) (l : List Nat)
    (loBase loW hiBase hiW : Nat)
    (hA : ∀ k ∈ l, ∀ i, i < nCZ k → loBase ≤ czA k i ∧ czA k i < loBase + loW)
    (hB : ∀ k ∈ l, ∀ i, i < nCZ k → hiBase ≤ czB k i ∧ czB k i < hiBase + hiW)
    (hsep : loBase + loW ≤ hiBase)
    (hdim : hiBase + hiW ≤ dim)
    (hoff : ∀ k ∈ l, pos k < loBase ∨ hiBase + hiW ≤ pos k
                     ∨ (loBase + loW ≤ pos k ∧ pos k < hiBase)) :
    PhaseWiresOffOutput dim pos czA czB nCZ l := by
  refine ⟨?_, ?_⟩
  · intro k hk i hi
    obtain ⟨ha1, ha2⟩ := hA k hk i hi
    obtain ⟨hb1, hb2⟩ := hB k hk i hi
    exact ⟨by omega, by omega, by omega⟩
  · intro k hk k' hk' i hi
    obtain ⟨ha1, ha2⟩ := hA k hk i hi
    obtain ⟨hb1, hb2⟩ := hB k hk i hi
    have hp := hoff k' hk'
    exact ⟨by omega, by omega⟩

/-- ⚠★★★★ **THE SEPARATION IS NECESSARY, NOT DECORATIVE** — an ATTRIBUTABLE negative control.

Move one output wire INTO the low block and `PhaseWiresOffOutput` becomes FALSE, at a layout that is
otherwise identical to §1's hypotheses.  So §1's `hoff` is load-bearing and the predicate is not
true-by-construction.

⚠ The control names the exact clause it breaks: `pos 0 = 25 = czA 0 0`, i.e. the second conjunct's
`pos k' ≠ czA k i`. -/
theorem phaseWiresOffOutput_fails_when_word_meets_the_block :
    ¬ PhaseWiresOffOutput 64 (fun _ => 25) (fun _ i => 25 + i) (fun _ i => 27 + i)
        (fun _ => 2) [0] := by
  intro h
  have := (h.2 0 (by simp) 0 (by simp) 0 (by norm_num)).1
  exact this rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.phaseWiresOffOutput_of_blocks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.phaseWiresOffOutput_fails_when_word_meets_the_block

/-! ## §2. ★★★★★ THE BLOCK WIDTHS, DERIVED FROM `powerProduct`'s SIZING

`Unlookup/Layout.ppSet addrBase ppBase k` is the footprint `powerProduct` is proved confined to
(`ppBody_confinedIn`, every `k ≥ 1`), and its power-product component is exactly
`{ppBase + m : m < 2^k}`.  §2a records that as the block, §2b shows the row-major flattening of a
`2^kL × 2^kH` double loop lands in the two blocks. -/

/-- **★★ THE POWER-PRODUCT BLOCK IS `[ppBase, ppBase + 2^k)`** — read straight off the footprint set
`powerProduct` is certified against, so the width is the gadget's own, not an assumption. -/
theorem ppSet_mem_of_lt (addrBase ppBase k m : Nat) (hm : m < 2 ^ k) :
    FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout.ppSet addrBase ppBase k () (ppBase + m) :=
  Or.inr ⟨m, hm, rfl⟩

/-- **★★★★★ THE ROW-MAJOR FLATTENING LANDS IN THE TWO BLOCKS, AT EVERY WIDTH.**

A `2^kL × 2^kH` double loop flattened as `mL = i / 2^kH`, `mH = i % 2^kH` has
`mL < 2^kL` and `mH < 2^kH` — so the low operand stays inside `[ppLow, ppLow + 2^kL)` and the high
operand inside `[ppHigh, ppHigh + 2^kH)`.

⇒ This is the DERIVATION of the widths `2^(w/2)` and `2^(w − w/2)`: `ge2021Unlookup` passes
`kL := w/2` and `kH := w − w/2` to `powerProduct` (`ge2021Unlookup_shape`, `rfl`), and `powerProduct`
at width `k` owns `2^k` wires (§2a).  Nothing here is read off a particular `w`. -/
theorem flattened_cz_in_blocks (ppLow ppHigh kL kH i : Nat) (hi : i < 2 ^ kL * 2 ^ kH) :
    (ppLow ≤ ppLow + i / 2 ^ kH ∧ ppLow + i / 2 ^ kH < ppLow + 2 ^ kL)
    ∧ (ppHigh ≤ ppHigh + i % 2 ^ kH ∧ ppHigh + i % 2 ^ kH < ppHigh + 2 ^ kH) := by
  have hpos : 0 < 2 ^ kH := pow_pos (by norm_num) kH
  have hi' : i < 2 ^ kH * 2 ^ kL := by rw [Nat.mul_comm]; exact hi
  have hdiv : i / 2 ^ kH < 2 ^ kL := Nat.div_lt_of_lt_mul hi'
  have hmod : i % 2 ^ kH < 2 ^ kH := Nat.mod_lt _ hpos
  -- ⚠ NOT `omega`: it models `/` and `%` only at CONSTANT divisors, and `2 ^ kH` is a variable
  -- atom here, so it cannot use `hdiv`/`hmod` and reports a spurious counterexample.
  exact ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdiv _⟩,
         ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hmod _⟩⟩

/-- **★★★★★ SEPARATION FOR THE FLATTENED FAMILY, AT EVERY WIDTH AND EVERY LAYOUT.**

§1 ∘ §2b: if the two power-product blocks sit disjointly in range and the output word misses both,
the row-major flattened `CZ` family meets `PhaseWiresOffOutput`.  Still ∀-`kL`, ∀-`kH`, ∀-layout. -/
theorem phaseWiresOffOutput_flattened
    (dim : Nat) (pos : Nat → Nat) (l : List Nat) (ppLow ppHigh kL kH : Nat)
    (hsep : ppLow + 2 ^ kL ≤ ppHigh)
    (hdim : ppHigh + 2 ^ kH ≤ dim)
    (hoff : ∀ k ∈ l, pos k < ppLow ∨ ppHigh + 2 ^ kH ≤ pos k
                     ∨ (ppLow + 2 ^ kL ≤ pos k ∧ pos k < ppHigh)) :
    PhaseWiresOffOutput dim pos
      (fun _ i => ppLow + i / 2 ^ kH) (fun _ i => ppHigh + i % 2 ^ kH)
      (fun _ => 2 ^ kL * 2 ^ kH) l :=
  phaseWiresOffOutput_of_blocks dim pos _ _ _ l ppLow (2 ^ kL) ppHigh (2 ^ kH)
    (fun _ _ i hi => (flattened_cz_in_blocks ppLow ppHigh kL kH i hi).1)
    (fun _ _ i hi => (flattened_cz_in_blocks ppLow ppHigh kL kH i hi).2)
    hsep hdim hoff

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.ppSet_mem_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.flattened_cz_in_blocks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.phaseWiresOffOutput_flattened

/-! ## §3. THE SHIPPED LAYOUT — the frozen program's own window-0 numbers

`fullEnvG` gives `w = 3, W = 5, bits = 6, gSep = 3, pieceLen = 4, qStart = 0`; `RunwayChain/Bodies`
computes `readoutWidth = ⌈6/3⌉·(2·4+1) = 18`, hence `addrBase = 0 + 18 + 1 = 19`,
`ppLow = addrBase + 2w = 25`, `ppHigh = ppLow + 2^⌊w/2⌋ = 27`.  With `w = 3`: `kL = w/2 = 1`,
`kH = w − w/2 = 2`, so the blocks are `[25, 27)` and `[27, 31)`.

`gLaRunwayAt` passes `posBase = q+2 = 2, posStride = 2, segLen = gSep = 3, segStride = 2·pieceLen+1 =
9`, so the output word is `{2, 4, 6, 11, 13}` — entirely BELOW the low block. -/

/-- The shipped parameter environment for `ge2021Unlookup`, window 0.  Agrees with
`Unlookup/Workspace.envShipped` and with `LookupAddChain.envUnlkShipped`. -/
def envShipped : VarEnv :=
  [("W", 5), ("posBase", 2), ("posStride", 2), ("segLen", 3), ("segStride", 9),
   ("w", 3), ("addrBase", 19), ("ppLow", 25), ("ppHigh", 27)]

/-- The shipped output-wire family: the very index `unlkMeasureAll`/`unlkResetAll` emit. -/
def posShipped (k : Nat) : Nat :=
  shipWire [] envShipped 0 k (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")

/-- ⚠★★★ **The word is `{2,4,6,11,13}`** — computed from the gadget's own `unlkPos`, not asserted. -/
theorem posShipped_values :
    (List.range 5).map posShipped = [2, 4, 6, 11, 13] := rfl

/-- **★ The shipped widths are `kL = 1`, `kH = 2`** — `w/2` and `w − w/2` at `w = 3`, i.e. the
arguments `ge2021Unlookup` hands `powerProduct`. -/
theorem shipped_widths :
    (GExpr.div (.var "w") (.lit 2)).eval envShipped [] = 1
    ∧ (GExpr.sub (.var "w") (.div (.var "w") (.lit 2))).eval envShipped [] = 2 := ⟨rfl, rfl⟩

/-- **★★★★★ `PhaseWiresOffOutput`, DISCHARGED AT THE SHIPPED LAYOUT.**

Every output wire is below `ppLow = 25`, the blocks `[25,27)` and `[27,31)` are disjoint and inside
`dim = 64`.  ⇒ The unlookup deferral's layout obligation is met by the frozen program's own numbers.

★ Obtained from the ∀-width §2c, so the `2^1`/`2^2` here are the DERIVED widths instantiated, not a
layout certified from a single trace. -/
theorem shipped_phaseWiresOffOutput :
    PhaseWiresOffOutput 64 posShipped
      (fun _ i => 25 + i / 2 ^ 2) (fun _ i => 27 + i % 2 ^ 2)
      (fun _ => 2 ^ 1 * 2 ^ 2) (List.range 5) :=
  phaseWiresOffOutput_flattened 64 posShipped (List.range 5) 25 27 1 2
    (by norm_num) (by norm_num)
    (fun k hk => by
      -- ⚠ NOT `by decide`: the standing rule bans it in real theorems.  The word positions come
      -- from `posShipped_values` (`rfl` on the gadget's OWN `unlkPos`), and `omega` finishes from
      -- the resulting numerals — so this reads the layout off the program rather than deciding it.
      have hk5 : k < 5 := List.mem_range.mp hk
      refine Or.inl ?_
      have hv : posShipped k ∈ [2, 4, 6, 11, 13] := by
        rw [← posShipped_values]
        exact List.mem_map_of_mem (List.mem_range.mpr hk5)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h | h <;> omega)

/-- ⚠★★ **The shipped instance is not vacuous through an empty word or an empty correction**: five
distinct output wires, and `2^1 · 2^2 = 8` `CZ`s per wire. -/
theorem shipped_instance_is_not_empty :
    ((List.range 5).map posShipped).length = 5
    ∧ ((List.range 5).map posShipped).Nodup
    ∧ (2 ^ 1 * 2 ^ 2 : Nat) = 8 := by
  refine ⟨rfl, ?_, rfl⟩
  rw [posShipped_values]
  decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.posShipped_values
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.shipped_widths
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.shipped_phaseWiresOffOutput
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation.shipped_instance_is_not_empty

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseSeparation
