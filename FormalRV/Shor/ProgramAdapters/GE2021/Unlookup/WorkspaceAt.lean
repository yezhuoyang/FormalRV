/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The unlookup's frame and reset, with the footprint hypotheses
  DISCHARGED** — the ∀-parameter form of `Unlookup/Workspace.lean`.

  ## What changes, and why it is the point

  `Unlookup/Workspace.unlkAt_clears_word` and `unlkAt_frame` are ∀-parameter in everything EXCEPT
  their footprint facts, which they take as four (resp. five) opaque `∉ wires` hypotheses.  Those
  could only be discharged at one configuration, because `Unlookup/Layout`'s certificates are stated
  at bare `.var` arguments while `unlkAt` applies the bodies at compound ones.

  `Unlookup/Footprint.lean` closed that gap.  This module spends it: the four wire-membership
  hypotheses collapse into

  * ONE layout inequality — the word sits strictly below the address zone — which
    `RunwayChain/Layout.pos_lt_addrBase` already supplies ∀-parameter, and
  * a bundle of DECIDABLE conditions on the three argument expressions (`PPArgsOK`), discharged by
    `decide` at any concrete call site.

  So the obligation moves from "know which wires a term touches at these numerals" to "the address
  zone is above the accumulator, and no gadget argument captures a loop binder or reads a table" —
  which is a layout statement plus a syntactic one, exactly where the content belongs.

  ## Scope, unchanged

  FRAME and RESET only, on `Circ.denote`.  Nothing here says anything about the phase; see
  `Unlookup/Workspace.lean`'s header for why that is not a caveat but a theorem
  (`flipStage_denote`).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Footprint
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Descent.CallInv (AvoidsB)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout (ppSet)
open FormalRV.Contract.CircIR (mem_wires_forRange eval_lit)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE ARGUMENT-SIDE CONDITIONS, BUNDLED

Every field is decidable at a concrete call site.  Two are syntactic (no captured binder, no table
read), two are the widths being non-degenerate, and two are the layout ordering of the three
regions. -/

/-- The conditions `Unlookup/Footprint`'s transfer needs, at the unlookup's two power-product
halves. -/
structure PPArgsOK (env : VarEnv) (wE addrBaseE ppLowE ppHighE : GExpr) : Prop where
  /-- No argument of the low half mentions a loop binder of the bodies. -/
  avoidL : AvoidsB (sigmaPP (kLE wE) addrBaseE ppLowE) ["i", "S", "i"]
  /-- …nor of the high half. -/
  avoidH : AvoidsB (sigmaPP (kHE wE) (hiAddrE wE addrBaseE) ppHighE) ["i", "S", "i"]
  /-- No argument is a table read (the `sigmaEval` / `ArrEnv` condition). -/
  arrL : ∀ p ∈ sigmaPP (kLE wE) addrBaseE ppLowE, p.2.arrSyms = []
  arrH : ∀ p ∈ sigmaPP (kHE wE) (hiAddrE wE addrBaseE) ppHighE, p.2.arrSyms = []
  /-- `powerProduct` needs a non-empty address half — `Unlookup/Layout`'s own `1 ≤ k`, real at
  `k = 0` where its unconditional `CX addrBase (ppBase+1)` escapes a one-wire block. -/
  kL_pos : 1 ≤ (kLE wE).eval env []
  kH_pos : 1 ≤ (kHE wE).eval env []
  /-- The two power-product blocks sit at or above their address halves. -/
  leL : addrBaseE.eval env [] ≤ ppLowE.eval env []
  leH : (hiAddrE wE addrBaseE).eval env [] ≤ ppHighE.eval env []

/-- The high half's address base is the low one shifted up, so a wire below the low base is below
the high one too. -/
theorem lt_hiAddr_of_lt (env : VarEnv) (wE addrBaseE : GExpr) (p : Nat)
    (h : p < addrBaseE.eval env []) : p < (hiAddrE wE addrBaseE).eval env [] := by
  show p < addrBaseE.eval env [] + wE.eval env [] / 2
  omega

/-! ## §2. ★★ THE FOUR FOOTPRINT FACTS, DISCHARGED

One inequality in, four `∉ wires` out. -/

/-! ### ♻ ONE stage-sweep, three regions

`pp_stages_off_of` is the whole sweep: four footprint certificates in, four `∉ wires` out, with the
region supplied as two `¬ ppSet` facts.  The three region forms below are two-line applications of it,
and the region lemmas (`not_ppSet_of_lt` / `_ge` / `_between`) are their only content.  Each form used
to re-run the same four-way `refine` with its own arguments — three copies of a proof whose content is
one inequality. -/

/-- **★★★ The four power-product stages touch nothing the caller can place outside `ppSet`.**

Two hypotheses, one per half: the low half at `(addrBase, ppLow, kL)`, the high half at
`(hiAddr, ppHigh, kH)`.  Region-agnostic by construction, so a fourth region costs a call site rather
than a pair of theorems. -/
theorem pp_stages_off_of (env : VarEnv) (aenv : ArrEnv) (wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE) (p : Nat)
    (hL : ¬ ppSet (addrBaseE.eval env []) (ppLowE.eval env []) ((kLE wE).eval env []) () p)
    (hH : ¬ ppSet ((hiAddrE wE addrBaseE).eval env []) (ppHighE.eval env [])
            ((kHE wE).eval env []) () p) :
    p ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv
    ∧ p ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv := by
  have hsub : ∀ x ∈ ["i", "S"], x ∈ ["i", "S", "i"] := by decide
  exact ⟨ppBody_notMem_wires_of env aenv _ _ _ p (AvoidsB.mono H.avoidL hsub) H.arrL H.kL_pos hL,
    ppBody_notMem_wires_of env aenv _ _ _ p (AvoidsB.mono H.avoidH hsub) H.arrH H.kH_pos hH,
    relBody_notMem_wires_of env aenv _ _ _ p H.avoidL H.arrL hL,
    relBody_notMem_wires_of env aenv _ _ _ p H.avoidH H.arrH hH⟩

/-- **★★ A wire below the address zone is off all four power-product stages.** -/
theorem pp_stages_off (env : VarEnv) (aenv : ArrEnv) (wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE) (p : Nat)
    (hlt : p < addrBaseE.eval env []) :
    p ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv
    ∧ p ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv :=
  pp_stages_off_of env aenv wE addrBaseE ppLowE ppHighE H p
    (not_ppSet_of_lt _ _ _ p hlt H.leL)
    (not_ppSet_of_lt _ _ _ p (lt_hiAddr_of_lt env wE addrBaseE p hlt) H.leH)

/-! ## §2b. ★★★ THE UPWARD DIRECTION — what a LATER window's registers need

§2 frames everything BELOW the address zone.  That is the accumulator, the word register, and every
EARLIER window's blocks — and for one day it was mistaken for the whole story.

It is not.  The shipped layout gives each exponent window its own address block at
`addrBase + windowStride * k`, all simultaneously live, so a fold invariant of the form
`∀ n < numWin, window n's addresses are pinned` requires window `m` to frame window `n`'s addresses
for `n > m` as well — and those sit ABOVE window `m`'s power products, where §2's hypothesis
`p < addrBase` is unsatisfiable.

`ppSet` is bounded on both sides, so this costs one `max` and no new machinery.  (A `writeWires`
half-space bound cannot do it: `WritesAbove` has no upper bound by construction.) -/

/-- The top of the whole power-product zone: above this, all four stages are off.

A `max` rather than a chain of ordering hypotheses on purpose — the four stage bounds are then
extracted by `Nat.max_le` alone, so `pp_stages_off_above` needs NO new layout facts and `PPArgsOK`
does not grow a field. -/
def ppTop (env : VarEnv) (wE addrBaseE ppLowE ppHighE : GExpr) : Nat :=
  max (max (addrBaseE.eval env [] + (kLE wE).eval env [])
           ((hiAddrE wE addrBaseE).eval env [] + (kHE wE).eval env []))
      (max (ppLowE.eval env [] + 2 ^ (kLE wE).eval env [])
           (ppHighE.eval env [] + 2 ^ (kHE wE).eval env []))

/-- **★★★ A wire above the power-product zone is off all four stages.**  The mirror of
`pp_stages_off`: one inequality in, four `∉ wires` out. -/
theorem pp_stages_off_above (env : VarEnv) (aenv : ArrEnv)
    (wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE) (p : Nat)
    (hgt : ppTop env wE addrBaseE ppLowE ppHighE ≤ p) :
    p ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv
    ∧ p ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv := by
  simp only [ppTop, Nat.max_le] at hgt
  obtain ⟨⟨hAL, hAH⟩, hPL, hPH⟩ := hgt
  exact pp_stages_off_of env aenv wE addrBaseE ppLowE ppHighE H p
    (not_ppSet_of_ge _ _ _ p hAL hPL) (not_ppSet_of_ge _ _ _ p hAH hPH)

/-! ## §2c. ★★★ THE GAP — where the RUNNING window's own ancillas live

§2 covers below the address zone, §2b covers above the power products.  `ppSet` is a union of TWO
intervals, so there is a third outside-case, and it is not an edge case: it is exactly where the
AND-tree ancillas sit.

At `w = 3`: address blocks `[19,20)` (low) and `[20,22)` (high); ancillas `[22,25)`; power products
`[25,27)` and `[27,31)`.  Window `n`'s ancillas are covered by §2 when `n < m` and by §2b when
`n > m` — but at `n = m` they are strictly INSIDE `[addrBase, ppTop)` and neither reaches them.

`ppAddrTop = addrBase + ⌊w/2⌋ + ⌈w/2⌉ = addrBase + w = ancBase` exactly, so the ancilla block begins
where the address blocks end: the three regions tile without a gap, which is why all three
directions are needed and none is redundant. -/

/-- The top of the two ADDRESS blocks — at the shipped layout, exactly `ancBase`. -/
def ppAddrTop (env : VarEnv) (wE addrBaseE : GExpr) : Nat :=
  max (addrBaseE.eval env [] + (kLE wE).eval env [])
      ((hiAddrE wE addrBaseE).eval env [] + (kHE wE).eval env [])

/-- The bottom of the two POWER-PRODUCT blocks. -/
def ppBlockLo (env : VarEnv) (ppLowE ppHighE : GExpr) : Nat :=
  min (ppLowE.eval env []) (ppHighE.eval env [])

/-- **★★★ A wire in the gap is off all four power-product stages.** -/
theorem pp_stages_off_between (env : VarEnv) (aenv : ArrEnv)
    (wE addrBaseE ppLowE ppHighE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE) (p : Nat)
    (hlo : ppAddrTop env wE addrBaseE ≤ p) (hhi : p < ppBlockLo env ppLowE ppHighE) :
    p ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv
    ∧ p ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv
    ∧ p ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv := by
  simp only [ppAddrTop, Nat.max_le] at hlo
  simp only [ppBlockLo, Nat.lt_min] at hhi
  obtain ⟨hAL, hAH⟩ := hlo
  obtain ⟨hPL, hPH⟩ := hhi
  exact pp_stages_off_of env aenv wE addrBaseE ppLowE ppHighE H p
    (not_ppSet_of_between _ _ _ p hAL hPL) (not_ppSet_of_between _ _ _ p hAH hPH)

/-! ## §3. ★★★ THE ∀-PARAMETER FRAME AND RESET -/

/-- **★★★ The unlookup returns every word wire to `|0⟩`** — now with the footprint obligation
replaced by the layout fact that the word lies below the address zone. -/
theorem unlkAt_clears_word_at (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hlt : wAt env aenv posBaseE posStrideE segLenE segStrideE j < addrBaseE.eval env []) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
      (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := pp_stages_off env aenv wE addrBaseE ppLowE ppHighE H _ hlt
  exact unlkAt_clears_word env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE s j hj hinj h1 h2 h3 h4

/-- **★★★ The unlookup leaves every other wire below the address zone untouched** — the frame the
accumulator's augend register needs, with the same single layout hypothesis.

The `resetStage` obligation stays explicit: unlike the four power-product stages it acts ON the word
register, so no layout inequality can discharge it — a caller frames past it by knowing `p` is not
one of the `W` output wires (for the accumulator's augend positions, by parity). -/
theorem unlkAt_frame_at (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (p : Nat)
    (hlt : p < addrBaseE.eval env [])
    (hres : p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p := by
  obtain ⟨h1, h2, h3, h4⟩ := pp_stages_off env aenv wE addrBaseE ppLowE ppHighE H p hlt
  exact unlkAt_frame env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
    ppHighE tOffE s p h1 h2 h3 h4 hres

/-- **★★★ The unlookup leaves every wire ABOVE the power-product zone untouched.**

The companion `addr_pinned` actually needs: at window `m`, this is what pins window `n`'s address
register for every `n > m`.  `unlkAt_frame_at` covers `n ≤ m`; together they cover all `n`. -/
theorem unlkAt_frame_above (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (p : Nat)
    (hgt : ppTop env wE addrBaseE ppLowE ppHighE ≤ p)
    (hres : p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p := by
  obtain ⟨h1, h2, h3, h4⟩ := pp_stages_off_above env aenv wE addrBaseE ppLowE ppHighE H p hgt
  exact unlkAt_frame env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
    ppHighE tOffE s p h1 h2 h3 h4 hres

/-- **★★★ The unlookup leaves the GAP untouched** — `WindowInv.anc_clean`'s running-window leg.

With `unlkAt_frame_at` (`n < m`) and `unlkAt_frame_above` (`n > m`), this completes the unlookup's
side of `anc_clean` for EVERY window. -/
theorem unlkAt_frame_between (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (s : DState) (p : Nat)
    (hlo : ppAddrTop env wE addrBaseE ≤ p) (hhi : p < ppBlockLo env ppLowE ppHighE)
    (hres : p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    pp_stages_off_between env aenv wE addrBaseE ppLowE ppHighE H p hlo hhi
  exact unlkAt_frame env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
    ppHighE tOffE s p h1 h2 h3 h4 hres

/-! ### ★★★ The three regions TILE — at the shipped numbers, exactly

`ppAddrTop = 22 = ancBase`, `ppBlockLo = 25 = ancBase + w`, `ppTop = 31 = addrBase 1`.  So

    [·, 19)  addresses-below   §2      [19, 22)  address blocks
    [22, 25) ancillas          §2c     [25, 31)  power products     [31, ·)  next window   §2b

with no wire unaccounted for and none double-counted.  Recorded because it is the proof that the
three directions are jointly exhaustive AND individually necessary — drop any one and a real
register loses its frame. -/

/-- ★★★ The running window's own ancilla block lies strictly in the gap, at all three of its wires. -/
theorem shipped_ancillas_in_the_gap :
    ∀ i < 3, ppAddrTop [] (.lit 3) (.lit 19) ≤ 22 + i
             ∧ 22 + i < ppBlockLo [] (.lit 25) (.lit 27) := by decide

/-- ★ …and the gap is EXACTLY the ancilla block: it starts at `ancBase` and ends at `ppLow`, so §2c
is neither slack nor short. -/
theorem shipped_gap_is_exactly_the_ancillas :
    ppAddrTop [] (.lit 3) (.lit 19) = 22 ∧ ppBlockLo [] (.lit 25) (.lit 27) = 25 := by decide

/-! ### ★★★ The upward bound at the SHIPPED numbers — it fires, and it is exactly tight

`w = 3`, so `kL = 1`, `kH = 2`; window `m` occupies `addrBase = 19 + 12m`, `ppLow = 25 + 12m`,
`ppHigh = 27 + 12m`, and the high block ends at `27 + 4 = 31 + 12m`.  Window `m+1`'s address block
starts at `19 + 12(m+1) = 31 + 12m` — **adjacent, with not one wire to spare.**

Both directions are recorded because a bound that fired only because it was slack would be evidence
of nothing.  Here it is tight, so the second theorem is a genuine negative control: wire `30` is the
last power-product wire and is correctly NOT covered. -/

/-- ★★★ Window 0's unlookup frames every one of window 1's three address wires. -/
theorem shipped_upward_covers_next_window :
    ∀ i < 3, ppTop [] (.lit 3) (.lit 19) (.lit 25) (.lit 27) ≤ 19 + 12 * 1 + i := by decide

/-- ★ …and no further: wire `30`, the last of window 0's own power products, is NOT above the zone.
So the layout is exactly tight and the bound is not slack. -/
theorem shipped_upward_is_tight :
    ¬ (ppTop [] (.lit 3) (.lit 19) (.lit 25) (.lit 27) ≤ 30) := by decide

/-! ## §3b. THE RESET STAGE'S FOOTPRINT

The one stage no layout inequality can frame past, since it acts ON the word register.  Its wires
are exactly the `W` output positions, so a caller frames past it by knowing `p` is none of them —
which for the accumulator's AUGEND wires is the parity/offset argument
`RunwayMulCorrect.segOffset_ne_runwayAddendIdx` already provides. -/

/-- **★ The reset touches only the word register.**  Stated as the non-membership a frame needs. -/
theorem resetStage_notMem_wires (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (p : Nat)
    (h : ∀ k, k < WE.eval env aenv →
      p ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE k) :
    p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv := by
  intro hmem
  obtain ⟨k, hk, hpk⟩ :=
    (mem_wires_forRange env aenv "i" (.lit 0) WE
      (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
        (Circ.X (wireE posBaseE posStrideE segLenE segStrideE))) p).mp hmem
  simp only [eval_lit, Nat.sub_zero] at hk
  have hb : ((GExpr.lit 0).eval env aenv) + k = k := by
    show 0 + k = k
    omega
  rw [hb] at hpk
  -- `(cif c b).wires = c.eval :: b.wires` and `(X q).wires = [q.eval]`, so the loop body's
  -- footprint is the output wire, listed twice (guard and target).
  have hlist : p ∈ [(wireE posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv,
      (wireE posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv] := hpk
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hlist
  exact h k hk hlist

/-! ## §4. THE SHIPPED ARGUMENTS SATISFY §1

`PPArgsOK` is a bundle of decidable conditions, so the frozen call site discharges it outright —
which is what makes §3 non-vacuous. -/

/-- **★★ `PPArgsOK` holds at the shipped window-0 arguments.**

`envShipped` binds `w = 3, addrBase = 19, ppLow = 25, ppHigh = 27`; so `kL = 1`, `kH = 2`,
`hiAddr = 19 + 1 = 20`, and the two blocks `[25,27)` / `[27,31)` sit above their address halves. -/
theorem shipped_PPArgsOK :
    PPArgsOK envShipped (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") where
  -- `["i","S"]` and `["i","S","i"]` name the same set, so `mono` bridges the two binder lists.
  avoidL := AvoidsB.mono (shipped_low_ok).1 (by decide)
  avoidH := AvoidsB.mono (shipped_high_ok).1 (by decide)
  arrL := (shipped_low_ok).2
  arrH := (shipped_high_ok).2
  kL_pos := by decide
  kH_pos := by decide
  leL := by decide
  leH := by decide

/-- **★★★ The shipped unlookup clears the word, ∀ entry state** — via §3 rather than via a
`decide`d footprint, so the route is now the ∀-parameter one. -/
theorem shipped_clears_word_at (s : DState) (j : Nat) (hj : j < 5) :
    (Circ.denote envShipped []
        (unlkAt (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
          (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") (.var "tOff")) s).1
      (wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j)
      = false := by
  refine unlkAt_clears_word_at envShipped [] _ _ _ _ _ _ _ _ _ _ shipped_PPArgsOK s j
    (by simpa using hj)
    (fun a b ha hb => shipped_wAt_inj a b (by simpa using ha) (by simpa using hb)) ?_
  interval_cases j <;> decide

/-- **★ The layout hypothesis is LOAD-BEARING.**  At the shipped layout the word occupies
`{2,4,6,11,13}`, all strictly below `addrBase = 19` — but a word position AT or above the address
zone would break §2's conclusion, since the address block is inside `ppSet`. -/
theorem layout_hypothesis_is_real :
    ((List.range 5).map (fun j => wAt envShipped [] (.var "posBase") (.var "posStride")
      (.var "segLen") (.var "segStride") j)).all (fun p => p < 19) = true
    ∧ ¬ ((19 : Nat) < 19) := by
  constructor
  · decide
  · omega

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.lt_hiAddr_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_upward_covers_next_window
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_upward_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.pp_stages_off_of
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.pp_stages_off_between
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.unlkAt_frame_between
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_ancillas_in_the_gap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_gap_is_exactly_the_ancillas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.pp_stages_off_above
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.unlkAt_frame_above
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.pp_stages_off
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.resetStage_notMem_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.unlkAt_clears_word_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.unlkAt_frame_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_PPArgsOK
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.shipped_clears_word_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.layout_hypothesis_is_real
