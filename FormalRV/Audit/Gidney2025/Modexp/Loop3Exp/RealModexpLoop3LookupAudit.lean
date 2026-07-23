/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3LookupAudit
  ==============================================================================
  GATE-LEVEL AUDIT (Gidney 2025, arXiv:2505.15917, technique B): should the
  loop3-BODY lookup address be `w3` (the tally / cost model) or `2*w3` (the
  shipped reference code)?  This file SETTLES that at the level of the repo's
  VERIFIED Toffoli cost law and quantifies the headline impact.  It is a
  standalone audit -- NOT wired into any aggregate root.

  ---------------------------------------------------------------------------
  THE DISCREPANCY (shipped artifacts).
  ---------------------------------------------------------------------------
  * VALUE-FAITHFUL body lookup = 2*w3.  The paper's reference implementation
    (detailed_example_code.py:193) reads each loop3 body lookup over a
    CONCATENATED `2*w3`-bit address `(Q_l1 << window3b) | Q_l0` -- the outer
    exponent window `Q_l1` (width w3) concatenated with the inner accumulator
    window `Q_l0` (width w3).  This matches Gidney's own windowed-exponentiation
    lookup cost `2^(we+wm)` (a Cartesian product of the two windows), and it
    matches the tally's OWN startup row, which correctly charges `2*w3`
    (grid_search/gidney2025_cost.py: startup lookup over `2*w3`).

  * TALLY / COST MODEL charge only w3.  The paper tally (main.tex:1059) and the
    repo cost model (grid_search/gidney2025_cost.py:47) charge the loop3 BODY
    lookups at address width `w3`, i.e. `2^w3 - 1` Toffoli per read.

  ---------------------------------------------------------------------------
  THE PROPOSED AMORTIZATION AND WHY IT FAILS (in this repo's cost law).
  ---------------------------------------------------------------------------
  One might hope to rescue `w3` by "sharing the exponent-window unary iteration
  across the inner acc-window loop" -- i.e. compute the `2^w3` unary indicators
  of the high window ONCE and reuse them for every inner read, so each inner
  read only pays for its own `w3` bits.  Within the repo's VERIFIED cost law
  this does NOT reduce the cost:

    `toffoli_unaryQROMAt : EGate.toffoli (unaryQROMAt pos W T ab ncb d ctrl base)
        = 2^d - 1`                                      (MeasUncomputeAt.lean)

  is WIDTH-ONLY: the merged-AND tree is Cartesian, the cost is `2^d - 1` where
  `d` is the TOTAL address width, and it depends ONLY on `d` -- not on the table
  `T`, the word count `W`, or the leaf positions `pos`.  There is (per a
  first-hand scope of MeasUncompute*/WindowedComposed*/ToffoliReproduction) NO
  repo primitive for a nested / partially-shared / controlled QROM that would
  let a `2*w3`-address read cost less than `2^(2*w3) - 1` by reusing a high
  window.  Theorem `bodyLookup_cost_is_width_only` below makes this precise:
  two reads with the SAME address width `d` but DIFFERENT tables/positions/words
  cost EXACTLY the same `2^d - 1` -- so two inner reads that "share the same
  high window" STILL each pay the full `2^(2*w3) - 1`.  A value-faithful loop3
  body lookup is therefore genuinely `2*w3` = `2^(2*w3) - 1` Toffoli.

  ---------------------------------------------------------------------------
  VERDICT: EXPLAINED -- Gidney's ACTUAL counting script charges `2*w3`; his
  6.5e9 headline is CORRECT; the printed tally CELL `w3` is a display artifact.
  ---------------------------------------------------------------------------
  Due-diligence UPDATE (2026-07-18): the earlier caveat -- "Gidney's UNSHIPPED
  cost script could differ" -- is now RESOLVED by obtaining and RUNNING it.  The
  code IS shipped, on Zenodo (DOI 10.5281/zenodo.15347487, `code.zip`, the
  `facto` package).  Its cost estimator `facto/algorithm/prep/_execution_config.py`
  `_estimate_cost_loop3` charges the loop3 BODY lookup at

      CostKey("init_lookup", {"N": 1 << (window3a + window3b), ...})  x  (W3-2)*W3

  i.e. `N = 2^(w3a + w3b) = 2^(2*w3)` -- the FULL concatenated address, NOT `w3`.
  Running the script at the RSA-2048 optimum (n=2048,l=21,s=8,w1=6,w3=3,w4=5)
  yields per-factoring `6,497,351,306` (= 6.497e9, the paper's 6.5e9), with the
  loop3/unloop3 breakdown showing `qrom[N=64]` (`64 = 2^(2*3)`).  It is validated
  against the real circuit (`estimates/_cost_config_tests.py::test_costs_loop3`).

  CONCLUSION.  Gidney's headline ALREADY charges the `2*w3` loop3-body lookup, so
  there is NO headline undercount.  The paper tally CELL (main.tex:1059, "Address
  Size w3") is a display simplification of the summary table (it prints one window
  width); the real cost computation uses `2^(w3a+w3b)`.  The repo's INDEPENDENT
  reimplementation (grid_search/gidney2025_cost.py) followed the printed cell and
  charged `w3` -- THAT reimplementation undercounts; Gidney's own script does not.
  The `..._w3_undercount_vs_valueFaithful` / `..._w3_reimplementation_gap` theorems
  below quantify the error a `w3`-only cost model makes vs the value-faithful
  `2*w3` -- i.e. the size of the repo-reimplementation's mistake, NOT any error in
  Gidney's number.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments (Lean unicode operators in code are fine).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Shor.WindowedComposed
import FormalRV.Audit.Gidney2025.Resource.ToffoliReproduction

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3LookupAudit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedComposed

/-============================================================================
  PART 1 -- The two candidate per-read costs, at the gate level.
============================================================================-/

/-- **VALUE-FAITHFUL loop3-body lookup cost = `2^(2*w3) - 1` Toffoli.**  The
    reference code reads over a CONCATENATED `2*w3`-bit address, so instantiating
    the verified width-only law `toffoli_unaryQROMAt` at address width `d := 2*w3`
    gives `2^(2*w3) - 1` -- for ANY table `T`, word count `W`, and leaf-position
    map `pos` (the count is layout-independent). -/
theorem bodyLookup_valueFaithful_toffoli
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase w3 ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase (2 * w3) ctrl base)
      = 2 ^ (2 * w3) - 1 :=
  toffoli_unaryQROMAt pos W T addrBase ancBase (2 * w3) ctrl base

/-- At the RSA-2048 schedule `w3 = 3`: a value-faithful body lookup over the
    `2*w3 = 6`-bit concatenated address costs `2^6 - 1 = 63` Toffoli. -/
theorem bodyLookup_valueFaithful_toffoli_w3_3
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase (2 * 3) ctrl base) = 63 := by
  rw [bodyLookup_valueFaithful_toffoli]; decide

/-- **TALLY-CHARGED loop3-body lookup cost = `2^w3 - 1` Toffoli.**  The tally /
    cost model charges only the `w3`-bit address, instantiating the same width-only
    law at `d := w3`. -/
theorem bodyLookup_tallyCharged_toffoli
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase w3 ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase w3 ctrl base)
      = 2 ^ w3 - 1 :=
  toffoli_unaryQROMAt pos W T addrBase ancBase w3 ctrl base

/-- At `w3 = 3`: the tally-charged `w3`-bit-address lookup costs `2^3 - 1 = 7`. -/
theorem bodyLookup_tallyCharged_toffoli_w3_3
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase 3 ctrl base) = 7 := by
  rw [bodyLookup_tallyCharged_toffoli]; decide

/-============================================================================
  PART 2 -- The KEY refutation of the sharing amortization.
============================================================================-/

/-- **THE COST DEPENDS ONLY ON THE ADDRESS WIDTH `d`.**  Two unary-QROM reads with
    the SAME address width `d` but arbitrarily DIFFERENT tables `T1 != T2`,
    positions `pos1 != pos2`, word counts `W1 != W2`, address/ancilla bases,
    controls, and covered bases have EXACTLY the same Toffoli cost.

    This REFUTES the "share the high exponent window" amortization: there is no
    dependence on the table or on which window the read covers, so two inner reads
    that share the same high window STILL each pay the full `2^d - 1`.  The
    merged-AND tree is Cartesian; the repo exposes no primitive that makes a
    wider read cost less by reusing a sub-window. -/
theorem bodyLookup_cost_is_width_only
    (pos1 pos2 : Nat → Nat) (W1 W2 : Nat) (T1 T2 : Nat → Nat)
    (ab1 ncb1 ab2 ncb2 d ctrl1 ctrl2 b1 b2 : Nat) :
    EGate.toffoli (unaryQROMAt pos1 W1 T1 ab1 ncb1 d ctrl1 b1)
      = EGate.toffoli (unaryQROMAt pos2 W2 T2 ab2 ncb2 d ctrl2 b2) := by
  rw [toffoli_unaryQROMAt, toffoli_unaryQROMAt]

/-============================================================================
  PART 3 -- The repo-expressible fold cost of N body lookups.
============================================================================-/

/-- **A fold of `N` value-faithful `2*w3`-address body reads costs
    `N * (2^(2*w3) - 1)` Toffoli.**  Each read is an independent
    `unaryQROMAt` over its own window's table/positions; `seqAll` sequences them.
    Since (by `bodyLookup_cost_is_width_only`) every read is width-only
    `2^(2*w3) - 1`, no cross-read sharing reduces the total -- this is the repo's
    expressible cost for the loop3-body lookups.

    `reads : Nat -> EGate` supplies the per-index read (distinct tables/positions
    allowed); `hreads` records that each has the correct width `2*w3`. -/
theorem bodyLookupFold_valueFaithful_toffoli
    (N w3 : Nat) (reads : Nat → EGate)
    (hreads : ∀ i, ∃ pos W T ab ncb ctrl base,
        reads i = unaryQROMAt pos W T ab ncb (2 * w3) ctrl base) :
    EGate.tcount (seqAll ((List.range N).map reads)) = N * (7 * (2 ^ (2 * w3) - 1)) := by
  rw [tcount_seqAll_const _ (7 * (2 ^ (2 * w3) - 1))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    obtain ⟨pos, W, T, ab, ncb, ctrl, base, hgi⟩ := hreads i
    rw [hgi, tcount_unaryQROMAt]

/-============================================================================
  PART 4 -- The concrete undercount at the RSA-2048 schedule.

  Schedule (ToffoliReproduction): w3 = 3, W3 = 7, |P| = P_actual = 21640.
  Body-lookup WINDOW COUNT = |P| * (W3 - 2) * W3 = 21640 * 5 * 7 = 757400.
============================================================================-/

/-- **THE w3-vs-value-faithful LOOKUP GAP, gate-verified.**  Over the RSA-2048
    body-lookup schedule (`757400` reads), the arithmetic difference between
    charging `w3` and the value-faithful `2*w3`:

    * VALUE-FAITHFUL (`2*w3 = 6`-bit address) -- what the reference code does AND
      what Gidney's actual counting script charges (`qrom[N=64]`, verified by
      running it): `757400 * (2^6 - 1) = 757400 * 63 = 47,716,200` Toffoli / shot.
    * w3-ONLY (`w3 = 3`-bit address) -- what the printed tally CELL prints and
      what the repo's REIMPLEMENTED cost model charged:
      `757400 * (2^3 - 1) = 757400 * 7 = 5,301,800` Toffoli / shot.
    * GAP (the error a w3-only cost model makes; Gidney's script does NOT make it):
      `757400 * (63 - 7) = 757400 * 56 = 42,414,400` Toffoli.

    NOTE: this is NOT a Gidney-headline undercount -- his script charges the
    value-faithful `2*w3` (see file header).  It quantifies the size of a
    w3-only reimplementation's mistake.  Window count `757400 = 21640*(7-2)*7`. -/
theorem loop3_body_lookup_w3_undercount_vs_valueFaithful :
    (21640 * (7 - 2) * 7 = 757400)
    ∧ (757400 * (2 ^ 6 - 1) = 47716200)
    ∧ (757400 * (2 ^ 3 - 1) = 5301800)
    ∧ (757400 * ((2 ^ 6 - 1) - (2 ^ 3 - 1)) = 42414400) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-============================================================================
  PART 5 -- Headline impact of correcting BOTH loop3-body AND unloop3-body
  lookups from w3 to 2*w3.

  loop3-body reads   : 757400  (= |P|*(W3-2)*W3)
  unloop3-body reads : |P|*(W3-2)*2*W3 = 21640*5*2*7 = 1514800, at look# = 1.5
                       effective reads = 1514800 * 3 / 2 = 2272200
  per-shot base      : 736656750  (RealModexpCircuit headline / shot)
============================================================================-/

/-- **w3-REIMPLEMENTATION GAP (per shot), gate-arithmetic.**  The size of the
    error a `w3`-only cost model (like the repo's grid_search reimplementation)
    makes by charging `w3` instead of the value-faithful `2*w3` for BOTH the
    loop3-body and unloop3-body lookups -- i.e. how much such a reimplementation
    UNDERCOUNTS relative to Gidney's actual `2*w3` script (which does NOT undercount):

    * loop3-body gap  : `757400 * (63 - 7)               = 42,414,400`.
    * unloop3-body gap : effective reads `1514800 * 3 / 2 = 2272200`,
      `2272200 * (63 - 7)                                   = 127,243,200`.
      (Iterations `21640*(7-2)*2*7 = 1514800`; look#/read = 1.5, so effective
      reads = `1514800 * 3 / 2 = 2272200`, an exact integer.)
    * TOTAL per-shot gap : `42414400 + 127243200          = 169,657,600`.

    Against the per-shot base `736656750`, the fraction is
    `169657600 * 100 / 736656750 = 23` (percent, integer-floored; ~23.03% exact).
    This is the ~23% a w3-only reimplementation would MISS -- NOT a gap in
    Gidney's headline (his script charges 2*w3 and yields 6.497e9).  All integers
    `decide`-checked; the percentage floor is the last conjunct. -/
theorem w3_reimplementation_gap_estimate :
    (757400 * ((2 ^ 6 - 1) - (2 ^ 3 - 1)) = 42414400)
    ∧ (21640 * (7 - 2) * 2 * 7 = 1514800)
    ∧ (1514800 * 3 / 2 = 2272200)
    ∧ (2272200 * ((2 ^ 6 - 1) - (2 ^ 3 - 1)) = 127243200)
    ∧ (42414400 + 127243200 = 169657600)
    ∧ (169657600 * 100 / 736656750 = 23) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-============================================================================
  PART 6 -- Non-vacuity: a concrete `unaryQROMAt` instance costing 63.
============================================================================-/

/-- **NON-VACUITY.**  A concrete value-faithful body-read instance -- identity
    positions/table, `W = 1` word, address width `2*w3 = 6` at `w3 = 3`, small
    bases/control -- has `EGate.toffoli = 63` via the GENERAL theorem
    `bodyLookup_valueFaithful_toffoli` (not by `decide` on the object).  This ties
    theorem 1 to an actual `unaryQROMAt` term. -/
theorem bodyLookup_valueFaithful_witness :
    EGate.toffoli (unaryQROMAt (fun i => i) 1 (fun v => v) 0 6 (2 * 3) 12 0) = 63 := by
  rw [bodyLookup_valueFaithful_toffoli]; decide

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean bodyLookup_valueFaithful_toffoli
#verify_clean bodyLookup_valueFaithful_toffoli_w3_3
#verify_clean bodyLookup_tallyCharged_toffoli
#verify_clean bodyLookup_tallyCharged_toffoli_w3_3
#verify_clean bodyLookup_cost_is_width_only
#verify_clean bodyLookupFold_valueFaithful_toffoli
#verify_clean loop3_body_lookup_w3_undercount_vs_valueFaithful
#verify_clean w3_reimplementation_gap_estimate
#verify_clean bodyLookup_valueFaithful_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3LookupAudit
