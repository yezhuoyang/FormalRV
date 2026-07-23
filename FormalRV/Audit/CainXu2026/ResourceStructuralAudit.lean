/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · DEEP STRUCTURAL RESOURCE-EQUATION AUDIT
  ════════════════════════════════════════════════════════════════════════════════
  The DEEPER structural layer ON TOP of `ResourceAuditComplete` (the arithmetic+primitive audit,
  which grounds adder/lookup/ctl-adder via the LOGICAL `EGate.toffoli` counter and machine-checks
  E10 / E7-E9 / lp_20).  This file does NOT duplicate that layer — it IMPORTS it and answers a
  STRONGER question for each resource EQUATION:

        "Is the paper's equation EQUAL to the count the FORMALLY-VERIFIED circuit ACTUALLY produces?"

  and it answers it by cross-checking the paper's stated count against the TWO resource METRICS our
  circuit carries (NOT two fully-independent derivations — they are related by the 7-T/Toffoli
  convention; the value of carrying both is that the PHYSICAL T-metric additionally certifies the
  measured AND/ANDN gates contribute ZERO extra T, so the paper's Toffoli-based costing is not hiding
  hidden T-cost):

    (i)  the LOGICAL tree-walk `EGate.toffoli` Toffoli-count (the same one `ResourceAuditComplete` rides),
    (ii) the ROUND-9/10 PHYSICAL native `comRVec` T-field — the compiled-circuit T-count.  On a Toffoli-
         only-plus-Clifford gadget these are related BY CONSTRUCTION as `T = 7 · Toffoli` (physical CCX =
         7 T); so their agreement is a METRIC-CONSISTENCY check (confirming the measured ANDs are Clifford
         / T-free), NOT an independent second count of the Toffolis.

  ════════════════════════════════════════════════════════════════════════════════
  VERIFIED COUNTERS RIDDEN (never re-asserted as literals — every parametric row `rw`s a named lemma):
    • PHYS adder T    : `PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t`  `.t = 7·(n+2)`
    • PHYS lookup T   : `Resource.comRVec_mulNLookup_t`                             `.t = 7·(2^w−1)`
    • PHYS window T   : `Resource.comRVec_mulNWindow_decomp_t`  `.t = 2·lookup.t + adder.t` (TWO lookups)
    • PHYS adder-core : `Resource.comRVec_mulNAdder_decomp_t_closed`  `adder.t = 7(n+2)+56(n+3)+2·core.t`
    • WHOLE-CIRCUIT T : `cainxu_compiled_unconditional_ledger` (E-T conjunct) — the verified total.
    • LOGICAL adder   : `ResourceCheck.verified_adder_toffoli`   `EGate.toffoli(adder(q_A+2)) = q_A+2`
    • LOGICAL lookup  : `ResourceCheck.verified_lookup_toffoli`  `EGate.toffoli(unaryQROMAt …) = 2^q_a−1`
    • ASSEMBLED ladder: `cainxu_modexp_endToEnd` — whole-modexp Toffoli = `m·2·numWin·(2(2^w−1)+8·bits)`.

  ════════════════════════════════════════════════════════════════════════════════
  CLASSIFICATION LEDGER (theorem name in ⟨…⟩; "paper-eq | verified-count | class | rides"):

  §1  METRIC CROSS-CHECK (T-count vs Toffoli-count on the verified gadget, then vs paper):
   1(a) ADDER    paper n (n-bit)      | LOGICAL n+2 Toff  AND  PHYS 7·(n+2) T  | FAITHFUL (OURS+2 runway)
        ⟨adder_two_counter_crosscheck⟩  the T-metric = 7·the Toffoli-metric (metric-consistency; measured
        ANDNs are T-free).  The paper's equation "n-bit adder = n Toffoli" is FAITHFUL; our compiled
        object is an (n+2)-bit PADDED adder (2 runway/carry bits) — an OURS modeling choice, NOT a paper
        error (matches base audit `e3_adder_grounded`).  Rides verified_adder_toffoli + comRVec_…Phys_t.
   1(b) LOOKUP   paper 2^w           | LOGICAL 2^w−1 Toff  AND  PHYS 7·(2^w−1) T | PAPER+1 (CONSERVATIVE)
        ⟨lookup_two_counter_crosscheck⟩  T-metric = 7·Toffoli-metric.  Paper over-counts by the ONE
        merged-AND root (in the paper's OWN favour ⇒ CONSERVATIVE, not an error).  NOTE: the logical
        `unaryQROMAt` and physical `mulNLookup` are DIFFERENT objects (the file header's "same gadget"
        applies to the adder; for the lookup they are CORRESPONDING objects), so each counter is stated
        separately; both equal 2^w−1.  Rides verified_lookup_toffoli + comRVec_mulNLookup_t.

  §2  PER-WINDOW COMPOSITION vs paper:
   ⟨window_two_lookup_structure⟩  paper "1 lookup + add" per window | VERIFIED window = 2·lookup + adder
        | STRUCTURAL (uncompute read is a real cost the paper may amortize).  The compiled window fires
        the Babbush QROM TWICE (forward read + Bennett uncompute read).  Rides comRVec_mulNWindow_decomp_t
        + comRVec_mulNLookup_t + comRVec_mulNAdder_decomp_t_closed.

  §3  WHOLE-CIRCUIT VERIFIED T FORMULA:
   ⟨cainxu_verified_total_T⟩  paper: aggregate ~10^9, NO closed total-Toffoli formula | VERIFIED total-T =
        the explicit E-T poly | NO-PAPER-FORMULA (verified count is the ground truth; no paper number to
        compare).  Re-exposes the (E-T) conjunct of cainxu_compiled_unconditional_ledger.

  §4  THE ≈50/50 SPLIT — SUPPORTED by the COMPLETE Gidney schedule; the 65/35 is a surrogate artifact:
   ⟨cainxu_50_50_supported_by_full_schedule⟩  paper ≈50/50 lookup/adder | complete eight-row Gidney
        schedule (paper-declared costs): per-prime normalized 13138 vs 13140 = 50.0038%, AND full-|P|
        50.0043% at BOTH |P|=20806 and the actual |P|=21640 | SUPPORTED (class (b)).  Rides
        `..._split_approx_50_50` / `_symbolicP` / `_actualP`.  THIS is the audit's verdict on 50/50.
   ⟨rsa_split_against_compiled_two_lookup_window⟩  LOCAL surrogate `mulNWindow = lookup;adder;lookup` |
        one-read 48% vs literal two-full-lookup 65% | SURROGATE ARITHMETIC (class (a), NOT the paper's
        split).  Closed-`Nat` `decide` over per-window VALUES; lookup value tied to the verified circuit
        by ⟨lookupTotPerWindow_eq_verified_lookup⟩, adder value the PAPER's per-add convention `q_A`.  The
        two-full-lookup 65% is a property of THAT one window (its Bennett uncompute read), NOT the
        eight-row schedule and NOT evidence against ≈50/50: Gidney uncomputes lookups by MEASUREMENT
        (main.tex:1305), so the schedule charges ONE lookup per read-site (→ the §4 full-schedule 50/50).

  HONEST scope of grounding: §1–§3 (adder/lookup counters, per-window structure, whole-circuit total) RIDE
  named verified lemmas parametrically.  §4's VERDICT on the ≈50/50 claim is
  `cainxu_50_50_supported_by_full_schedule` — the COMPLETE eight-row Gidney schedule with paper-declared
  costs (class (b), rides `Gidney2025.ToffoliReproduction`), NOT a single window.  The per-window figures
  in `rsa_split_against_compiled_two_lookup_window` are VALUE-level arithmetic (`decide` over closed
  `Nat`) about the LOCAL surrogate window only; the literal two-full-lookup 65% there is a property of
  that surrogate (class (a)), NOT the paper's split and NOT evidence against ≈50/50.  Concrete
  comparisons use q_a=w=6, q_A=33.  NO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; every headline
  `#verify_clean`-gated (axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Audit.CainXu2026.ResourceAuditComplete
import FormalRV.Audit.CainXu2026.PhysCoreFieldLedger
import FormalRV.Audit.CainXu2026.EndToEndQPE
import FormalRV.Audit.Gidney2025.Resource.ToffoliReproduction
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026.ResourceStructuralAudit

open FormalRV.Audit.CainXu2026
open FormalRV.Audit.Gidney2025.ToffoliReproduction
  (gidney2025_additionLeg gidney2025_lookupLeg gidney2025_lookup_adder_split_approx_50_50
   gidney2025_additionLeg_full gidney2025_lookupLeg_full
   gidney2025_lookup_adder_split_symbolicP gidney2025_lookup_adder_split_actualP
   rsa2048_P rsa2048_P_actual)
open FormalRV.Framework
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.MeasuredBabbushWindowedModN
open FormalRV.Resource
open FormalRV.Shor.Resource
open FormalRV.Shor.MeasuredQPE
open VerifiedShor
open FormalRV.Shor.MeasuredAdderCarryPhys (gidneyAdderMeasuredPhys)

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## §1.  METRIC CROSS-CHECK (T-count vs Toffoli-count), then vs paper
  For each arithmetic primitive we exhibit BOTH resource metrics our circuit carries — the LOGICAL
  `EGate.toffoli` tree-walk (Toffoli-count) AND the PHYSICAL native `comRVec` T-field (T-count) — and
  show they are CONSISTENT at `T = 7 · Toffoli` (physical CCX = 7 T).  These are NOT two independent
  derivations of the count: on a Toffoli-only-plus-Clifford gadget the relation holds BY CONSTRUCTION,
  so the cross-check's real content is that the PHYSICAL T-field certifies the measured AND/ANDN sites
  contribute ZERO extra T (Clifford), i.e. the paper's Toffoli-based cost is not hiding hidden T.  Only
  THEN do we compare to the paper's stated count.
  ══════════════════════════════════════════════════════════════════════════════
-/

/-- **★ §1(a)  ADDER — METRIC CROSS-CHECK — paper equation FAITHFUL; our object is OURS+2 (runway).**
    Paper (App.5.3): a `q_A`-bit Gidney measured ripple adder is `q_A` Toffoli.

    VERIFIED, both metrics on the SAME measured gadget (writing the width as `n+2` so the runway/carry
    bits are explicit — our compiled modexp uses an `(n+2)`-bit PADDED adder):
      • LOGICAL  `EGate.toffoli (gidneyAdderMeasured (n+2)) = n+2`   (`verified_adder_toffoli`);
      • PHYSICAL `(comRVec (gidneyAdderMeasuredPhys dim (n+2))).t = 7·(n+2)` (`comRVec_…_t`).
    The two metrics are CONSISTENT: the physical T-field is EXACTLY `7 ×` the logical Toffoli count
    (7 T / Toffoli — holds by construction; its content is that the measured ANDNs add 0 T).  Stated as
      `(comRVec (…Phys…)).t = 7 · EGate.toffoli (gidneyAdderMeasured (n+2) q_start)`
    as FUNCTIONS of `n`, not at a literal.

    PAPER relation — **FAITHFUL**: the paper's equation "`k`-bit adder = `k` Toffoli" matches the verified
    `k`-bit measured adder exactly (`k = k`).  Our object shows `n+2` because our COMPILED modexp pads the
    adder with 2 runway/carry bits — an OURS modeling choice (OURS+2), NOT a paper deficiency (the paper's
    `q_A` is the data-bit width; consistent with the base audit `ResourceAuditComplete.e3_adder_grounded`,
    which classifies this PASS).  RIDES `verified_adder_toffoli`, `comRVec_gidneyAdderMeasuredPhys_t`. -/
theorem adder_two_counter_crosscheck (dim n q_start : Nat) :
    -- LOGICAL counter:
    EGate.toffoli (gidneyAdderMeasured (n + 2) q_start) = n + 2
    -- PHYSICAL counter:
    ∧ (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t = 7 * (n + 2)
    -- CROSS-CHECK: the two verified counters are CONSISTENT (phys T = 7 · logical Toffoli):
    ∧ (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t
        = 7 * EGate.toffoli (gidneyAdderMeasured (n + 2) q_start)
    -- OURS+2 (runway): the paper's `k`-bit adder = `k` Toffoli is FAITHFUL; our object is the padded
    -- `(n+2)`-bit adder, so `(n+2) − 2 = n` recovers the paper's data-bit count (a modeling offset):
    ∧ (n + 2) - 2 = n := by
  refine ⟨ResourceCheck.verified_adder_toffoli n q_start,
          FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t dim n,
          ?_, by omega⟩
  rw [FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t,
      ResourceCheck.verified_adder_toffoli]

/-- **★ §1(b)  LOOKUP — TWO-COUNTER CROSS-CHECK — PAPER+1.**
    Paper (App.5.4): a `q_a`-address unary Babbush QROM read is `2^{q_a}` Toffoli.

    VERIFIED, both resource metrics (NOTE: they are on DIFFERENT-but-corresponding objects — the logical
    `unaryQROMAt` lives in the `EGate` layer, the physical `mulNLookup` in the native `Com` layer — so we
    state EACH metric's value separately; both equal `2^w − 1` with `w = q_a`):
      • LOGICAL  `EGate.toffoli (unaryQROMAt …) = 2^q_a − 1`   (`verified_lookup_toffoli`);
      • PHYSICAL `(comRVec (mulNLookup dim w n a N numWin k)).t = 7·(2^w − 1)` (`comRVec_mulNLookup_t`).
    Consistency: with `w := q_a`, the physical T-field is `7 · (2^w − 1)`, i.e. `7 ×` the logical
    `2^q_a − 1` Toffoli count — 7 T / Toffoli, both certifying `2^{q_a} − 1` Toffoli.

    PAPER relation: the paper rounds the SINGLE merged-AND root up, reporting `2^{q_a}`.  So
    `paper = verified + 1` ⇒ **PAPER+1** (an over-count in the paper's OWN favour — CONSERVATIVE, not an
    error).  At RSA `q_a = w = 6`: verified `63`, paper `64`.
    RIDES: `ResourceCheck.verified_lookup_toffoli`, `comRVec_mulNLookup_t`. -/
theorem lookup_two_counter_crosscheck
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase q_a ctrl base : Nat)
    (dim n a N numWin k : Nat) :
    -- LOGICAL counter = 2^q_a − 1:
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase q_a ctrl base) = 2 ^ q_a - 1
    -- PHYSICAL counter = 7·(2^w − 1) (w = window width; = q_a at the lookup depth):
    ∧ (comRVec (mulNLookup dim q_a n a N numWin k)).t = 7 * (2 ^ q_a - 1)
    -- CROSS-CHECK: at w = q_a the phys T-field is 7 · the logical Toffoli count:
    ∧ (comRVec (mulNLookup dim q_a n a N numWin k)).t
        = 7 * EGate.toffoli (unaryQROMAt pos W T addrBase ancBase q_a ctrl base)
    -- PAPER+1: the paper's 2^q_a = verified + 1 (the merged-AND root):
    ∧ (2 ^ q_a - 1) + 1 = 2 ^ q_a := by
  have hlog := ResourceCheck.verified_lookup_toffoli pos W T addrBase ancBase q_a ctrl base
  have hphys := FormalRV.Shor.Resource.comRVec_mulNLookup_t dim q_a n a N numWin k
  refine ⟨hlog, hphys, ?_, ?_⟩
  · rw [hphys, hlog]
  · have : (0 : Nat) < 2 ^ q_a := Nat.two_pow_pos q_a
    omega

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## §2.  PER-WINDOW COMPOSITION vs paper
  The paper's windowed modular multiplier counts per window "1 lookup + adds".  The VERIFIED compiled
  window `mulNWindow` OPENS (round-9, `comRVec_mulNWindow_decomp`) into `lookup ; adder ; lookup` — the
  Babbush QROM fires TWICE (forward read + Bennett uncompute read).  We expose that 2-lookup structure
  at the T-field and split it into its lookup-part and adder-part.
  ══════════════════════════════════════════════════════════════════════════════
-/

/-- **★ §2  PER-WINDOW TWO-LOOKUP STRUCTURE — STRUCTURAL.**
    The VERIFIED compiled per-window measured core's native T-count decomposes as
      `(mulNWindow …).t = 2·(mulNLookup …).t + (mulNAdder …).t`
    (`comRVec_mulNWindow_decomp_t`) — the `2·` is the Babbush QROM firing TWICE (forward + Bennett
    uncompute).  Substituting the two closed leaves
      • lookup   `(mulNLookup …).t = 7·(2^w − 1)`        (`comRVec_mulNLookup_t`),
      • adder    `(mulNAdder …).t  = 7(n+2)+56(n+3)+2·core.t`  (`comRVec_mulNAdder_decomp_t_closed`),
    the window's verified T-count is
      `2·7·(2^w−1)  +  (7(n+2)+56(n+3)+2·core.t)`,
    with `core.t = (comRVec (gidneyAdderMeasuredPhys dim (n+2))).t`.  The LOOKUP-PART is `2·7·(2^w−1)`
    (TWO reads), the ADDER-PART the rest.

    STRUCTURAL OBSERVATION vs paper: the paper counts ONE lookup read per window; the verified circuit
    performs TWO (the Bennett uncompute read is a REAL, verified cost).  If the paper's per-window
    lookup were taken as one read, it would be exactly HALF the verified per-window lookup-Toffoli.
    We state this HONESTLY (`STRUCTURAL`): the uncompute read is a genuine cost the paper may amortize
    (garbage clearing), NOT necessarily a paper error.
    RIDES: `comRVec_mulNWindow_decomp_t`, `comRVec_mulNLookup_t`, `comRVec_mulNAdder_decomp_t_closed`. -/
theorem window_two_lookup_structure (dim w n a N numWin S k : Nat) :
    -- the verified window T = 2·lookup + adder (the 2-lookup structure, unconditional):
    (comRVec (mulNWindow dim w n a N numWin S k)).t
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).t
        + (comRVec (mulNAdder dim w n N numWin S k)).t
    -- lookup-part fully closed (TWO reads at 7·(2^w−1) each):
    ∧ 2 * (comRVec (mulNLookup dim w n a N numWin k)).t = 2 * (7 * (2 ^ w - 1))
    -- adder-part fully closed (mask + comparator + 2·measured-core):
    ∧ (comRVec (mulNAdder dim w n N numWin S k)).t
        = 7 * (n + 2) + 56 * (n + 3)
          + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t
    -- ⇒ the whole window T in fully-substituted form (two lookups explicit):
    ∧ (comRVec (mulNWindow dim w n a N numWin S k)).t
        = 2 * (7 * (2 ^ w - 1))
          + (7 * (n + 2) + 56 * (n + 3)
              + 2 * (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t) := by
  have hwin := FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_t dim w n a N numWin S k
  have hlook := FormalRV.Shor.Resource.comRVec_mulNLookup_t dim w n a N numWin k
  have hadd := FormalRV.Shor.Resource.comRVec_mulNAdder_decomp_t_closed dim w n N numWin S k
  refine ⟨hwin, by rw [hlook], hadd, ?_⟩
  rw [hwin, hlook, hadd]

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## §3.  WHOLE-CIRCUIT VERIFIED T FORMULA
  The paper reports an AGGREGATE ~10^9 Toffoli budget but states NO closed total-Toffoli formula to
  compare against.  We re-expose the (E-T) conjunct of `cainxu_compiled_unconditional_ledger` as THE
  verified whole-circuit T-count of the compiled physical Shor circuit — the ground truth.
  ══════════════════════════════════════════════════════════════════════════════
-/

/-- **★ §3  WHOLE-CIRCUIT VERIFIED TOTAL T — NO-PAPER-FORMULA.**
    Re-exposes the (E-T) conjunct of `cainxu_compiled_unconditional_ledger`: the compiled physical Shor
    circuit's native `comRVec` T-field is the fully-explicit closed polynomial
      `3·(m−1) + m·7·(n+1)
        + m·2·numWin·(14·(2^w−1) + (7·(n+2) + 56·(n+3)))
        + 4·m·numWin·(7·(n+2))`
    (prefix + H-prefix leaves + `m` stages · `2·numWin` windows · [2 lookups + adder overhead] +
    `4·m·numWin` measured-adder cores).

    PAPER relation: cain-xu report only an aggregate ~10^9 Toffoli for RSA-2048 and give NO closed
    total-Toffoli formula.  There is therefore NO paper equation to equate this against ⇒
    **NO-PAPER-FORMULA**: the verified formula IS the ground truth; we do NOT fabricate a paper total.
    (The paper's aggregate is consistent in order of magnitude, but that is not a formula-level check.)
    RIDES: `cainxu_compiled_unconditional_ledger` (E-T conjunct). -/
theorem cainxu_verified_total_T
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + m * (2 * numWin) * (14 * (2 ^ w - 1) + (7 * (n + 2) + 56 * (n + 3)))
          + 4 * m * numWin * (7 * (n + 2)) := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, _, _, _, _, _⟩ :=
    cainxu_compiled_unconditional_ledger w n numWin N a ainv0 r m
      hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood
  exact hT

/-- **★ §3′  WHOLE-LADDER ASSEMBLED TOFFOLI (the LOGICAL cross-metric) — NO-PAPER-FORMULA.**
    The LOGICAL companion to §3: the assembled windowed-modexp ladder's whole-circuit `EGate.toffoli`
    over the `m` real iterates is `m·2·numWin·(2·(2^w−1) + 8·bits)` (`cainxu_modexp_endToEnd` conjunct
    2), on the SAME real `Gate` that drives the L1 success bound (conjunct 1).  Again the paper states
    no closed total-Toffoli formula ⇒ **NO-PAPER-FORMULA**; this VERIFIED count is the ground truth
    (and it is what feeds the paper's amortized `τ_Toff·n_Toff` runtime).
    RIDES: `cainxu_modexp_endToEnd` (conjunct 2). -/
theorem cainxu_verified_assembled_toffoli
    (w bits numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m bits) :
    (∑ i ∈ Finset.range m,
        EGate.toffoli (babbushMeasWindowedModNEncodeGate w bits N numWin ((a ^ (2 ^ i)) % N)
          (modInv N (a ^ (2 ^ i)))))
        = m * (2 * (numWin * (2 * (2 ^ w - 1) + 8 * bits))) := by
  obtain ⟨_, hTof, _⟩ :=
    cainxu_modexp_endToEnd w bits numWin N a ainv0 r m
      hw hbits hb1 hN1 hN2 h_inv0 h_setting
  exact hTof

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## §4.  THE ≈50/50 SPLIT — SUPPORTED by the COMPLETE Gidney schedule
  Cain–Xu's ≈50/50 lookup/adder statement (main.tex:721) references the COMPLETE eight-row Gidney
  arithmetic schedule (tbl:subroutine-tallies), NOT a single window.  The AUTHORITATIVE audit verdict
  is therefore `cainxu_50_50_supported_by_full_schedule`: reconstructing that schedule's per-prime
  lookup/addition budget with Gidney's DECLARED costs gives addition 13138 vs lookup 13140 Toffolis =
  50.0038% lookup share (rides `Gidney2025.ToffoliReproduction`, class (b)).

  We ALSO retain the earlier per-window arithmetic (`rsa_split_against_compiled_two_lookup_window`) as a
  LOCAL surrogate observation: the compiled `mulNWindow = lookup;adder;lookup` window, if one charges
  BOTH of its lookup reads as full lookups, reads 65% lookup.  That 65/35 is a property of THAT one
  surrogate window (its Bennett uncompute read) — NOT the eight-row schedule and NOT evidence against
  ≈50/50.  Gidney uncomputes lookups by MEASUREMENT (main.tex:1305), so the schedule (and the §4
  full-schedule verdict) charges ONE lookup per read-site; the residual of the second read is a
  phaseup, not a second full lookup.
  ══════════════════════════════════════════════════════════════════════════════
-/

/-- **★★ §4  THE ≈50/50 SPLIT IS SUPPORTED BY THE COMPLETE GIDNEY SCHEDULE (the audit's verdict on the
    50/50 claim) — class (b).**  Cain–Xu (main.tex:721) reference the COMPLETE eight-row Gidney schedule
    (tbl:subroutine-tallies); reconstructing its lookup/addition budget with Gidney's OWN declared
    primitive costs (`addition n = n − 1`, `lookup w = 2^w − w − 1`, main.tex:993/996) SUPPORTS the
    ≈50/50 in THREE forms (so this verdict DEPENDS on the startup-aware, both-|P| results):
      • PER-PRIME NORMALIZED (|P| divided out, loop1 `+1` dropped): addition 13138 vs lookup 13140,
        differ by 2 → 50.0038%;
      • FULL at the SYMBOLIC estimate `|P| = 20806`: 273 355 862 vs 273 403 038 → 50.0043%;
      • FULL at the ACTUAL generated set `|P| = 21640`: 284 312 954 vs 284 361 798 → 50.0043%.
    In every form the lookup share of the (addition+lookup) subtotal deviates from 50/50 by `< 1/10000`
    (`10000·(L−A) < L+A`).  13138/13140 is the per-prime normalized figure, NOT the exact full-|P|
    percentage (that is 50.0043%).  RIDES `gidney2025_lookup_adder_split_approx_50_50` / `_symbolicP` /
    `_actualP`.  Class (b): the PAPER's declared-cost budget — NOT our compiled circuit and NOT the
    single-window surrogate (whose literal two-full-lookup 65% is the separate
    `rsa_split_against_compiled_two_lookup_window`). -/
theorem cainxu_50_50_supported_by_full_schedule :
    (gidney2025_additionLeg = 13138
      ∧ gidney2025_lookupLeg = 13140
      ∧ gidney2025_lookupLeg - gidney2025_additionLeg = 2
      ∧ 10000 * (gidney2025_lookupLeg - gidney2025_additionLeg)
          < gidney2025_lookupLeg + gidney2025_additionLeg)
    ∧ (gidney2025_additionLeg_full rsa2048_P = 273355862
      ∧ gidney2025_lookupLeg_full rsa2048_P = 273403038
      ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P - gidney2025_additionLeg_full rsa2048_P)
          < gidney2025_lookupLeg_full rsa2048_P + gidney2025_additionLeg_full rsa2048_P)
    ∧ (gidney2025_additionLeg_full rsa2048_P_actual = 284312954
      ∧ gidney2025_lookupLeg_full rsa2048_P_actual = 284361798
      ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P_actual - gidney2025_additionLeg_full rsa2048_P_actual)
          < gidney2025_lookupLeg_full rsa2048_P_actual + gidney2025_additionLeg_full rsa2048_P_actual) :=
  ⟨gidney2025_lookup_adder_split_approx_50_50,
   gidney2025_lookup_adder_split_symbolicP,
   gidney2025_lookup_adder_split_actualP⟩

/-- **FORMAL BRIDGE (replaces the prose-only claim): the per-window lookup VALUE `lookupTotPerWindow q_a`
    is literally the verified circuit's logical Toffoli count `EGate.toffoli (unaryQROMAt …)`.**  Both
    equal `2^q_a − 1`; this ties the §4 split's lookup leg to a real circuit count (not a coincidence of
    literals).  NOTE: no analogous bridge holds for `adderTotPerWindow k q_A = k·q_A` — that uses the
    paper's per-add convention `q_A`, which DIFFERS from the verified per-add count `q_A+2` (the runway);
    so §4's adder leg is the paper's convention, NOT the verified adder circuit count. -/
theorem lookupTotPerWindow_eq_verified_lookup
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase q_a ctrl base : Nat) :
    ResourceCheck.lookupTotPerWindow q_a
      = EGate.toffoli (unaryQROMAt pos W T addrBase ancBase q_a ctrl base) :=
  (ResourceCheck.verified_lookup_toffoli pos W T addrBase ancBase q_a ctrl base).symm

/-- **§4  LOCAL SURROGATE-WINDOW arithmetic (class (a)) — NOT the paper's split, NOT a refutation.**
    A value-level observation about the ONE compiled window `mulNWindow = lookup;adder;lookup`, kept
    ONLY to characterize that surrogate.  This is NOT the audit's verdict on the ≈50/50 claim — that is
    `cainxu_50_50_supported_by_full_schedule` (the complete eight-row schedule, 50.0038%).

    At RSA params (`q_a = w = 6` ⇒ per-lookup Toffoli `2^6−1 = 63`; `q_A = 33` ⇒ per-add `33`):
    • the surrogate window `mulNWindow` contains TWO lookup reads (§2, `comRVec_mulNWindow_decomp_t` has
      the `2·` — a forward read + a Bennett uncompute read), so charging both as FULL lookups gives
      per-window lookup-Toffoli `= 2·63 = 126`;
    • a modular add ≈ 2 raw Gidney adds ⇒ per-window adder-Toffoli `= 2·33 = 66`.

    We record BOTH fractions honestly:
      • one-lookup-per-read-site (the SCHEDULE's accounting): `100·63/(63+66) = 48`  (≈50);
      • two-full-lookup (the raw surrogate window):           `100·126/(126+66) = 65`.
    The `65%` is a property of THIS surrogate window's literal double-read — it is **NOT** the complete
    Gidney arithmetic schedule and **NOT** evidence against Cain–Xu's ≈50/50.  Gidney uncomputes lookups
    by MEASUREMENT (main.tex:1305): the second read is measurement-based, its residual is a PHASEUP (not
    a second full lookup), so the eight-row schedule (tbl:subroutine-tallies) charges exactly ONE lookup
    per read-site — which is precisely why the full schedule comes out ≈50/50
    (`cainxu_50_50_supported_by_full_schedule`).  Formally: the lookup value `lookupTotPerWindow 6 = 63`
    is the verified circuit count via `lookupTotPerWindow_eq_verified_lookup`; the adder value
    `adderTotPerWindow 2 33 = 66` uses the PAPER's per-add convention `q_A = 33` (the verified per-add is
    `q_A+2 = 35` runway, so this leg is NOT the verified adder count).  The genuine circuit-grounded
    2-lookup STRUCTURE is §2 (`window_two_lookup_structure`); this theorem is closed `Nat` `decide`. -/
theorem rsa_split_against_compiled_two_lookup_window :
    -- verified per-window gadget counts (ride the abstract-but-verified defs):
    ResourceCheck.lookupTotPerWindow 6 = 63
    ∧ ResourceCheck.adderTotPerWindow 2 33 = 66
    -- the surrogate window contains TWO lookup reads (2·63 = 126):
    ∧ 2 * ResourceCheck.lookupTotPerWindow 6 = 126
    -- ONE-lookup-per-read-site accounting (the SCHEDULE's view) IS ≈50/50 (48%):
    ∧ 100 * ResourceCheck.lookupTotPerWindow 6
        / (ResourceCheck.lookupTotPerWindow 6 + ResourceCheck.adderTotPerWindow 2 33) = 48
    -- TWO-full-lookup accounting (surrogate window ONLY, NOT the paper's split): 65%:
    ∧ 100 * (2 * ResourceCheck.lookupTotPerWindow 6)
        / (2 * ResourceCheck.lookupTotPerWindow 6 + ResourceCheck.adderTotPerWindow 2 33) = 65 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## §5.  CONSOLIDATED STRUCTURAL VERDICT
  ══════════════════════════════════════════════════════════════════════════════
-/

/-- **★ CONSOLIDATED STRUCTURAL VERDICT — paper EQUATION vs VERIFIED-CIRCUIT count, cross-checked.**
    A single theorem packaging the deep structural findings, each a genuine paper-vs-verified comparison
    grounded in BOTH the logical and the physical verified counters:

    ADDER — paper equation FAITHFUL, our object OURS+2 runway (both metrics agree, phys = 7·logical):
      • LOGICAL `EGate.toffoli(adder(n+2)) = n+2` ∧ PHYS `.t = 7·(n+2)` ∧ phys = 7·logical ∧ `(n+2)−2 = n`.
    PAPER+1 (lookup, over-counts the merged-AND root — both counters = 2^w−1):
      • PHYS `(mulNLookup w).t = 7·(2^w−1)` ∧ `(2^w−1)+1 = 2^w`.
    STRUCTURAL (per-window 2-lookup — the verified window fires the QROM twice):
      • `(mulNWindow).t = 2·(mulNLookup).t + (mulNAdder).t`.
    SURROGATE-WINDOW split (LOCAL, class (a) — NOT the paper's split): the one compiled `mulNWindow`
    reads 48% under one-lookup-per-read-site accounting, 65% if BOTH reads are charged as full lookups:
      • `100·63/(63+66) = 48` ∧ `100·126/(126+66) = 65`.
      The 65% is a property of that surrogate window's literal double-read, NOT the eight-row Gidney
      schedule and NOT evidence against Cain–Xu's ≈50/50 — the AUTHORITATIVE ≈50/50 verdict is the
      standalone `cainxu_50_50_supported_by_full_schedule` (complete schedule, 50.0038%; Gidney
      uncomputes lookups by measurement, main.tex:1305, → one lookup per read-site).
    The adder/lookup/window conjuncts RIDE verified circuit counters (`verified_adder_toffoli`,
    `comRVec_gidneyAdderMeasuredPhys_t`, `comRVec_mulNLookup_t`, `comRVec_mulNWindow_decomp_t`); the two
    surrogate-split conjuncts are closed-`Nat` `decide` over the per-window VALUES (the lookup value's tie
    to the circuit is the separate `lookupTotPerWindow_eq_verified_lookup`; the adder value is the paper's
    per-add convention `q_A`, not the verified `q_A+2`).  NO-PAPER-FORMULA (§3 whole-circuit total) is
    parametric on the ledger and NOT restated here (it is the standalone `cainxu_verified_total_T`). -/
theorem cainxu_structural_audit_verdict (dim w n q_start a N numWin S k : Nat) :
    -- ADDER FAITHFUL / OURS+2 runway (both metrics agree, phys = 7·logical):
    (EGate.toffoli (gidneyAdderMeasured (n + 2) q_start) = n + 2
      ∧ (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t = 7 * (n + 2)
      ∧ (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t
          = 7 * EGate.toffoli (gidneyAdderMeasured (n + 2) q_start)
      ∧ (n + 2) - 2 = n)
    -- PAPER+1 (lookup, physical counter = 7·(2^w−1); paper = verified + 1):
    ∧ ((comRVec (mulNLookup dim w n a N numWin k)).t = 7 * (2 ^ w - 1)
      ∧ (2 ^ w - 1) + 1 = 2 ^ w)
    -- STRUCTURAL (per-window 2-lookup structure):
    ∧ ((comRVec (mulNWindow dim w n a N numWin S k)).t
        = 2 * (comRVec (mulNLookup dim w n a N numWin k)).t
          + (comRVec (mulNAdder dim w n N numWin S k)).t)
    -- SURROGATE-WINDOW split (LOCAL, class (a) — one-read 48%, two-full-read 65%; NOT the paper's
    -- split, whose ≈50/50 verdict is the standalone `cainxu_50_50_supported_by_full_schedule`):
    ∧ (100 * ResourceCheck.lookupTotPerWindow 6
          / (ResourceCheck.lookupTotPerWindow 6 + ResourceCheck.adderTotPerWindow 2 33) = 48
      ∧ 100 * (2 * ResourceCheck.lookupTotPerWindow 6)
          / (2 * ResourceCheck.lookupTotPerWindow 6 + ResourceCheck.adderTotPerWindow 2 33) = 65) := by
  refine ⟨⟨ResourceCheck.verified_adder_toffoli n q_start,
           FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t dim n,
           ?_, by omega⟩,
          ⟨FormalRV.Shor.Resource.comRVec_mulNLookup_t dim w n a N numWin k, ?_⟩,
          FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_t dim w n a N numWin S k,
          by decide, by decide⟩
  · rw [FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t,
        ResourceCheck.verified_adder_toffoli]
  · have : (0 : Nat) < 2 ^ w := Nat.two_pow_pos w
    omega

end FormalRV.Audit.CainXu2026.ResourceStructuralAudit

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## ANTI-CHEAT GATE — every headline is axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
  ══════════════════════════════════════════════════════════════════════════════
  The parametric structural rows RIDE the verified measured-gadget counters (logical `EGate.toffoli` +
  physical native `comRVec` T-field), which are themselves `#verify_clean`'d in their home files; the
  concrete-parameter comparisons are closed `Nat` `decide`.  NO `native_decide` anywhere.
-/
namespace FormalRV.Audit.CainXu2026.ResourceStructuralAudit
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.adder_two_counter_crosscheck
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.lookup_two_counter_crosscheck
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.window_two_lookup_structure
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.lookupTotPerWindow_eq_verified_lookup
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.cainxu_verified_total_T
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.cainxu_verified_assembled_toffoli
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.cainxu_50_50_supported_by_full_schedule
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.rsa_split_against_compiled_two_lookup_window
#verify_clean FormalRV.Audit.CainXu2026.ResourceStructuralAudit.cainxu_structural_audit_verdict
end FormalRV.Audit.CainXu2026.ResourceStructuralAudit
