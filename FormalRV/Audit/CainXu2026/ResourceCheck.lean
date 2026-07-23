/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · ABOVE-PPM ARITHMETIC RESOURCE CHECK
  ════════════════════════════════════════════════════════════════════════════
  Checking the paper's STATED above-PPM arithmetic resource counts against an INDEPENDENT verified
  Toffoli count (the tree-walk counter `EGate.toffoli` run on the actual measured gadgets cain-xu
  uses — Gidney measured ripple adder + Babbush unary lookup).  cain-xu states only TWO bare
  arithmetic Toffoli counts (both quoted from refs, not derived): adder = q_A (App.5.3 line 635),
  unary lookup = 2^{q_a} (App.5.4 line 676).  Everything else it states is a PPM-compilation
  TIME cost (τ_s cycles), or the RSA 50/50 / ECC 40/50/10 Toffoli SPLIT (App.5.5, STATED assumptions).

  RESULT (each row a verified-count check, not a quoted number):
   • adder Toffoli = q_A                         ✅ MATCHES verified `toffoli_gidneyAdderMeasured`.
   • controlled-adder Toffoli = 2·q_A            ✅ MATCHES verified `toffoli_gidneyAdderMeasuredControlled`.
   • unary lookup Toffoli = 2^{q_a}              ⚠ verified count is 2^{q_a} − 1; the paper OVERCOUNTS
                                                  by exactly 1 (the single merged-AND root) — conservative,
                                                  in the paper's favour, NOT an error.
   • RSA ≈50/50 lookup/adder split               SUPPORTED (`cainxu_50_50_supported_by_full_schedule`).
                                                  Cain–Xu's statement (main.tex:721) references the
                                                  COMPLETE eight-row Gidney schedule; reconstructing that
                                                  schedule's per-prime budget with Gidney's declared costs
                                                  gives addition 13138 vs lookup 13140 Toffolis = 50.0038%
                                                  lookup share (rides Gidney2025.ToffoliReproduction). The
                                                  single-window surrogate figures below (65% for a lone
                                                  plain add, or for a lone 2-full-lookup window) are LOCAL
                                                  sensitivities of ONE window, NOT the paper's split.
-/
import FormalRV.Arithmetic.MeasuredAdder
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Audit.Gidney2025.Resource.ToffoliReproduction
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.ResourceCheck

open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.BQAlgo (decodeReg)
open FormalRV.Audit.Gidney2025.ToffoliReproduction
  (gidney2025_additionLeg gidney2025_lookupLeg gidney2025_lookup_adder_split_approx_50_50
   gidney2025_additionLeg_full gidney2025_lookupLeg_full
   gidney2025_lookup_adder_split_symbolicP gidney2025_lookup_adder_split_actualP
   rsa2048_P rsa2048_P_actual)

/-! ## The two arithmetic primitives, with their INDEPENDENTLY-COUNTED verified Toffoli costs. -/

/-- **Verified Babbush unary lookup Toffoli** over `q_a` address bits = `2^{q_a} − 1`
    (tree-walk counter on the real measured QROM). -/
theorem verified_lookup_toffoli (pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (addrBase ancBase q_a ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase q_a ctrl base) = 2 ^ q_a - 1 :=
  toffoli_unaryQROMAt pos W T addrBase ancBase q_a ctrl base

/-- **Verified Gidney measured adder Toffoli** over `q_A` bits = `q_A`
    (the `(q_A+2)`-bit measured adder; tree-walk counter on the real gadget). -/
theorem verified_adder_toffoli (q_A q_start : Nat) :
    EGate.toffoli (gidneyAdderMeasured (q_A + 2) q_start) = q_A + 2 :=
  toffoli_gidneyAdderMeasured q_A q_start

/-- **Verified controlled Gidney measured adder Toffoli** over `q_A` bits = `2·q_A`. -/
theorem verified_ctrl_adder_toffoli (q_A q_start ctrl : Nat) :
    EGate.toffoli (gidneyAdderMeasuredControlled (q_A + 2) q_start ctrl) = 2 * (q_A + 2) :=
  toffoli_gidneyAdderMeasuredControlled q_A q_start ctrl

/-! ## Paper check (lookup): the paper's `2^{q_a}` exceeds the verified count by EXACTLY 1. -/

/-- The paper states the unary lookup costs `2^{q_a}` Toffoli; the verified count is `2^{q_a} − 1`,
    so the paper's figure is the verified count PLUS ONE (the merged-AND root the paper rounds up).
    Conservative (over-count in the paper's favour), NOT an arithmetic error. -/
theorem lookup_paper_overcounts_by_one (pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (addrBase ancBase q_a ctrl base : Nat) :
    EGate.toffoli (unaryQROMAt pos W T addrBase ancBase q_a ctrl base) + 1 = 2 ^ q_a := by
  rw [toffoli_unaryQROMAt]
  have : 1 ≤ 2 ^ q_a := Nat.one_le_two_pow
  omega

/-! ## THE ≈50/50 SPLIT — the AUTHORITATIVE justification is the COMPLETE Gidney schedule.

    Cain–Xu (main.tex:721, a STATED assumption CITING Gidney 2025) claim the RSA-2048 modexp Toffoli
    count is ≈50% lookups + 50% adders.  Crucially, that statement references the COMPLETE eight-row
    Gidney arithmetic schedule (tbl:subroutine-tallies), NOT a single window.  The correct check is
    therefore to reconstruct THAT schedule's lookup/addition budget with Gidney's DECLARED primitive
    costs — done in `Gidney2025.ToffoliReproduction` and re-exposed here as
    `cainxu_50_50_supported_by_full_schedule`.  It holds THREE ways: the per-prime NORMALIZED figure
    (|P| divided out, loop1 +1 dropped: 13138 vs 13140 = 50.0038%) AND the full schedule at the
    symbolic |P|=20806 (50.0043%) AND at the ACTUAL |P|=21640 (50.0043%).  13138/13140 is the per-prime
    normalized figure — NOT the exact full-|P| percentage (that is 50.0043%, startup-aware).

    The single-WINDOW figures further below (`lookupTotPerWindow` / `adderTotPerWindow`) are LOCAL
    sensitivity checks of ONE windowed-multiply step — useful to show how the fraction depends on the
    per-window add/uncompute model, but NOT the paper's split.  A lone plain add, or a lone
    two-full-lookup window, reads ~65% lookup; that is a property of that one surrogate window, NOT
    evidence against Cain–Xu's ≈50/50 (Gidney uncomputes lookups by MEASUREMENT, main.tex:1305, so the
    schedule charges one lookup per read-site — see `cainxu_50_50_supported_by_full_schedule`). -/

/-- **★ THE ≈50/50 SPLIT IS SUPPORTED BY THE COMPLETE GIDNEY SCHEDULE (the correct justification).**
    Cain–Xu's ≈50/50 lookup/adder statement (main.tex:721) references the COMPLETE eight-row Gidney
    schedule (tbl:subroutine-tallies), reconstructed at the RSA-2048 parameters with Gidney's OWN
    declared primitive costs (`addition n = n − 1`, `lookup w = 2^w − w − 1`, main.tex:993/996).  We
    bundle THREE forms so this verdict genuinely DEPENDS on the startup-aware, both-|P| results (not
    only the normalized figure):
      • PER-PRIME NORMALIZED (|P| factor divided out, loop1 `+1` dropped): addition 13138 vs lookup
        13140, differ by EXACTLY 2 → 50.0038%;
      • FULL schedule at the SYMBOLIC estimate `|P| = 20806`: addition 273 355 862 vs lookup
        273 403 038 → 50.0043% (loop1 `+1` restored);
      • FULL schedule at the ACTUAL generated set `|P| = 21640`: addition 284 312 954 vs lookup
        284 361 798 → 50.0043%.
    In every form the lookup share of the (addition+lookup) subtotal deviates from an exact 50/50 by
    `< 1/10000` (the division-free bound `10000·(L−A) < L+A`).  So 13138/13140 is the per-prime
    normalized figure — NOT the exact full-|P| percentage, which is 50.0043%.  RIDES
    `gidney2025_lookup_adder_split_approx_50_50` / `_symbolicP` / `_actualP` (class (b): the Gidney FULL
    arithmetic schedule with paper-declared costs — NOT our compiled circuit, NOT the single-window
    surrogate).  This — not the per-window figures below — is the audit's verdict on the 50/50 claim. -/
theorem cainxu_50_50_supported_by_full_schedule :
    -- per-prime normalized (50.0038%):
    (gidney2025_additionLeg = 13138
      ∧ gidney2025_lookupLeg = 13140
      ∧ gidney2025_lookupLeg - gidney2025_additionLeg = 2
      ∧ 10000 * (gidney2025_lookupLeg - gidney2025_additionLeg)
          < gidney2025_lookupLeg + gidney2025_additionLeg)
    -- full schedule at the SYMBOLIC prime count |P|=20806 (loop1 +1 restored): 50.0043%
    ∧ (gidney2025_additionLeg_full rsa2048_P = 273355862
      ∧ gidney2025_lookupLeg_full rsa2048_P = 273403038
      ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P - gidney2025_additionLeg_full rsa2048_P)
          < gidney2025_lookupLeg_full rsa2048_P + gidney2025_additionLeg_full rsa2048_P)
    -- full schedule at the ACTUAL prime count |P|=21640: 50.0043%
    ∧ (gidney2025_additionLeg_full rsa2048_P_actual = 284312954
      ∧ gidney2025_lookupLeg_full rsa2048_P_actual = 284361798
      ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P_actual - gidney2025_additionLeg_full rsa2048_P_actual)
          < gidney2025_lookupLeg_full rsa2048_P_actual + gidney2025_additionLeg_full rsa2048_P_actual) :=
  ⟨gidney2025_lookup_adder_split_approx_50_50,
   gidney2025_lookup_adder_split_symbolicP,
   gidney2025_lookup_adder_split_actualP⟩

/-- Lookup Toffoli contributed by one window (= the verified Babbush lookup count `2^{q_a} − 1`). -/
def lookupTotPerWindow (q_a : Nat) : Nat := 2 ^ q_a - 1
/-- Adder Toffoli contributed by one window: `addsPerWindow` Gidney `q_A`-bit adds (each = verified `q_A`). -/
def adderTotPerWindow (addsPerWindow q_A : Nat) : Nat := addsPerWindow * q_A

/-- **SINGLE-WINDOW SURROGATE (class (a)), one plain add: 65% lookup — a LOCAL figure, NOT the paper's
    split.**  For a hypothetical single windowed-multiply step doing ONE non-modular addition
    (q_A = 33 ⇒ add 33) plus one lookup (q_a = 6 ⇒ 63), the lookup fraction would be
    `100·63/(63+33) = 65%`.  This is a property of THAT one surrogate window only.  It is NOT Cain–Xu's
    ≈50/50 claim — the paper's statement references the COMPLETE eight-row Gidney schedule
    (`cainxu_50_50_supported_by_full_schedule`, 50.0038%), whose real windows accumulate MODULARLY and
    whose lookups uncompute by measurement.  Retained ONLY to show the per-window fraction is sensitive
    to the add/uncompute model; it is NOT evidence against the paper. -/
theorem split_plain_add_is_lookup_heavy :
    lookupTotPerWindow 6 = 63
    ∧ adderTotPerWindow 1 33 = 33
    ∧ 100 * lookupTotPerWindow 6 / (lookupTotPerWindow 6 + adderTotPerWindow 1 33) = 65 := by
  decide

/-- **One MODULAR add (≈ 2 raw adds) per window ⇒ the split IS ≈ 50/50.**  A modular addition =
    addition + conditional subtraction ≈ 2 Gidney adds (66 Toffoli), so lookup fraction
    `100·63/(63+66) = 48%` — i.e. the paper's 50/50 holds to within ~2 points. -/
theorem split_modular_add_is_balanced :
    lookupTotPerWindow 6 = 63
    ∧ adderTotPerWindow 2 33 = 66
    ∧ 100 * lookupTotPerWindow 6 / (lookupTotPerWindow 6 + adderTotPerWindow 2 33) = 48 := by
  decide

/-- **PER-WINDOW COROBORATION (secondary; the authoritative verdict is
    `cainxu_50_50_supported_by_full_schedule`).**  A single windowed-multiply step with a MODULAR
    accumulate: the lookup leg (63) and the modular-add leg (66 ≈ 2 raw adds) are within `3` of each
    other — a single window already reads ≈50/50 (to within `3/129 ≈ 2.3%`), whereas a lone plain add
    (33) is `30` below the lookup leg (≈66/34).  This CORROBORATES, at the single-window level, the
    full-schedule verdict that Cain–Xu's ≈50/50 is accurate — but the paper's statement is over the
    COMPLETE eight-row Gidney schedule (50.0038%, `cainxu_50_50_supported_by_full_schedule`), which is
    the audit's actual basis; this per-window figure is a sanity check against the verified gadget
    counts (`verified_lookup_toffoli`, `verified_adder_toffoli`), not the primary justification. -/
theorem fifty_fifty_split_holds_for_modular_add :
    -- balanced under a modular (2-raw-add) window, to within 3 Toffoli:
    (lookupTotPerWindow 6 ≤ adderTotPerWindow 2 33 ∧ adderTotPerWindow 2 33 ≤ lookupTotPerWindow 6 + 3)
    -- but a single plain add is far from balanced (lookup exceeds adder by 30):
    ∧ adderTotPerWindow 1 33 + 30 = lookupTotPerWindow 6 := by
  decide

/-! ## Reported-value sweep: amortized τ_Toff (App.5.5 E10–E13), code rates, and qubit totals.

    Each reported number checked against its OWN formula at the paper's inputs (integer-scaled to clear
    the `0.x` fractions; `decide`).  Verdict: the cost model is internally consistent EXCEPT E10. -/

/-- **E11 (RSA balanced τ_Toff) — MATCH (exact).**  `0.5·13 + 0.5·7 = 10`, the reported value. -/
theorem cainxu_E11_tau_toff_consistent : (13 + 7) / 2 = 10 := by decide

/-- **E12 (ECC space-eff τ_Toff) — ROUNDING-OK.**  `0.4·25 + 0.5·15 + 0.1·550 = 72.5` (×10 = 725),
    reported `72` (clean rounding). -/
theorem cainxu_E12_tau_toff_within_rounding : 4 * 25 + 5 * 15 + 1 * 550 = 725 := by decide

/-- **E13 (ECC balanced τ_Toff) — ROUNDING-OK.**  `0.4·25 + 0.5·15 + 0.1·11 = 18.6` (×10 = 186),
    reported `19` (rounds to nearest). -/
theorem cainxu_E13_tau_toff_within_rounding : 4 * 25 + 5 * 15 + 1 * 11 = 186 := by decide

/-- **E10 (RSA space-eff τ_Toff) — PAPER-INTERNAL-INCONSISTENCY (the one load-bearing arithmetic error).**
    The paper's own split `0.5·25 + 0.5·71 = 48`, but it reports `43` (off by 5, ~12%; the inputs 25 and
    71 are each individually correct).  So of the four amortized-τ_Toff cells (E10–E13), E11 is exact,
    E12/E13 round cleanly, and ONLY E10 is wrong — an isolated slip, not a redefinition. -/
theorem cainxu_E10_tau_toff_inconsistent : (25 + 71) / 2 = 48 ∧ (25 + 71) / 2 ≠ 43 := by decide

/-- **Code-rate cells (tab:all_codes) — lp_20 rate ROUNDING-INCONSISTENCY.**  `1224/4350 = 0.2814` and
    `1480/5278 = 0.2804` (×10⁴ floors below) — BOTH ≈ 0.28; yet the table reports lp_20 as `0.29` while
    lp_24 (the same ≈0.28) as `0.28`.  So the lp_20 `0.29` cell is `formula(inputs) ≠ reported` under any
    consistent rounding rule. -/
theorem cainxu_rate_lp20_rounds_to_28 :
    1224 * 10000 / 4350 = 2813 ∧ 1480 * 10000 / 5278 = 2804 := by decide

/-- **Qubit zone breakdowns (tab:space_breakdown) — MATCH (exact).**  Memory `N = n + ⌊(n−k)/2⌋`;
    resource `= 5·factory(367) + 10·cultivator(73)`; operation `N_𝒜 = qubits + X-checks` summed over the
    three ancilla systems.  All exact — the qubit arithmetic carries NO error. -/
theorem cainxu_zone_breakdowns_match :
    4350 + (4350 - 1224) / 2 = 5913              -- memory (lp_20 memory code)
    ∧ 7177 = 5278 + (5278 - 1480) / 2            -- memory (lp_24)
    ∧ 5 * 367 + 10 * 73 = 2565                    -- resource (magic) zone
    ∧ 342 + 200 + 189 + 104 + 39 + 20 = 894 := by decide  -- operation zone N_𝒜 (SE, lp_20)

/-- **Total physical-qubit counts (the headline numbers) — MATCH (exact).**  All four architectures'
    totals reproduce from `memory + processor + resource + operation`; the "as few as 10,000" headline
    is `9739` rounded.  The qubit budget is arithmetically clean — E10 (a τ_Toff cell) is the only error. -/
theorem cainxu_qubit_totals_match :
    5913 + 367 + 2565 + 894 = 9739        -- space-efficient, lp_20 memory
    ∧ 7177 + 367 + 2565 + 924 = 11033     -- space-efficient, lp_24 memory
    ∧ 5913 + 1609 + 2565 + 1874 = 11961   -- balanced, lp_20
    ∧ 7177 + 1609 + 2565 + 1904 = 13255 := by decide  -- balanced, lp_24

/-! ## The lookup equation GROUNDED in the faithful value-correct circuit (answering "is the paper
    over-optimistic about how lookups compile?"). -/

/-- **★ THE UNARY-LOOKUP EQUATION IS ACHIEVABLE BY A FAITHFUL CIRCUIT — QianXu is NOT over-optimistic. ★**
    The SAME syntactic circuit `unaryQROMAt` SIMULTANEOUSLY (under its address-disjointness contract):
    (value) SELECTS exactly the addressed table word `T[addr]` into each word position `pos j` (it is a
    genuinely-correct lookup, not a stripped-down object — `unaryQROMAt_selects_word`); AND
    (count) has Toffoli count `2^d − 1` on that very circuit (`toffoli_unaryQROMAt`); AND
    (comparison) `count + 1 = 2^d` = the paper's claimed lookup Toffoli.
    So the paper's lookup equation `2^q_a` is REALISED by a faithful value-correct circuit costing
    `2^q_a − 1` — the paper is CONSERVATIVE (over-counts by exactly the one merged-AND root), NOT
    over-optimistic.  (This is the rigorous version of the check: the count rides a circuit PROVEN to
    compute the right lookup, so it cannot be hiding compilation cost.) -/
theorem cainxu_lookup_faithful_not_overoptimistic
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase d ctrl base : Nat)
    (hpos_inj : ∀ j k, j < W → k < W → pos j = pos k → j = k) (f : Nat → Bool)
    (h1 : ∀ i j, i < d → j < W → ancBase + i ≠ pos j)
    (h2 : ∀ i i', i < d → i' < d → ancBase + i ≠ addrBase + i')
    (h3 : ∀ i j, i < d → j < W → addrBase + i ≠ pos j)
    (h4 : ∀ j, j < W → ctrl ≠ pos j)
    (h5 : ∀ i, i < d → ctrl ≠ ancBase + i)
    (h6 : ∀ i, i < d → f (ancBase + i) = false) :
    (∀ j, j < W →
        EGate.applyNat (unaryQROMAt pos W T addrBase ancBase d ctrl base) f (pos j)
          = xor (f (pos j))
              (f ctrl && (T (base + decodeReg (fun i => addrBase + i) d f)).testBit j))
    ∧ EGate.toffoli (unaryQROMAt pos W T addrBase ancBase d ctrl base) = 2 ^ d - 1
    ∧ EGate.toffoli (unaryQROMAt pos W T addrBase ancBase d ctrl base) + 1 = 2 ^ d := by
  refine ⟨unaryQROMAt_selects_word pos W T addrBase ancBase hpos_inj d ctrl base f h1 h2 h3 h4 h5 h6,
          toffoli_unaryQROMAt pos W T addrBase ancBase d ctrl base, ?_⟩
  rw [toffoli_unaryQROMAt]
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## ANTI-CHEAT GATE — the ≈50/50 verdict and the genuine paper error are axiom-clean
  (⊆ {propext, Classical.choice, Quot.sound}).  Persistent regression guard.
  ══════════════════════════════════════════════════════════════════════════════
-/
#verify_clean FormalRV.Audit.CainXu2026.ResourceCheck.cainxu_50_50_supported_by_full_schedule
#verify_clean FormalRV.Audit.CainXu2026.ResourceCheck.cainxu_E10_tau_toff_inconsistent
#verify_clean FormalRV.Audit.CainXu2026.ResourceCheck.split_plain_add_is_lookup_heavy

end FormalRV.Audit.CainXu2026.ResourceCheck
