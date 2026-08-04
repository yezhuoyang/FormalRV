/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · THE PAPER'S OWN ARITHMETIC, RECHECKED
  ──────────────────────────────────────────────────────────────────────────────
  A companion to `L4_Code.lean`'s `ResourceBounds` brackets.  Where that file
  brackets the paper's headline between a floor and a naive ceiling, this file
  reconstructs the paper's space and time ledgers FROM THE PAPER'S OWN FORMULAS and
  checks that they close.  Everything here is closed `Nat` arithmetic on numbers read
  off arXiv:2603.28627; the point is that a number nobody recomputed is not a checked
  number, and four of the entries below had not been recomputed in this repository.

  ## What closes (§1–§3)

  The paper's space accounting is internally EXACT.  The footprint convention
  `N ≃ n + ⌊(n−k)/2⌋` (Ext. Data Table 1), applied to the five codes of Ext. Data
  Table 2, reproduces every entry of the zone breakdown (Ext. Data Table 5) and all
  four architecture totals, to the digit.  The operation-zone figures `N_𝒜` are
  likewise exactly the sums of the ancilla systems of Ext. Data Table 3 counted as
  (qubits + X-checks).  None of this was previously reconstructed here; `L4_Code`
  passes `n` where the paper's own accounting uses `N` (§4).

  ## What does NOT close (§4–§6) — four findings

  * **F1 — cycle time is 1 ms, not 1 µs.**  `Hardware.cainxu_hw` records
    `cycle_time_us_tenths := 10`.  The paper assumes a 1 ms stabilizer cycle
    (main.tex:177, :226).  The repository is also internally inconsistent: the
    `ResourceBounds` in `L4_Code` pass `cycle = 1000` µs, i.e. the correct 1 ms.
  * **F2 — the paper's own `τ_Toff` for RSA/space-efficient does not follow from its
    own inputs.**  `0.5·25 + 0.5·71 = 48`, and the paper states `≈43` (main.tex:723).
  * **F3 — the 4,961-qubit "gap" is a unit mismatch, not the paper's unconstructed
    factory-sharing.**  `L4_Code.lp20_qubit_bounds.upper` uses `n` where the paper
    uses `N`, triple-counts a resource zone that is already a total, and mixes the
    space-efficient `N_𝒜` with the balanced processor.  Rebuilt on the paper's own
    decomposition, the gap against the paper's own total is ZERO.
  * **F4 — the recorded headline is a different paper's number.**  RSA-2048 at
    ~10,000 qubits costs `4×10^4` days in this paper; "1 million qubits and 1 week"
    is the paper's citation of the surface-code estimate it compares against
    (main.tex:179).

  No `sorry`, no `axiom`, no `native_decide`.  Concrete closed instances only.
-/
import FormalRV.Audit.CainXu2026.L4_Code
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.Ledger

open FormalRV.Framework.Resource
open FormalRV.Audit.CainXu2026

/-! ## §1. The paper's footprint convention and its five codes.

Ext. Data Table 1: "`N_i ≃ n_i + ⌊(n_i − k_i)/2⌋`" — data qubits plus ONE basis of
stabilizer ancillas, the X- and Z-stabilizers being measured sequentially. -/

/-- The paper's qubit footprint of an `[[n, k, ·]]` code (Ext. Data Table 1). -/
def N (n k : Nat) : Nat := n + (n - k) / 2

/-- The five codes of Ext. Data Table 2, as `(n, k, d)`. -/
def bb18      : Nat × Nat × Nat := (248, 10, 18)     -- processor / factory
def lpProc20  : Nat × Nat × Nat := (1122, 148, 20)   -- lp₂₀^{3,5}, balanced processor
def lpMem16   : Nat × Nat × Nat := (2610, 744, 16)   -- lp₁₆^{3,7}
def lpMem20   : Nat × Nat × Nat := (4350, 1224, 20)  -- lp₂₀^{3,7}, the study's memory
def lpMem24   : Nat × Nat × Nat := (5278, 1480, 24)  -- lp₂₄^{3,7}
def surf7     : Nat × Nat × Nat := (49, 1, 7)        -- cultivation surface code

/-- **Ext. Data Table 2 is internally consistent with the LP construction.**  For a
`3 × 7` seed over a ring of order ℓ, `n = (r_A² + n_A²)·ℓ = 58·ℓ`; the three memory
codes are ℓ = 45, 75, 91.  The `3 × 5` processor is `n = 34·ℓ` at ℓ = 33.
(Eq. (1) of the paper, checked against the stated `n`.) -/
theorem lp_n_matches_construction :
    lpMem16.1 = (3 * 3 + 7 * 7) * 45
    ∧ lpMem20.1 = (3 * 3 + 7 * 7) * 75
    ∧ lpMem24.1 = (3 * 3 + 7 * 7) * 91
    ∧ lpProc20.1 = (3 * 3 + 5 * 5) * 33 := ⟨rfl, rfl, rfl, rfl⟩

/-- ...and the stated `k` really does exceed the construction's lower bound
`k ≥ (n_A − r_A)²·ℓ`, as the paper claims ("slightly exceeding the lower bound"). -/
theorem lp_k_exceeds_lower_bound :
    (7 - 3) * (7 - 3) * 45 = 720 ∧ (720 : Nat) < 744
    ∧ (7 - 3) * (7 - 3) * 75 = 1200 ∧ (1200 : Nat) < 1224
    ∧ (7 - 3) * (7 - 3) * 91 = 1456 ∧ (1456 : Nat) < 1480
    ∧ (5 - 3) * (5 - 3) * 33 = 132 ∧ (132 : Nat) < 148 := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩ <;> omega

/-- ...and those `k` really are the ones tabulated above. -/
theorem lp_k_values :
    lpMem16.2.1 = 744 ∧ lpMem20.2.1 = 1224 ∧ lpMem24.2.1 = 1480
    ∧ lpProc20.2.1 = 148 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### §1.1 A derived cross-check the paper does not state.

`LP(A, A†)` has `r_A · n_A · ℓ` X-checks and as many Z-checks, so if every check were
independent the code would have exactly `n − 2 r_A n_A ℓ = (n_A − r_A)² ℓ` logicals —
the construction's lower bound.  The published `k` therefore MEASURES the rank
deficiency of the check matrices: `k − (n_A − r_A)²ℓ` redundant checks.

Doing this for all four codes gives **24, 24, 24 and 16** — the three `3 × 7` codes
share a deficiency independent of ℓ ∈ {45, 75, 91}, and the `3 × 5` code has its own.
Four numbers reported independently in Ext. Data Table 2 are thus mutually consistent
in a way that no single one of them constrains, which is evidence the table is a
computation rather than a transcription.  (`|S_X| = 1575` for `lp₂₀^{3,7}` and `945`
for `lp₁₆^{3,7}` were evaluated directly on `QEC.Instances`, whose seed matrices are
the paper's eqs. (3), (5), (7), (9) verbatim.) -/

/-- Check-matrix row count of `LP(A, A†)` for an `r_A × n_A` seed over a ring of
order ℓ: `r_A · n_A · ℓ` rows in each of `H_X` and `H_Z`. -/
def lpChecks (rA nA l : Nat) : Nat := rA * nA * l

/-- **The rank deficiency of each published code.** -/
theorem lp_rank_deficiency :
    744 - (2610 - 2 * lpChecks 3 7 45) = 24
    ∧ 1224 - (4350 - 2 * lpChecks 3 7 75) = 24
    ∧ 1480 - (5278 - 2 * lpChecks 3 7 91) = 24
    ∧ 148 - (1122 - 2 * lpChecks 3 5 33) = 16 := ⟨rfl, rfl, rfl, rfl⟩

/-- ...and the "if every check were independent" figure IS the construction's stated
lower bound `(n_A − r_A)² ℓ`, so the deficiency is measured against the paper's own
Eq. (1) and not against an invented baseline. -/
theorem lp_independent_count_is_the_lower_bound :
    2610 - 2 * lpChecks 3 7 45 = (7 - 3) * (7 - 3) * 45
    ∧ 4350 - 2 * lpChecks 3 7 75 = (7 - 3) * (7 - 3) * 75
    ∧ 5278 - 2 * lpChecks 3 7 91 = (7 - 3) * (7 - 3) * 91
    ∧ 1122 - 2 * lpChecks 3 5 33 = (5 - 3) * (5 - 3) * 33 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## §2. ★ THE ZONE BREAKDOWN (Ext. Data Table 5), REBUILT FROM THE FORMULA. -/

/-- Memory-zone footprints. -/
theorem memory_zone_footprints :
    N lpMem20.1 lpMem20.2.1 = 5913 ∧ N lpMem24.1 lpMem24.2.1 = 7177 := ⟨rfl, rfl⟩

/-- Processor-zone footprints: `bb₁₈` for space-efficient, `lp₂₀^{3,5}` for balanced. -/
theorem processor_zone_footprints :
    N bb18.1 bb18.2.1 = 367 ∧ N lpProc20.1 lpProc20.2.1 = 1609 := ⟨rfl, rfl⟩

/-- **The resource zone is `5·N_f + k_f·N_s` (main.tex:515), = 2,565.**  Five `bb₁₈`
factory blocks and ten distance-7 surface-code patches for `|T⟩` cultivation.  Note
this is the WHOLE zone, not one factory — §4 shows `L4_Code` multiplies it by three. -/
theorem resource_zone_is_2565 :
    5 * N bb18.1 bb18.2.1 + bb18.2.1 * N surf7.1 surf7.2.1 = 2565 := rfl

/-! ### §2.1 The operation zone `N_𝒜`, from Ext. Data Table 3.

The paper reports each ancilla system as `(qubits, X-checks, Z-checks)` and says the
zone holds `max(|𝒜_m| + |𝒜_p| + |𝒜_f|)` counting "only one basis of ancilla qubits"
(main.tex:626).  Taking that basis to be the X-checks reproduces all four published
`N_𝒜` exactly — which also FIXES the convention, since the Z-check reading does not. -/

/-- Ancilla systems of Ext. Data Table 3, as `(qubits, X-checks)`. -/
def anc_mem20  : Nat × Nat := (342, 200)   -- 𝒜_m on lp₂₀^{3,7}, |P̄| = 1
def anc_mem24  : Nat × Nat := (364, 208)   -- 𝒜_m on lp₂₄^{3,7}, |P̄| = 1
def anc_procBB : Nat × Nat := (189, 104)   -- 𝒜_p on bb₁₈,       |P̄| = 9
def anc_procLP : Nat × Nat := (813, 460)   -- 𝒜_p on lp₂₀^{3,5}, |P̄| = 69
def anc_fact   : Nat × Nat := (39, 20)     -- 𝒜_f on bb₁₈,       |P̄| = 1

/-- One ancilla system's footprint: its qubits plus one basis of checks. -/
def ancN (a : Nat × Nat) : Nat := a.1 + a.2

/-- **★ ALL FOUR `N_𝒜` REPRODUCE EXACTLY** (main.tex:489, Ext. Data Table 5). -/
theorem operation_zone_totals :
    ancN anc_mem20 + ancN anc_procBB + ancN anc_fact = 894
    ∧ ancN anc_mem24 + ancN anc_procBB + ancN anc_fact = 924
    ∧ ancN anc_mem20 + ancN anc_procLP + ancN anc_fact = 1874
    ∧ ancN anc_mem24 + ancN anc_procLP + ancN anc_fact = 1904 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The convention is PINNED, not fitted.**  Reading the Z-checks instead of the
X-checks gives 819, not 894 — so the agreement above is a genuine reconstruction of
the paper's accounting and not a free parameter.  (Z-check counts, Ext. Data Table 3:
143 for `𝒜_m` on lp₂₀, 86 for `𝒜_p` on bb₁₈, 20 for `𝒜_f`.) -/
theorem operation_zone_zbasis_disagrees :
    (342 + 143) + (189 + 86) + (39 + 20) = 819 ∧ (819 : Nat) ≠ 894 := by
  refine ⟨rfl, ?_⟩
  omega

/-! ### §2.1b ★★★★★★ THE OPERATION ZONE CANNOT HOST TWO PROCESSOR SURGERIES.

This is the resource statement behind the paper's own serialisation.  main.tex:446 says the PPMs
"are implemented using *low-rate surgery* ... such that **one logical operator** of the above form
**is measured at a time using a single surgery gadget**", and main.tex:448/455 size the zone as
`max (|𝒜_m| + |𝒜_p| + |𝒜_f|)` — one ancilla system per zone, dynamically reconfigured.

Below is WHY it is sized that way, as arithmetic on the paper's own Table 3 rather than as prose.
The `= … + k` form is deliberate: an exact deficit cannot be satisfied by an inequality that has
been loosened to fit.  Clauses 3–4 are the DISCRIMINATING control — the same predicate ACCEPTS two
`bb₁₈` processor gadgets, so a refusal is attributable to the `lp₂₀^{3,5}` processor code and not to
the shape of the inequality.

⚠ This is a SPACE claim about ancilla footprints.  It says nothing about anticommutation, about
whether two such surgeries would be fault-tolerant, or about routing. -/

/-- **★★★★★★ TWO `lpproc` PROCESSOR GADGETS OVERFLOW THE BALANCED OPERATION ZONE, AT BOTH MEMORY
BUDGETS — and the deficit is exact.**  Clauses 3–4 are the control: two `bb₁₈` gadgets DO fit the
space-efficient zone, with slack, and stop fitting exactly when `𝒜_m` and `𝒜_f` are held
co-resident — which main.tex:445's dominant `Z̄ᵢ P̄` instruction requires, since it measures across
the memory and processor blocks at once. -/
theorem operation_zone_refuses_two_processor_gadgets :
    -- BALANCED (𝒜_p on lp₂₀^{3,5}): two gadgets exceed the whole zone, alone, by 672 / 642.
    2 * ancN anc_procLP = (ancN anc_mem20 + ancN anc_procLP + ancN anc_fact) + 672
    ∧ 2 * ancN anc_procLP = (ancN anc_mem24 + ancN anc_procLP + ancN anc_fact) + 642
    -- SPACE-EFFICIENT (𝒜_p on bb₁₈): two DO fit, with 308 to spare — the discriminating control.
    ∧ 2 * ancN anc_procBB + 308 = ancN anc_mem20 + ancN anc_procBB + ancN anc_fact
    -- ...but not once 𝒜_m and 𝒜_f are co-resident, as `Z̄ᵢ P̄` needs: short by exactly 293.
    ∧ ancN anc_mem20 + 2 * ancN anc_procBB + ancN anc_fact
        = (ancN anc_mem20 + ancN anc_procBB + ancN anc_fact) + 293 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **THE PRICE OF BUYING THE SECOND GADGET**, against the Ext. Data Table 5 totals: `+293` qubits
on the space-efficient architecture (9,739 → 10,032) and `+1,273` on the balanced one
(11,961 → 13,234).  A second concurrent processor surgery costs 3.0% / 10.6% of the machine. -/
theorem second_processor_gadget_price :
    9739 + ancN anc_procBB = 10032 ∧ 11961 + ancN anc_procLP = 13234 :=
  ⟨rfl, rfl⟩

/-- **AND THE SINGLE GADGET IS ALREADY MOST OF ITS OWN DATA BLOCK.**  `𝒜_p` on `lp₂₀^{3,5}` is 813
ancilla qubits against a 1,122-qubit code block (main.tex:59, Ext. Data Table 3) — 72%.  Two would
exceed the data block they act on.  This is the resource reason why, at real code scale, the
parallel-PPM question is not a scheduling question. -/
theorem processor_ancilla_vs_data_block :
    anc_procLP.1 = 813 ∧ 2 * anc_procLP.1 = 1626 ∧ 1122 < 1626 := by
  refine ⟨rfl, rfl, ?_⟩
  omega

/-! ### §2.2 The four architecture totals -/

/-- Total physical qubits of an architecture: the four zones. -/
def archTotal (mem proc res op : Nat) : Nat := mem + proc + res + op

/-- **★ EXT. DATA TABLE 5 CLOSES, TO THE DIGIT.**  Space-efficient and balanced,
each with the `lp₂₀^{3,7}` or `lp₂₄^{3,7}` memory. -/
theorem architecture_totals :
    archTotal 5913 367 2565 894 = 9739      -- space-efficient, lp₂₀ memory
    ∧ archTotal 7177 367 2565 924 = 11033   -- space-efficient, lp₂₄ memory
    ∧ archTotal 5913 1609 2565 1874 = 11961 -- balanced,        lp₂₀ memory
    ∧ archTotal 7177 1609 2565 1904 = 13255 -- balanced,        lp₂₄ memory
    := ⟨rfl, rfl, rfl, rfl⟩

/-- The RSA-relevant reading: the study's `lp₂₀^{3,7}` memory gives 9,739 qubits in the
space-efficient architecture and 11,961 in the balanced one. -/
theorem rsa_qubit_counts_lp20 :
    archTotal 5913 367 2565 894 = 9739 ∧ archTotal 5913 1609 2565 1874 = 11961 :=
  ⟨rfl, rfl⟩

/-! ## §3. ★ THE PER-TOFFOLI TIME LEDGER (main.tex §E), RECHECKED.

The paper's per-Toffoli surgery-cycle multipliers, in units of `τ_s = 2d_p/3`.  All
figures below are derived from the paper's own closed forms; §3.2 is the one that does
not reproduce the paper's stated total. -/

/-- Adder, split across computation units: `τ_adder = 25 q_A τ_s` over `q_A` Toffolis
(main.tex:642). -/
def tauAdderSplit : Nat := 25

/-- Controlled adder: `τ = 30 q_A τ_s` over `2 q_A` Toffolis (main.tex:648), hence 15
per Toffoli — the paper's own halving, made explicit. -/
theorem ctrl_adder_per_toffoli : 30 / 2 = 15 := rfl

/-- Adder that FITS the processor: `13 q_A τ_s` over `q_A` Toffolis (main.tex:653). -/
def tauAdderFits : Nat := 13

/-- Space-efficient lookup, per Toffoli: `15 q_w / (k_p − 3)` (main.tex:699).  At
`q_w = 33`, `k_p = 10` this is `495/7 = 70.7`, which the paper rounds to 71. -/
theorem lookup_space_efficient_rsa : 15 * 33 = 495 ∧ 495 / 7 = 70 ∧ 495 - 7 * 70 = 5 :=
  ⟨rfl, rfl, rfl⟩

/-- Balanced lookup that FITS, per Toffoli: `4 q_w / 2^{q_a} + 5` (main.tex:681).  At
`q_w = 33`, `q_a = 6`: `132/64 + 5 = 7.06`, the paper's 7. -/
theorem lookup_balanced_rsa : 4 * 33 / 64 + 5 = 7 := rfl

/-- Balanced lookup for ECC: `5 q_w / (k_p − 2 q_a)` (main.tex:687) at `q_w = 256`,
`k_p = 148`, `q_a = 16`: `1280/116 = 11.03`, the paper's 11. -/
theorem lookup_balanced_ecc : 5 * 256 / (148 - 2 * 16) = 11 := rfl

/-- Space-efficient lookup for ECC: `15·256/7 = 548.6`, the paper's 550. -/
theorem lookup_space_efficient_ecc : 15 * 256 / 7 = 548 := rfl

/-! ### §3.1 The three totals that DO reproduce -/

/-- Working in tenths to keep the 50/50 and 40/50/10 splits exact in `Nat`. -/
def blend2 (w₁ c₁ w₂ c₂ : Nat) : Nat := (w₁ * c₁ + w₂ * c₂) / 10
def blend3 (w₁ c₁ w₂ c₂ w₃ c₃ : Nat) : Nat := (w₁ * c₁ + w₂ * c₂ + w₃ * c₃) / 10

/-- **RSA, balanced: `0.5·13 + 0.5·7 = 10 τ_s`** — reproduces main.tex:729. -/
theorem tauToff_rsa_balanced : blend2 5 13 5 7 = 10 := rfl

/-- **ECC, space-efficient: `0.4·25 + 0.5·15 + 0.1·550 = 72.5 τ_s`** — the paper's 72
(main.tex:741). -/
theorem tauToff_ecc_space : blend3 4 25 5 15 1 550 = 72 := rfl

/-- **ECC, balanced: `0.4·25 + 0.5·15 + 0.1·11 = 18.6 τ_s`** — the paper's 19
(main.tex:746). -/
theorem tauToff_ecc_balanced : blend3 4 25 5 15 1 11 = 18 ∧ 186 - 180 = 6 :=
  ⟨rfl, rfl⟩

/-! ### §3.2 ★ F2 — THE ONE THAT DOES NOT REPRODUCE -/

/-- **★ F2.**  RSA in the space-efficient architecture.  The paper's inputs are
`τ_adder = 25 τ_s`, `τ_lookup ≈ 71 τ_s`, split 50/50 (main.tex:721).  Their blend is
**48**, and the paper states `≈43` (main.tex:723).  The two differ by 11.6%. -/
theorem F2_rsa_space_efficient_blend_is_48 :
    blend2 5 25 5 71 = 48 ∧ (48 : Nat) ≠ 43 := by
  refine ⟨rfl, ?_⟩
  omega

/-- **F2, localised.**  Substituting the CONTROLLED-adder multiplier 15 for the adder
multiplier 25 recovers the paper's 43 exactly.  We report this as the likely
transcription rather than as a claim about the authors' intent: it is the unique
single-input substitution among the paper's own four multipliers that closes the gap. -/
theorem F2_ctrl_adder_substitution_recovers_43 :
    blend2 5 15 5 71 = 43 := rfl

/-- ...and the substitution really is a substitution of one paper quantity for
another, not an arbitrary fit: 15 is `τ_ctrl-adder` per Toffoli (main.tex:648) and 25
is `τ_adder` per Toffoli (main.tex:642). -/
theorem F2_the_two_multipliers_are_the_papers :
    tauAdderSplit = 25 ∧ 30 / 2 = 15 := ⟨rfl, rfl⟩

/-! ## §4. ★ F3 — THE 4,961-QUBIT "GAP" IS A UNIT MISMATCH.

`L4_Code.lp20_qubit_bounds` sets
`upper := qubitUpper 4350 1122 2565 894 900 = 14,961` and `reported := 10,000`, and
`lp20_qubit_gap` names the difference the paper's unconstructed factory-sharing.
Three separate mismatches produce it. -/

/-- The bracket as `L4_Code` builds it. -/
theorem repo_upper_is_14961 : qubitUpper 4350 1122 2565 894 900 = 14961 := rfl

/-- **Mismatch (a) — `n` where the paper uses `N`.**  The memory and processor terms
are raw code lengths, not footprints, so the stabilizer ancillas of BOTH zones are
missing: 4350 vs 5913 and 1122 vs 1609. -/
theorem F3a_n_vs_N :
    N lpMem20.1 lpMem20.2.1 - lpMem20.1 = 1563
    ∧ N lpProc20.1 lpProc20.2.1 - lpProc20.1 = 487 := ⟨rfl, rfl⟩

/-- **Mismatch (b) — the resource zone is tripled.**  2,565 is already
`5·N_f + k_f·N_s`, the WHOLE zone (§2, main.tex:515); `qubitUpper` multiplies it by
three, adding 5,130 qubits that do not exist.  This single term exceeds the entire
named gap. -/
theorem F3b_resource_zone_tripled :
    3 * 2565 - 2565 = 5130 ∧ 4961 < 5130 := by
  refine ⟨rfl, ?_⟩
  omega

/-- **Mismatch (c) — the architectures are mixed.**  `N_𝒜 = 894` is the
SPACE-EFFICIENT operation zone (`bb₁₈` processor); `n_p = 1122` is the BALANCED
processor.  No architecture in Ext. Data Table 5 pairs them: the balanced operation
zone is 1,874. -/
theorem F3c_architectures_mixed : 1874 - 894 = 980 := rfl

/-- **★ F3 — REBUILT ON THE PAPER'S OWN DECOMPOSITION, THE GAP IS ZERO.**  Against the
paper's own balanced/`lp₂₀` total there is nothing left to attribute to
factory-sharing or multi-block packing.  This does NOT show the paper's
factory-sharing claim is constructed — it shows the 4,961 figure was never evidence
about it. -/
theorem F3_corrected_gap_is_zero :
    archTotal 5913 1609 2565 1874 = 11961
    ∧ 11961 - archTotal 5913 1609 2565 1874 = 0 := ⟨rfl, rfl⟩

/-- The size of the misattribution: the repository's ceiling exceeds the paper's own
architecture total by 3,000 qubits, on the same memory code. -/
theorem F3_ceiling_overshoot : 14961 - 11961 = 3000 := rfl

/-! ## §5. ★ F1 — THE CYCLE TIME IS 1 ms.

main.tex:177 — "Here we assume a 1 ms stabilizer measurement cycle."  main.tex:226 —
"we plot the number of days required for RSA-2048 and ECC-256, assuming 1 ms per
cycle."  The repository records 1 µs in `Hardware.cainxu_hw`, while `L4_Code`'s own
`ResourceBounds` pass `cycle = 1000` µs.  Both cannot be right. -/

/-- `cainxu_hw` records a tenth-µs field of 10, i.e. 1 µs. -/
theorem F1_hardware_records_1us : cainxu_hw.cycle_time_us_tenths = 10 := rfl

/-- The paper's cycle in the same units would be 10,000 tenths of a µs. -/
theorem F1_paper_cycle_in_same_units : 1000 * 10 = 10000 := rfl

/-- **★ F1 — a factor of 1,000, and the repository is internally inconsistent about
it**: `lp20_time_bounds` already uses `cycle = 1000` µs (= 1 ms), the paper's value,
while `cainxu_hw` records 1 µs.  Any resource line reading the hardware record rather
than the hard-coded literal is off by three orders of magnitude. -/
theorem F1_inconsistency :
    cainxu_hw.cycle_time_us_tenths = 10
    ∧ perToffoli 13 1000 = 13000
    ∧ 10000 / 10 = 1000 := ⟨rfl, rfl, rfl⟩

/-! ## §6. ★ F4 — THE RECORDED HEADLINE BELONGS TO ANOTHER PAPER.

`README.md` heads this audit folder with "RSA-2048 in ~10,000 physical qubits, in
~1 week (with parallelisation)".  The paper's RSA figures are: 9,739 qubits at
`4×10^4` days (space-efficient), 11,961 at `1×10^4` days (balanced), and ~102,000 at
**97 days** (time-efficient, `P = 1,160`).  Ten thousand qubits and one week never
co-occur.  "1 million qubits and 1 week" is the paper's report of the surface-code
estimate it compares itself against (main.tex:179), and "~10,000 qubits" is its
ECC-256 figure (main.tex:164), not its RSA figure. -/

/-- Days in a week, and the paper's three RSA runtimes in days. -/
theorem F4_rsa_runtimes_in_days :
    (7 : Nat) < 97 ∧ (97 : Nat) < 10000 ∧ (10000 : Nat) < 40000 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **★ F4.**  The fastest RSA architecture in the paper is 97 days — a factor of
~14 slower than "one week" — and it costs ~102,000 qubits, an order of magnitude more
than the recorded 10,000.  The 10,000-qubit architecture costs `4×10^4` days. -/
theorem F4_headline_mismatch :
    97 / 7 = 13
    ∧ 102000 / 9739 = 10
    ∧ 40000 / 7 = 5714 := ⟨rfl, rfl, rfl⟩

/-! ## §7. THE GATE. -/

#verify_clean lp_n_matches_construction
#verify_clean lp_k_exceeds_lower_bound
#verify_clean lp_k_values
#verify_clean lp_rank_deficiency
#verify_clean lp_independent_count_is_the_lower_bound
#verify_clean memory_zone_footprints
#verify_clean processor_zone_footprints
#verify_clean resource_zone_is_2565
#verify_clean operation_zone_totals
#verify_clean operation_zone_zbasis_disagrees
#verify_clean operation_zone_refuses_two_processor_gadgets
#verify_clean second_processor_gadget_price
#verify_clean processor_ancilla_vs_data_block
#verify_clean architecture_totals
#verify_clean rsa_qubit_counts_lp20
#verify_clean ctrl_adder_per_toffoli
#verify_clean lookup_space_efficient_rsa
#verify_clean lookup_balanced_rsa
#verify_clean lookup_balanced_ecc
#verify_clean lookup_space_efficient_ecc
#verify_clean tauToff_rsa_balanced
#verify_clean tauToff_ecc_space
#verify_clean tauToff_ecc_balanced
#verify_clean F2_rsa_space_efficient_blend_is_48
#verify_clean F2_ctrl_adder_substitution_recovers_43
#verify_clean F2_the_two_multipliers_are_the_papers
#verify_clean repo_upper_is_14961
#verify_clean F3a_n_vs_N
#verify_clean F3b_resource_zone_tripled
#verify_clean F3c_architectures_mixed
#verify_clean F3_corrected_gap_is_zero
#verify_clean F3_ceiling_overshoot
#verify_clean F1_hardware_records_1us
#verify_clean F1_paper_cycle_in_same_units
#verify_clean F1_inconsistency
#verify_clean F4_rsa_runtimes_in_days
#verify_clean F4_headline_mismatch

end FormalRV.Audit.CainXu2026.Ledger
