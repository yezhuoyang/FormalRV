/-
  FormalRV.Audit.GidneyEkera2021.SemanticLedger
  ════════════════════════════════════════════════════════════════════════════
  GE2021 (arXiv:1905.09749) SEMANTIC LEDGER — what is welded to what, honestly.

  This is a routing/ledger file, NOT a new theorem.  It `#check`s the three real
  GE2021 headlines and `#print axioms` the closed ones, and it states — in prose
  that the cited theorems actually back — the three DISTINCT tiers that must NOT
  be conflated.  No claim here is stronger than the theorem it points at.

  ┌─ TIER 1.  STANDARD ORDER-FINDING coset/runway closure — FAITHFUL, CLOSED. ──┐
  │ `gidney_inplace_coset_factoring_succeeds_circuit_prepared`                   │
  │   (`CosetFactoringCircuitPrepared.lean`).  The concrete REVERSIBLE coset/    │
  │   runway machine `physRunwayOracle` — NOT the measured count-optimal         │
  │   `modExpAt` — run as a genuine circuit on |0…0⟩ (the `_eq_fullCircuit`      │
  │   conjunct), outputs a nontrivial factor of `N` with probability             │
  │   `≥ κ/(log₂N)⁴ − 2m·√(8·numWin/2^cm)`.  Kernel-clean.  This is the          │
  │   single-register order-finding semantic closure for the coset technique.    │
  └──────────────────────────────────────────────────────────────────────────────┘
  ┌─ TIER 2.  RESOURCE WELD — SAME-OBJECT, but a DIFFERENT object from Tier 1. ─┐
  │ `ge2021_oracle_correct_AND_counted_AND_bound` (`ModExpAtSameObjectWeld`).    │
  │   For ONE gate `measWindowedModNEncodeGate`, all three on the IDENTICAL      │
  │   term: (1) oracle correctness, (2) Toffoli count, (3) Shor bound            │
  │   `≥ κ/(log₂N)⁴`.                                                            │
  │   ⚠️  The paper's headline `2.58×10⁹` / `2.7×10⁹` STACKED `modExpAt` figure  │
  │   is NOT welded to this — nor to Tier 1.  It is the count of the *stacked*   │
  │   `modExpAt`, whose only proven value is one inner multiply-add block's      │
  │   coset value (`WorkloadAssembly`).  Do NOT claim the stacked figure rides   │
  │   any semantic theorem unless a same-object theorem on the stacked circuit   │
  │   is proved.  Tier 1 (`physRunwayOracle`) and Tier 2                         │
  │   (`measWindowedModNEncodeGate`) are SEPARATE syntactic objects.             │
  └──────────────────────────────────────────────────────────────────────────────┘
  ┌─ TIER 3.  PAPER-FAITHFUL EKERÅ–HÅSTAD short-DLP closure — OPEN. ────────────┐
  │ `ge2021_ekera_hastad_per_run` (`EkeraHastad.lean`).  Per-run `≥ 1/8` on the  │
  │   EH measurement FORMULA `ehProb` + deterministic factor recovery.           │
  │   Kernel-clean, but CARRIES obligation (i): `ehProb` is proven equal to the  │
  │   Born probability of the EH QFT/measurement only MODULO the abstracted      │
  │   post-oracle `twoRegOracleState` (`prob_partial_meas_eq_ehCircuitMeasProb`).│
  │ `ge2021_ekera_hastad_amplified` — the push-to-1 bound, CONDITIONAL on an     │
  │   `EkeraDLPSuccess` witness (carries the Lemma-1/Lemma-2 lattice             │
  │   obligations, (ii)).                                                        │
  │   STILL OPEN: the real two-register modular-exponentiation oracle →          │
  │   `twoRegOracleState` seam (target stated in `EkeraHastadFaithfulOracleWeld` │
  │   — and note the integer-exponent vs group-element subtlety flagged there),  │
  │   plus the amplified lattice obligations.  The non-faithful `ehOracleGate`   │
  │   stand-in is NOT wired into any of this (documented dead-end).              │
  └──────────────────────────────────────────────────────────────────────────────┘
-/
import FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
import FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld
import FormalRV.Audit.GidneyEkera2021.EkeraHastad

namespace FormalRV.Audit.GidneyEkera2021.SemanticLedger

-- ── TIER 1: order-finding coset/runway closure on the reversible physRunwayOracle ──
#check @FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared
#print axioms FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared

-- ── TIER 2: resource weld on the SINGLE measured count-optimal gate (NOT the stacked figure) ──
#check @FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound
#print axioms FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound

-- ── TIER 3: EH per-run (on the ehProb FORMULA, modulo twoRegOracleState) + amplified (conditional) ──
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_amplified

end FormalRV.Audit.GidneyEkera2021.SemanticLedger
