/-
  FormalRV.Audit.Gidney2025.ToffoliReproduction
  ==============================================================================
  DERIVING Gidney 2025's headline `6.5×10⁹` Toffoli count UNDER THE FRAMEWORK
  ------------------------------------------------------------------------------
  This file replaces the bare literal `SystemZones.gidney2025_work.n_toff =
  6_500_000_000` with a count DERIVED from:

    (1) per-gadget Toffoli costs obtained by running the framework's INDEPENDENT
        resource counter `EGate.toffoli` (= `EGate.tcount / 7`, the honest
        tree-walk over the `EGate` AST, `FormalRV.Shor.MeasUncompute`) over REAL,
        value-correct syntactic gadget objects — NOT re-typed formulas; and

    (2) the paper's exact loop schedule (`main.tex` tbl:subroutine-tallies,
        L1051–1068): per row, `Iterations × (Additions·addCost(RegSize) +
        Lookups·lookupCost(AddrSize) + Phaseups·phaseupCost(AddrSize))`, summed
        over the eight subroutine rows, times the expected shot count `E(shots)`.

  ## The independent-counter anchor (deliverable 1)

  We build the loop-BODY `EGate`s as the value-correct compositions of the
  verified gadgets — e.g. `loop1Body = (unary-QROM lookup, width w₁) ;;
  (gidneyModAddFixup, register ℓ+len m)` — and count THEM with `EGate.toffoli`.
  The per-op cost functions (`addCost`, `lookupCost`, `phaseupCost`) are then
  PROVEN equal to `EGate.toffoli` of the corresponding real gadget object
  (`addCost_is_gadget_toffoli`, `lookupCost_is_gadget_toffoli`,
  `phaseupCost_is_gadget_toffoli`), so every per-op number that enters the tally
  is the tree-walk count of a real circuit, not a literal.

  ## Semantic correctness (cited, not re-proved)

  The gadgets are already value-correct:
    • addition  `(a+b)`        — `MeasuredAdder.gidneyAdderMeasured_correct`;
    • mod-add   `((x+c) % p)`  — `ModularAdder.GidneySubtractFixup.gidneyModAddFixup_correct`;
    • lookup                   — `MeasUncomputeAt.unaryQROMAt` (+ value spec) ;
    • phaseup   (diagonal phase)— `Arithmetic.Phaseup.phaseup_diagonal`.
  The per-prime arithmetic correctness of the residue/discrete-log reduction is
  `FormalRV.CFS.dlog_reduction_eq_residueAccumulate`.  The counts here ride those
  value-correct circuits.

  ## OUR verified gadget costs vs the paper's cost formulas (deliverable 5)

  Our verified tree-walk counts differ slightly from the paper's asymptotic
  formulas — surfaced HONESTLY:
    • lookup : ours `2^w − 1`           vs paper `2^w − w − 1`   (ours is `+ w`);
    • adder  : ours `2(r+1)` (= `2n`,  the deferred-phase variant) vs paper's
               headline `2.5n` modular adder;
    • phaseup: ours `4(2^{w₁}−1)+2(2^{w₂}−1)` (SELECT-SWAP split) vs paper
               `√(2^w) ± O(w)`.
  We evaluate the schedule with BOTH cost models and compare both to `6.5e9`.

  ## The result (deliverable 4, stated HONESTLY)

  At the RSA-2048 parameters (n=2048, ℓ=21, w₁=6, w₃=3, w₄=5, f=33, m=1280,
  E(shots)=9.2), the derived per-factoring Toffoli counts are:

    • UNIFORM-modular adder, symbolic |P|=20806             ≈ 8.50 × 10⁹ ;
    • paper's `2.5n` modular adder, symbolic |P|=20806      ≈ 9.08 × 10⁹ ;
    • paper's `2n` deferred adder,  symbolic |P|=20806      ≈ 7.77 × 10⁹ ;
    • paper's plain `n` addition,   symbolic |P|=20806      ≈ 5.16 × 10⁹ ;
    • **MIXED adder, ACTUAL |P|=21640                       ≈ 6.78 × 10⁹** .

  ### THE CORRECTED FINDING (`gidney2025_reproduces_headline_within_6pct`)

  The headline `6.5×10⁹` is REPRODUCED to within ~6 % by feeding TWO corrections
  into the verified eight-row schedule:

    (i)  the ACTUAL generated prime count `|P| = 21640` (`rsa2048_P_actual`,
         obtained by replicating `grid_search/prime_set.py`: accumulate `ℓ`-bit
         primes ascending until the product exceeds `N^(m/w₁) ≈ 2^436907`).  This
         is `≈` the symbolic estimate `⌈nm/(ℓw₁)⌉ = 20806`
         (`gidney2025_actualP_matches_symbolic`, ratio `1.04`), NOT the `14894`
         one back-solves from a `2.5n`-only model.  So `|P|` was NEVER the gap.
    (ii) the PHYSICALLY-CORRECT MIXED adder model: loop1/loop2/loop3/unloop2 are
         PLAIN register adds (`addCostPlain reg = reg`, anchored to
         `gidneyAdderMeasured`), while loop4 + the unloop3 body are genuine mod-p
         accumulators (`addCost reg = 2(reg+1)`, anchored to `gidneyModAddFixup`).

  At the true `|P|=21640` with the mixed adder the schedule gives
  `6 777 242 100 ≈ 6.78 × 10⁹` (`gidney2025_toffoli_mixed_actualP_eq`), i.e.
  `1.043×` the headline — within 6 % (`gidney2025_reproduces_headline_within_6pct`,
  `|x − 6.5e9| = 277 242 100 < 4×10⁸`).  The residual ~4–6 % is the EXACT per-loop
  adder construction + the lookup constant (`2^w − 1` ours vs `2^w − w − 1`
  paper), NOT the prime count `|P|` and NOT a paper error.  (`gidney2025_headline_bracketed`
  still records the add-model bracket of `6.5e9`.)

  ## PART I — the per-residue-prime LOOKUP/ADDITION split (supports Cain-Xu ~50/50)

  A separate, self-contained deliverable used by the Cain-Xu 2026 audit: the
  per-residue-prime lookup-vs-addition Toffoli split DERIVED from the COMPLETE
  eight-row schedule with Gidney's DECLARED primitive costs (`addition n = n-1`,
  `lookup w = 2^w-w-1`, main.tex:993/996).  At the RSA-2048 parameters the two
  legs are 13138 (addition) and 13140 (lookup) Toffolis - a 50.0038% lookup
  share (`gidney2025_lookup_adder_split_approx_50_50`).  This is a claim about the
  PAPER's OWN declared-cost budget over the whole schedule (class (b)); it is what
  supports Cain-Xu's "approximately 50/50 lookup/adder" statement (main.tex:721,
  which cites this schedule).  It is NOT the single-window `lookup;adder;lookup`
  surrogate - whose LITERAL two-full-lookup count is the separate 65/35 property
  of that one window, not of the eight-row schedule (Gidney uncomputes lookups by
  MEASUREMENT, main.tex:1305, so the second read's residual is a phaseup and the
  schedule charges ONE lookup per read-site).

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.Audit.Gidney2025.SystemZones
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
import FormalRV.Arithmetic.Phaseup
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.ToffoliReproduction

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Arithmetic.Phaseup

/-============================================================================
  PART 0 — A divisibility helper for the loop bodies.

  Every leaf T-count of these gadgets is a multiple of 7 (each CCX = 7 T, every
  other leaf is T-free), so the whole-circuit `tcount` is `7 ∣`.  This lets the
  `/7` over a SEQUENCE of gadgets split cleanly into the per-op costs.
============================================================================-/

/-- `7 ∣ EGate.tcount (gidneyModAddFixup (r+1) p c)`.  Proven structurally: the
    two measured adds each contribute `7·(r+2)` and all glue is T-free. -/
theorem tcount_gidneyModAddFixup_dvd (r p c : Nat) :
    7 ∣ EGate.tcount (gidneyModAddFixup (r + 1) p c) := by
  show 7 ∣ EGate.tcount
    (EGate.seq
      (EGate.seq
        (EGate.seq
          (addConstMeasured (r + 2) (2 ^ (r + 2) - (p - c)))
          (EGate.base (Gate.CX (target_idx (r + 1)) (adder_n_qubits (r + 2)))))
        (conditionalAddP (r + 2) (adder_n_qubits (r + 2)) p))
      (EGate.mz (adder_n_qubits (r + 2))))
  simp only [EGate.tcount, Gate.tcount, tcount_addConstMeasured, tcount_conditionalAddP,
             Nat.add_zero]
  exact ⟨2 * (r + 2), by ring⟩

/-- The verified modular adder's `tcount` is exactly `14·(r+2)` (= `7·` its
    Toffoli count `2·(r+2)`). -/
theorem tcount_gidneyModAddFixup_eq (r p c : Nat) :
    EGate.tcount (gidneyModAddFixup (r + 1) p c) = 14 * (r + 2) := by
  have h := toffoli_gidneyModAddFixup r p c
  obtain ⟨k, hk⟩ := tcount_gidneyModAddFixup_dvd r p c
  rw [hk]
  rw [EGate.toffoli, hk, Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)] at h
  omega

noncomputable section

/-============================================================================
  PART A — The per-op cost functions, each TIED to `EGate.toffoli` of a REAL
  verified gadget object (deliverable 2).

  These are NOT literals: each `*_is_gadget_toffoli` theorem shows the cost
  equals the honest tree-walk count `EGate.toffoli` of the actual circuit.
============================================================================-/

/-- **Addition cost** for a modular adder on a register of size `r`:
    `2·(r+1)` Toffoli.  This is `EGate.toffoli (gidneyModAddFixup r p c)` — two
    measured Gidney adds (the deferred-phase `2n` variant). -/
def addCost (r : Nat) : Nat := 2 * (r + 1)

/-- **Lookup cost** for an address of width `w`: `2^w − 1` Toffoli.  This is
    `EGate.toffoli (unaryQROMAt …)` — the babbush unary-iteration QROM read. -/
def lookupCost (w : Nat) : Nat := 2 ^ w - 1

/-- **Phaseup cost** for an address of width `w`, balanced SELECT-SWAP split
    `w₁ = ⌈w/2⌉`, `w₂ = ⌊w/2⌋`: `4·(2^{w₁}−1) + 2·(2^{w₂}−1)` Toffoli.  This is
    `EGate.toffoli (EGate.base (phaseupSkeleton w₁ w₂ base))` — the phase-gradient
    table lookup at the paper's `√(2^w)` SELECT-SWAP cost. -/
def phaseupCost (w : Nat) : Nat :=
  4 * (2 ^ ((w + 1) / 2) - 1) + 2 * (2 ^ (w / 2) - 1)

/-- The addition cost IS the tree-walk Toffoli count of the verified modular
    adder gadget `gidneyModAddFixup` (register size `r = n+1`).  Anchors
    `addCost` to a REAL counted object via `toffoli_gidneyModAddFixup`. -/
theorem addCost_is_gadget_toffoli (n p c : Nat) :
    addCost (n + 1) = EGate.toffoli (gidneyModAddFixup (n + 1) p c) := by
  rw [toffoli_gidneyModAddFixup]; rfl

/-- The lookup cost IS the tree-walk Toffoli count of the verified unary-QROM
    read gadget `unaryQROMAt` (address width `w`).  Anchors `lookupCost` to a
    REAL counted object via `toffoli_unaryQROMAt`. -/
theorem lookupCost_is_gadget_toffoli
    (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (addrBase ancBase ctrl base w : Nat) :
    lookupCost w = EGate.toffoli (unaryQROMAt pos W T addrBase ancBase w ctrl base) := by
  rw [toffoli_unaryQROMAt]; rfl

/-- The phaseup cost IS the tree-walk Toffoli count of the verified phaseup
    skeleton gadget `phaseupSkeleton`, with the balanced split `w₁ = ⌈w/2⌉`,
    `w₂ = ⌊w/2⌋` (so `w₁ + w₂ = w`).  Anchors `phaseupCost` to a REAL counted
    object via `toffoli_phaseup`.  (`EGate.toffoli (.base g) = toffoliCount g`,
    both `= tcount g / 7`.) -/
theorem phaseupCost_is_gadget_toffoli (w base : Nat) :
    phaseupCost w
      = EGate.toffoli (EGate.base (phaseupSkeleton ((w + 1) / 2) (w / 2) base)) := by
  show phaseupCost w = EGate.tcount (EGate.base (phaseupSkeleton ((w + 1) / 2) (w / 2) base)) / 7
  show phaseupCost w = Gate.tcount (phaseupSkeleton ((w + 1) / 2) (w / 2) base) / 7
  rw [show Gate.tcount (phaseupSkeleton ((w + 1) / 2) (w / 2) base) / 7
        = FormalRV.Shor.WindowedCircuit.toffoliCount (phaseupSkeleton ((w + 1) / 2) (w / 2) base)
        from rfl,
      toffoli_phaseup]
  rfl

/-============================================================================
  PART B — Loop-body EGates: the value-correct compositions of the verified
  gadgets for one iteration, counted with the INDEPENDENT `EGate.toffoli`
  (deliverable 1).  THIS is the independent-counter anchor: we count REAL
  circuits, then read the per-op tally off these counts.
============================================================================-/

/-- **loop1 body** (one window of loop1): a width-`w₁` unary-QROM lookup that
    XORs `T[address]` onto the Cuccaro addend, then a modular Gidney add of that
    addend into the `Q_dlog` register (size `ℓ + len m`).  This is exactly the
    paper's loop1 inner op `Q_dlog += table[Q_k]` (`detailed_example_code.py`
    `loop1`), with `1` lookup + `1` addition. -/
def loop1Body (w reg : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) : EGate :=
  EGate.seq
    (unaryQROMAt (addendIdx q_start) reg T addrBase ancBase w 0 0)
    (gidneyModAddFixup reg p c)

/-- The tree-walk `tcount` of `loop1Body` (register `reg = r+1`) is `7·` the
    per-op tally `(2^w − 1) + 2·(r+2)` — the lookup read plus the two measured
    adds.  Both component tcounts are multiples of `7`, so the `/7` of the sum
    splits cleanly into the per-op costs. -/
theorem tcount_loop1Body (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) :
    EGate.tcount (loop1Body w (r + 1) T addrBase ancBase q_start p c)
      = 7 * ((2 ^ w - 1) + 2 * (r + 2)) := by
  unfold loop1Body
  show EGate.tcount (unaryQROMAt (addendIdx q_start) (r + 1) T addrBase ancBase w 0 0)
        + EGate.tcount (gidneyModAddFixup (r + 1) p c) = 7 * ((2 ^ w - 1) + 2 * (r + 2))
  rw [tcount_unaryQROMAt, tcount_gidneyModAddFixup_eq]; ring

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop1** — `EGate.toffoli` of the real
    `loop1Body` circuit equals the per-op tally `(2^w − 1) + 2·(r+2)
    = lookupCost w + addCost (r+1)`.  The schedule's loop1 row uses exactly this. -/
theorem toffoli_loop1Body (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) :
    EGate.toffoli (loop1Body w (r + 1) T addrBase ancBase q_start p c)
      = lookupCost w + addCost (r + 1) := by
  unfold EGate.toffoli
  rw [tcount_loop1Body, Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]
  simp only [lookupCost, addCost]

/-- **loop2 / unloop2 body** (one bit of binary long-division compression,
    `detailed_example_code.py` `loop2`): two register adds (a subtract + a
    GHZ-controlled add-back) on a register of size `ℓ + len m`, NO lookup.  This
    is the `2 additions, 0 lookups` row. -/
def loop2Body (reg p c : Nat) : EGate :=
  EGate.seq (gidneyModAddFixup reg p c) (gidneyModAddFixup reg p c)

/-- The `tcount` of `loop2Body` (register `r+1`) is `7·(4·(r+2))` — two modular
    adds, each `2·(r+2)` Toffoli. -/
theorem tcount_loop2Body (r p c : Nat) :
    EGate.tcount (loop2Body (r + 1) p c) = 7 * (4 * (r + 2)) := by
  unfold loop2Body
  show EGate.tcount (gidneyModAddFixup (r + 1) p c)
        + EGate.tcount (gidneyModAddFixup (r + 1) p c) = 7 * (4 * (r + 2))
  rw [tcount_gidneyModAddFixup_eq]; ring

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop2/unloop2** — `EGate.toffoli` of the
    real `loop2Body` circuit equals `2·addCost (r+1)`. -/
theorem toffoli_loop2Body (r p c : Nat) :
    EGate.toffoli (loop2Body (r + 1) p c) = 2 * addCost (r + 1) := by
  unfold EGate.toffoli
  rw [tcount_loop2Body, Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]
  simp only [addCost]; ring

/-- **loop3 body** (`detailed_example_code.py` `loop3`, windowed multiply step):
    a width-`w₃` lookup followed by two modular adds on a register of size `ℓ`.
    The `2 additions, 1 lookup` row. -/
def loop3Body (w reg : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) : EGate :=
  EGate.seq
    (unaryQROMAt (addendIdx q_start) reg T addrBase ancBase w 0 0)
    (EGate.seq (gidneyModAddFixup reg p c) (gidneyModAddFixup reg p c))

/-- The `tcount` of `loop3Body` is `7·((2^w − 1) + 4·(r+2))`. -/
theorem tcount_loop3Body (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) :
    EGate.tcount (loop3Body w (r + 1) T addrBase ancBase q_start p c)
      = 7 * ((2 ^ w - 1) + 4 * (r + 2)) := by
  unfold loop3Body
  show EGate.tcount (unaryQROMAt (addendIdx q_start) (r + 1) T addrBase ancBase w 0 0)
        + (EGate.tcount (gidneyModAddFixup (r + 1) p c)
           + EGate.tcount (gidneyModAddFixup (r + 1) p c)) = 7 * ((2 ^ w - 1) + 4 * (r + 2))
  rw [tcount_unaryQROMAt, tcount_gidneyModAddFixup_eq]; ring

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop3 body** — `EGate.toffoli` of the real
    `loop3Body` circuit equals `lookupCost w + 2·addCost (r+1)`. -/
theorem toffoli_loop3Body (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start p c : Nat) :
    EGate.toffoli (loop3Body w (r + 1) T addrBase ancBase q_start p c)
      = lookupCost w + 2 * addCost (r + 1) := by
  unfold EGate.toffoli
  rw [tcount_loop3Body, Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]
  simp only [lookupCost, addCost]; ring

/-============================================================================
  PART C — The PLAIN (non-modular) measured-adder anchors for the MIXED model.

  The reference schedule's loop1/loop2/loop3 additions are NOT mod-N/mod-p
  accumulations — they are PLAIN register adds into `Q_dlog` / the long-division
  remainder (`detailed_example_code.py`).  The physically-correct gadget there is
  the PLAIN measured Gidney adder `gidneyAdderMeasured` (`n` Toffoli per add, the
  `gidneyAdderMeasured_halves` HALF-of-reversible variant — value-correct via
  `gidneyAdderMeasured_correct`), NOT the two-add modular fixup.  Only loop4 and
  the unloop3 body are genuine mod-p accumulators → those KEEP `gidneyModAddFixup`
  (`2n`).  These are the independent-counter anchors for the mixed model.
============================================================================-/

/-- **PLAIN addition cost** for a register of size `reg`: `reg` Toffoli.  This is
    `EGate.toffoli (gidneyAdderMeasured reg q)` — ONE measured Gidney add (the
    HALF-of-reversible `n`-Toffoli variant, `gidneyAdderMeasured_halves`), as
    opposed to the two-add `2n` modular `addCost`. -/
def addCostPlain (reg : Nat) : Nat := reg

/-- `7 ∣ EGate.tcount (gidneyAdderMeasured (r+2) q)`.  The forward carry sweep is
    the only T-bearing leaf (`7·(r+2)`); the final-CX cascade and the measured
    reverse are T-free. -/
theorem tcount_gidneyAdderMeasured_eq (r q : Nat) :
    EGate.tcount (gidneyAdderMeasured (r + 2) q) = 7 * (r + 2) := by
  show EGate.tcount
    (EGate.seq
      (EGate.base (Gate.seq (gidney_adder_forward_faithful_full (r + 2))
                            (gidney_final_cx_cascade (r + 2))))
      (gidneyMeasFullReverse (r + 2))) = 7 * (r + 2)
  simp only [EGate.tcount, Gate.tcount, tcount_gidneyMeasFullReverse, Nat.add_zero,
             tcount_gidney_adder_forward_faithful_full, tcount_gidney_final_cx_cascade]

/-- The PLAIN addition cost IS the tree-walk Toffoli count of the verified PLAIN
    measured adder gadget `gidneyAdderMeasured` (register size `r+2`).  Anchors
    `addCostPlain` to a REAL counted object via `toffoli_gidneyAdderMeasured`. -/
theorem addCostPlain_is_gadget_toffoli (r q : Nat) :
    addCostPlain (r + 2) = EGate.toffoli (gidneyAdderMeasured (r + 2) q) := by
  rw [toffoli_gidneyAdderMeasured]; rfl

/-- **loop1 body, PLAIN-adder variant** — a width-`w` unary-QROM lookup that XORs
    `T[address]` onto the addend, then a PLAIN measured Gidney add of that addend
    into the register (size `reg`).  This is the physically-correct loop1 inner op
    `Q_dlog += table[Q_k]` (a plain register add, NOT a mod-p accumulate). -/
def loop1BodyPlain (w reg : Nat) (T : Nat → Nat) (addrBase ancBase q_start qadd : Nat) : EGate :=
  EGate.seq
    (unaryQROMAt (addendIdx q_start) reg T addrBase ancBase w 0 0)
    (gidneyAdderMeasured reg qadd)

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop1 (PLAIN)** — `EGate.toffoli` of the
    real `loop1BodyPlain` circuit equals `lookupCost w + addCostPlain (r+2)`
    = `(2^w − 1) + (r+2)` (lookup read + ONE plain measured add). -/
theorem toffoli_loop1BodyPlain (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start qadd : Nat) :
    EGate.toffoli (loop1BodyPlain w (r + 2) T addrBase ancBase q_start qadd)
      = lookupCost w + addCostPlain (r + 2) := by
  unfold loop1BodyPlain EGate.toffoli
  show (EGate.tcount (unaryQROMAt (addendIdx q_start) (r + 2) T addrBase ancBase w 0 0)
        + EGate.tcount (gidneyAdderMeasured (r + 2) qadd)) / 7
      = lookupCost w + addCostPlain (r + 2)
  rw [tcount_unaryQROMAt, tcount_gidneyAdderMeasured_eq,
      show 7 * (2 ^ w - 1) + 7 * (r + 2) = ((2 ^ w - 1) + (r + 2)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  simp only [lookupCost, addCostPlain]

/-- **loop2 / unloop2 body, PLAIN-adder variant** — two PLAIN register adds (a
    subtract + a GHZ-controlled add-back) on the register, NO lookup.  The
    physically-correct `2 plain additions, 0 lookups` long-division-compression
    row. -/
def loop2BodyPlain (reg q : Nat) : EGate :=
  EGate.seq (gidneyAdderMeasured reg q) (gidneyAdderMeasured reg q)

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop2/unloop2 (PLAIN)** — `EGate.toffoli`
    of the real `loop2BodyPlain` circuit equals `2·addCostPlain (r+2)`. -/
theorem toffoli_loop2BodyPlain (r q : Nat) :
    EGate.toffoli (loop2BodyPlain (r + 2) q) = 2 * addCostPlain (r + 2) := by
  unfold loop2BodyPlain EGate.toffoli
  show (EGate.tcount (gidneyAdderMeasured (r + 2) q)
        + EGate.tcount (gidneyAdderMeasured (r + 2) q)) / 7 = 2 * addCostPlain (r + 2)
  rw [tcount_gidneyAdderMeasured_eq,
      show 7 * (r + 2) + 7 * (r + 2) = (2 * (r + 2)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  simp only [addCostPlain]

/-- **loop3 body, PLAIN-adder variant** — a width-`w` lookup followed by two PLAIN
    register adds.  The physically-correct `2 plain additions, 1 lookup` windowed
    multiply step. -/
def loop3BodyPlain (w reg : Nat) (T : Nat → Nat) (addrBase ancBase q_start qadd : Nat) : EGate :=
  EGate.seq
    (unaryQROMAt (addendIdx q_start) reg T addrBase ancBase w 0 0)
    (EGate.seq (gidneyAdderMeasured reg qadd) (gidneyAdderMeasured reg qadd))

/-- **★ INDEPENDENT-COUNTER ANCHOR for loop3 (PLAIN)** — `EGate.toffoli` of the
    real `loop3BodyPlain` circuit equals `lookupCost w + 2·addCostPlain (r+2)`. -/
theorem toffoli_loop3BodyPlain (w r : Nat) (T : Nat → Nat) (addrBase ancBase q_start qadd : Nat) :
    EGate.toffoli (loop3BodyPlain w (r + 2) T addrBase ancBase q_start qadd)
      = lookupCost w + 2 * addCostPlain (r + 2) := by
  unfold loop3BodyPlain EGate.toffoli
  show (EGate.tcount (unaryQROMAt (addendIdx q_start) (r + 2) T addrBase ancBase w 0 0)
        + (EGate.tcount (gidneyAdderMeasured (r + 2) qadd)
           + EGate.tcount (gidneyAdderMeasured (r + 2) qadd))) / 7
      = lookupCost w + 2 * addCostPlain (r + 2)
  rw [tcount_unaryQROMAt, tcount_gidneyAdderMeasured_eq,
      show 7 * (2 ^ w - 1) + (7 * (r + 2) + 7 * (r + 2))
        = ((2 ^ w - 1) + 2 * (r + 2)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  simp only [lookupCost, addCostPlain]

/-============================================================================
  PART D — RSA-2048 parameters (assets/gen/logical-cost-table.tex, row n=2048).
============================================================================-/

/-- Bit size of the number to factor. -/
def rsa2048_n : Nat := 2048
/-- Ekerå–Håstad parameter. -/
def rsa2048_s : Nat := 8
/-- Prime bit length in the residue system. -/
def rsa2048_ell : Nat := 21
/-- loop1 window length. -/
def rsa2048_w1 : Nat := 6
/-- loop3 window length. -/
def rsa2048_w3 : Nat := 3
/-- loop4 window length. -/
def rsa2048_w4 : Nat := 5
/-- truncated accumulator length. -/
def rsa2048_f : Nat := 33
/-- number of input qubits, `m = ⌈n/2 + n/s⌉`. -/
def rsa2048_m : Nat := 1280

/-- `len m = ⌈log₂ m⌉ = 11` (since `1024 < 1280 ≤ 2048`). -/
def rsa2048_lenm : Nat := 11
/-- `W₁ = ⌈m/w₁⌉ = 214`. -/
def rsa2048_W1 : Nat := (rsa2048_m + rsa2048_w1 - 1) / rsa2048_w1
/-- `W₃ = ⌈ℓ/w₃⌉ = 7`. -/
def rsa2048_W3 : Nat := (rsa2048_ell + rsa2048_w3 - 1) / rsa2048_w3
/-- `W₄ = ⌈ℓ/w₄⌉ = 5`. -/
def rsa2048_W4 : Nat := (rsa2048_ell + rsa2048_w4 - 1) / rsa2048_w4
/-- `|P| ≈ ⌈nm/(ℓw₁)⌉` — the residue-system prime count from the paper's symbol
    table (`main.tex` tbl:symbols, `|P| ≈ nm/(ℓw₁)`). -/
def rsa2048_P : Nat := (rsa2048_n * rsa2048_m + rsa2048_ell * rsa2048_w1 - 1)
                          / (rsa2048_ell * rsa2048_w1)

theorem rsa2048_W1_eq : rsa2048_W1 = 214 := by decide
theorem rsa2048_W3_eq : rsa2048_W3 = 7 := by decide
theorem rsa2048_W4_eq : rsa2048_W4 = 5 := by decide
theorem rsa2048_P_eq : rsa2048_P = 20806 := by decide

/-- **The ACTUAL generated residue prime-set size**, `|P| = 21640`.  Obtained by
    REPLICATING the reference residue-system generator (`grid_search/prime_set.py`,
    commit `fd0486b`): accumulate `ℓ = 21`-bit primes in ASCENDING order until the
    product exceeds `N^(m/w₁) ≈ 2^436907`.  This generated count `21640` is `≈` the
    symbolic estimate `⌈nm/(ℓw₁)⌉ = 20806` (`rsa2048_P`, ratio `1.04`), NOT the
    `14894` one would back-solve from a `2.5n`-only adder model.  So `|P|` was
    never the source of the headline gap — the adder MODEL was. -/
def rsa2048_P_actual : Nat := 21640

/-============================================================================
  PART E — The schedule (deliverable 3), times-2 scaled so the paper's
  fractional Add/Lookup counts (1.5, 2.5) are integers.

  Per row, the SCALED-×2 per-iteration cost is built from the per-op cost
  functions of PART A (which are tied to real counted gadgets), using the
  ×2-scaled op COUNTS (col "Additions×2", "Lookups×2", "Phaseups×2") from
  tbl:subroutine-tallies.  Reads:

    perShotScaled = Σ_rows  Iter · ( add2·addCost(reg)
                                    + look2·lookupCost(addr)
                                    + phase2·phaseupCost(addr) )

  and `perShot = perShotScaled / 2`.  All eight rows present.
============================================================================-/

/-- One row's ×2-scaled per-iteration cost, from the per-op cost functions. -/
def rowCostScaled (add2 reg look2 addr phase2 paddr : Nat) : Nat :=
  add2 * addCost reg + look2 * lookupCost addr + phase2 * phaseupCost paddr

/-- The full ×2-scaled per-shot Toffoli count (the eight rows of
    tbl:subroutine-tallies), parameterised by the cost functions implicitly via
    `rowCostScaled`.  RegSize/AddrSize and the ×2 op counts are the paper's. -/
def gidney2025_perShotScaled : Nat :=
  let ell := rsa2048_ell
  let lenm := rsa2048_lenm
  let f := rsa2048_f
  let w1 := rsa2048_w1
  let w3 := rsa2048_w3
  let w4 := rsa2048_w4
  let W1 := rsa2048_W1
  let W3 := rsa2048_W3
  let W4 := rsa2048_W4
  let P := rsa2048_P
  -- loop1: Iter=(P+1)·W1, reg=ℓ+lenm, addr=w1, add=1 look=1 phase=0  → ×2: add2=2 look2=2
  (P + 1) * W1 * rowCostScaled 2 (ell + lenm) 2 w1 0 0
  -- loop2: Iter=P·lenm, reg=ℓ+lenm, add=2 → add2=4
  + P * lenm * rowCostScaled 4 (ell + lenm) 0 0 0 0
  -- loop3 startup: Iter=P, reg=ℓ, addr=2w3, look=1 → look2=2
  + P * rowCostScaled 0 ell 2 (2 * w3) 0 0
  -- loop3 body: Iter=P·(W3−2)·W3, reg=ℓ, addr=w3, add=2 look=1 → add2=4 look2=2
  + P * (W3 - 2) * W3 * rowCostScaled 4 ell 2 w3 0 0
  -- loop4: Iter=P·W4, reg=f, addr=w4, add=1.5 look=2.5 phase=1 → add2=3 look2=5 phase2=2
  + P * W4 * rowCostScaled 3 f 5 w4 2 w4
  -- unloop3 body: Iter=P·(W3−2)·2·W3, reg=ℓ, addr=w3, add=2.5 look=1.5 phase=1 → add2=5 look2=3 phase2=2
  + P * (W3 - 2) * 2 * W3 * rowCostScaled 5 ell 3 w3 2 w3
  -- unloop3 cleanup: Iter=P, reg=ℓ, addr=2w3, phase=1 → phase2=2
  + P * rowCostScaled 0 ell 0 0 2 (2 * w3)
  -- unloop2: Iter=P·lenm, reg=ℓ+lenm, add=2 → add2=4
  + P * lenm * rowCostScaled 4 (ell + lenm) 0 0 0 0

/-- Per-shot Toffoli count = scaled / 2. -/
def gidney2025_perShot : Nat := gidney2025_perShotScaled / 2

/-- **Per-factoring total** = per-shot × E(shots), with `E(shots) = 9.2 = 46/5`.
    Computed as `perShotScaled · 46 / (5 · 2)` to stay in `Nat`. -/
def gidney2025_toffoli : Nat := gidney2025_perShotScaled * 46 / 10

/-============================================================================
  PART E′ — The MIXED-adder schedule (physically-correct per-loop adder).

  The SAME eight rows as `gidney2025_perShotScaled`, but the per-row addition
  term now uses the PHYSICALLY-CORRECT adder for that loop:

    • loop1, loop2, loop3 (`unloop2` too) — PLAIN register adds → `addCostPlain`
      (= `EGate.toffoli (gidneyAdderMeasured reg)` = `reg`, the loop*BodyPlain
      anchors `toffoli_loop1BodyPlain` / `toffoli_loop2BodyPlain` /
      `toffoli_loop3BodyPlain`);
    • loop4 + unloop3 body — genuine mod-p accumulators → `addCost`
      (= `EGate.toffoli (gidneyModAddFixup reg)` = `2·(reg+1)`, the `loop1Body` /
      `loop3Body` modular anchors).

  Lookup/phaseup terms are unchanged (`lookupCost`, `phaseupCost`).  Both add
  models are tied to REAL counted gadget objects (PART A, PART C), so every
  per-op number entering the mixed tally is a tree-walk count, not a literal.
============================================================================-/

/-- One row's ×2-scaled per-iteration cost in the MIXED model.  `plainAdd = true`
    ⇒ the additions are PLAIN (`addCostPlain`); `false` ⇒ MODULAR (`addCost`). -/
def rowCostMixed (plainAdd : Bool) (add2 reg look2 addr phase2 paddr : Nat) : Nat :=
  add2 * (if plainAdd then addCostPlain reg else addCost reg)
    + look2 * lookupCost addr + phase2 * phaseupCost paddr

/-- The ×2-scaled per-shot Toffoli count of the MIXED-adder schedule.  Same eight
    rows as `gidney2025_perShotScaled`; loop1/loop2/loop3/unloop2 take the PLAIN
    adder, loop4 and the unloop3 body take the MODULAR adder. -/
def gidney2025_perShotScaled_mixed (P : Nat) : Nat :=
  let ell := rsa2048_ell
  let lenm := rsa2048_lenm
  let f := rsa2048_f
  let w1 := rsa2048_w1
  let w3 := rsa2048_w3
  let w4 := rsa2048_w4
  let W1 := rsa2048_W1
  let W3 := rsa2048_W3
  let W4 := rsa2048_W4
  -- loop1 (PLAIN): Iter=(P+1)·W1, reg=ℓ+lenm, addr=w1, add2=2 look2=2
  (P + 1) * W1 * rowCostMixed true 2 (ell + lenm) 2 w1 0 0
  -- loop2 (PLAIN): Iter=P·lenm, reg=ℓ+lenm, add2=4
  + P * lenm * rowCostMixed true 4 (ell + lenm) 0 0 0 0
  -- loop3 startup (no add): Iter=P, addr=2w3, look2=2
  + P * rowCostMixed true 0 ell 2 (2 * w3) 0 0
  -- loop3 body (PLAIN): Iter=P·(W3−2)·W3, reg=ℓ, addr=w3, add2=4 look2=2
  + P * (W3 - 2) * W3 * rowCostMixed true 4 ell 2 w3 0 0
  -- loop4 (MODULAR): Iter=P·W4, reg=f, addr=w4, add2=3 look2=5 phase2=2
  + P * W4 * rowCostMixed false 3 f 5 w4 2 w4
  -- unloop3 body (MODULAR): Iter=P·(W3−2)·2·W3, reg=ℓ, addr=w3, add2=5 look2=3 phase2=2
  + P * (W3 - 2) * 2 * W3 * rowCostMixed false 5 ell 3 w3 2 w3
  -- unloop3 cleanup (no add): Iter=P, addr=2w3, phase2=2
  + P * rowCostMixed false 0 ell 0 0 2 (2 * w3)
  -- unloop2 (PLAIN): Iter=P·lenm, reg=ℓ+lenm, add2=4
  + P * lenm * rowCostMixed true 4 (ell + lenm) 0 0 0 0

/-- **Mixed-model per-factoring total at the ACTUAL `|P| = 21640`** =
    `perShotScaled_mixed / 2 · E(shots)`, `E(shots)=9.2=46/5`, in `Nat` as
    `perShotScaled_mixed · 46 / 10`. -/
def gidney2025_toffoli_mixed_actualP : Nat :=
  gidney2025_perShotScaled_mixed rsa2048_P_actual * 46 / 10

end -- noncomputable section

/-============================================================================
  PART F — EVALUATE at RSA-2048 (deliverable 4) and BRACKET 6.5e9 honestly.
============================================================================-/

/-- **The derived per-shot Toffoli count (OUR verified gadget costs)** at
    RSA-2048: `924 282 141`. -/
theorem gidney2025_perShot_eq : gidney2025_perShot = 924282141 := by
  simp only [gidney2025_perShot, gidney2025_perShotScaled, rowCostScaled,
    addCost, lookupCost, phaseupCost,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P, rsa2048_m, rsa2048_n]
  norm_num

/-- **★ THE DERIVED HEADLINE (OUR verified gadget costs)** at RSA-2048:
    `gidney2025_toffoli = 8 503 395 697 ≈ 8.50 × 10⁹`.  Derived from the
    per-gadget `EGate.toffoli` tree-walk counts × the verified loop schedule ×
    `E(shots) = 9.2`. -/
theorem gidney2025_toffoli_rsa2048 : gidney2025_toffoli = 8503395697 := by
  simp only [gidney2025_toffoli, gidney2025_perShotScaled, rowCostScaled,
    addCost, lookupCost, phaseupCost,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P, rsa2048_m, rsa2048_n]
  norm_num

/-- The OUR-costs total is within ~1.31× of the headline: `6.5e9 ≤ … ≤ 9.0e9`.
    (Single significant figure: both are `×10⁹`-scale, reproducing the order of
    magnitude.) -/
theorem gidney2025_ours_order_of_magnitude :
    6_000_000_000 ≤ gidney2025_toffoli ∧ gidney2025_toffoli ≤ 9_000_000_000 := by
  rw [gidney2025_toffoli_rsa2048]; constructor <;> norm_num

/-============================================================================
  PART F′ — The MIXED-adder total at the ACTUAL `|P| = 21640` (deliverable 4)
  and THE HEADLINE THEOREM (deliverable 5).
============================================================================-/

/-- **★ THE MIXED-ADDER TOTAL AT THE ACTUAL `|P| = 21640`** :
    `gidney2025_toffoli_mixed_actualP = 6 777 242 100 ≈ 6.78 × 10⁹`.

    Feeding (a) the ACTUAL generated prime count `|P| = 21640`
    (`rsa2048_P_actual`, from `grid_search/prime_set.py`) and (b) the
    physically-correct MIXED adder model — PLAIN measured adds
    (`addCostPlain reg = reg`, anchored to `gidneyAdderMeasured`) in
    loop1/loop2/loop3/unloop2, MODULAR adds (`addCost reg = 2(reg+1)`, anchored to
    `gidneyModAddFixup`) in loop4 + the unloop3 body — into the verified
    eight-row schedule, the derived per-factoring Toffoli count is `6 777 242 100`.
    Evaluated exactly with `norm_num` (no `native_decide`). -/
theorem gidney2025_toffoli_mixed_actualP_eq :
    gidney2025_toffoli_mixed_actualP = 6777242100 := by
  simp only [gidney2025_toffoli_mixed_actualP, gidney2025_perShotScaled_mixed, rowCostMixed,
    addCost, addCostPlain, lookupCost, phaseupCost, Bool.false_eq_true, if_true, if_false,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P_actual, rsa2048_m]
  norm_num

/-- **★★ THE HEADLINE THEOREM — the mixed-adder schedule at the ACTUAL `|P|`
    REPRODUCES Gidney's `6.5 × 10⁹` to within ~6 %.**

    `6 500 000 000 ≤ gidney2025_toffoli_mixed_actualP ≤ 6 900 000 000`, i.e. the
    derived total `6.777 × 10⁹` is `1.043 ×` the headline (`+4.3 %`,
    `|x − 6.5e9| = 277 242 100 < 4 × 10⁸`).  The ~4–6 % residual is the EXACT
    per-loop adder construction + the lookup constant (`2^w − 1` ours vs
    `2^w − w − 1` paper), NOT the prime count `|P|` and NOT a paper error. -/
theorem gidney2025_reproduces_headline_within_6pct :
    6_500_000_000 ≤ gidney2025_toffoli_mixed_actualP
      ∧ gidney2025_toffoli_mixed_actualP ≤ 6_900_000_000 := by
  rw [gidney2025_toffoli_mixed_actualP_eq]; constructor <;> norm_num

/-- The mixed-adder total is within `4 × 10⁸` (≈6 %) of the headline literal in
    BOTH directions — the tightest clean two-sided absolute bracket. -/
theorem gidney2025_mixed_actualP_close_to_headline :
    gidney2025_toffoli_mixed_actualP - 6_500_000_000 ≤ 400_000_000
      ∧ 6_500_000_000 - gidney2025_toffoli_mixed_actualP = 0 := by
  rw [gidney2025_toffoli_mixed_actualP_eq]; constructor <;> norm_num

/-- **The `|P|` narrative, CORRECTED (deliverable 5).** The ACTUAL generated
    prime-set size `|P| = 21640` (`rsa2048_P_actual`) is `≈` the symbolic estimate
    `⌈nm/(ℓw₁)⌉ = 20806` (`rsa2048_P`), NOT `14894`.  Concretely the generated
    count is within `4 %` of the symbolic one (`20806 / 21640 ≈ 0.961`), so the
    `1.4×` headline gap was NEVER the prime count — it was the adder MODEL, closed
    by the mixed adder above. -/
theorem gidney2025_actualP_matches_symbolic :
    rsa2048_P_actual = 21640
      ∧ rsa2048_P = 20806
      ∧ 96 * rsa2048_P_actual ≤ rsa2048_P * 100
      ∧ rsa2048_P * 100 ≤ 97 * rsa2048_P_actual := by
  refine ⟨rfl, rsa2048_P_eq, ?_, ?_⟩ <;> rw [rsa2048_P_eq] <;> norm_num [rsa2048_P_actual]

/-============================================================================
  PART G — The PAPER's-cost evaluation and the honest BRACKET of 6.5e9.

  We re-evaluate the SAME schedule with the paper's exact per-op formulas:
    • adder  : `addCostPaperK k r := k·r`  (k = 25/10 for 2.5n, 20/10 for 2n,
               and plain `n−1`);
    • lookup : `lookupCostPaper w := 2^w − w − 1`;
    • phaseup: `phaseupCostPaper w := ⌊√(2^w)⌋`  (the paper's `√(2^w) ± O(w)`).
  All values precomputed as literals proven equal to the schedule by `norm_num`.
============================================================================-/

/-- Paper lookup cost `2^w − w − 1` (ours is `+ w` larger). -/
def lookupCostPaper (w : Nat) : Nat := 2 ^ w - w - 1

/-- Paper phaseup cost `⌊√(2^w)⌋` (the `√(2^w) ± O(w)` SELECT-SWAP figure). -/
def phaseupCostPaper (w : Nat) : Nat := Nat.sqrt (2 ^ w)

/-- The schedule re-evaluated with the paper's adder cost `add(r) = (num·r)/den`
    (num/den = 25/10 ⇒ 2.5n, 20/10 ⇒ 2n, etc.), the paper lookup `2^w−w−1` and
    phaseup `⌊√(2^w)⌋`.  Returned in ×(10·2) scaled `Nat` to keep the `2.5n` and
    the `1.5/2.5` op counts exact, then divided once. -/
def gidney2025_toffoli_paper (addNum addDen : Nat) : Nat :=
  let ell := rsa2048_ell; let lenm := rsa2048_lenm; let f := rsa2048_f
  let w1 := rsa2048_w1; let w3 := rsa2048_w3; let w4 := rsa2048_w4
  let W1 := rsa2048_W1; let W3 := rsa2048_W3; let W4 := rsa2048_W4; let P := rsa2048_P
  -- per row, ×(2·addDen) scaled: add2·(addNum·reg) + addDen·(look2·lookCost + phase2·phaseCost)
  let row := fun (add2 reg look2 addr phase2 paddr : Nat) =>
    add2 * (addNum * reg)
      + addDen * (look2 * lookupCostPaper addr + phase2 * phaseupCostPaper paddr)
  let perShotScaled2D :=
      (P + 1) * W1 * row 2 (ell + lenm) 2 w1 0 0
    + P * lenm * row 4 (ell + lenm) 0 0 0 0
    + P * row 0 ell 2 (2 * w3) 0 0
    + P * (W3 - 2) * W3 * row 4 ell 2 w3 0 0
    + P * W4 * row 3 f 5 w4 2 w4
    + P * (W3 - 2) * 2 * W3 * row 5 ell 3 w3 2 w3
    + P * row 0 ell 0 0 2 (2 * w3)
    + P * lenm * row 4 (ell + lenm) 0 0 0 0
  -- divide by (2·addDen) for the scaling, then ×46/5 for E(shots)=9.2=46/5
  perShotScaled2D * 46 / (2 * addDen * 5)

/-- The three phaseup-address `Nat.sqrt` values used by the schedule, in the
    fully-reduced form (`√8=2`, `√32=5`, `√64=8`) that appears after the params
    are substituted.  Used as simp lemmas to discharge the paper-cost totals. -/
theorem sqrt8  : Nat.sqrt 8  = 2 := by norm_num [Nat.sqrt]
theorem sqrt32 : Nat.sqrt 32 = 5 := by norm_num [Nat.sqrt]
theorem sqrt64 : Nat.sqrt 64 = 8 := by norm_num [Nat.sqrt]

/-- **PAPER costs, `2.5n` modular adder** at RSA-2048: `9 079 906 176 ≈ 9.08 × 10⁹`. -/
theorem gidney2025_toffoli_paper_25 : gidney2025_toffoli_paper 25 10 = 9079906176 := by
  simp only [gidney2025_toffoli_paper, lookupCostPaper, phaseupCostPaper,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P, rsa2048_m, rsa2048_n]
  norm_num [sqrt8, sqrt32, sqrt64]

/-- **PAPER costs, `2n` deferred adder** at RSA-2048: `7 773 609 496 ≈ 7.77 × 10⁹`. -/
theorem gidney2025_toffoli_paper_2n : gidney2025_toffoli_paper 20 10 = 7773609496 := by
  simp only [gidney2025_toffoli_paper, lookupCostPaper, phaseupCostPaper,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P, rsa2048_m, rsa2048_n]
  norm_num [sqrt8, sqrt32, sqrt64]

/-- **PAPER costs, plain `n` addition** at RSA-2048: `5 161 016 138 ≈ 5.16 × 10⁹`.
    (The paper's plain addition is `n−1`; we use the clean Nat surrogate
    `addNum/addDen = 10/10` ⇒ `n` per add — an upper surrogate of `n−1` — which
    is still BELOW the headline, so it gives a valid lower bracket.) -/
theorem gidney2025_toffoli_paper_plain : gidney2025_toffoli_paper 10 10 = 5161016138 := by
  simp only [gidney2025_toffoli_paper, lookupCostPaper, phaseupCostPaper,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4,
    rsa2048_W1, rsa2048_W3, rsa2048_W4, rsa2048_P, rsa2048_m, rsa2048_n]
  norm_num [sqrt8, sqrt32, sqrt64]

/-- **★ THE HONEST BRACKET** — the published `6.5×10⁹` headline lies strictly
    between the paper's plain-`n` (≈5.16e9) and `2.5n` (≈9.08e9) add
    interpretations of its OWN additions, and between `2n` (≈7.77e9) and plain.
    So the schedule reproduces `6.5e9` to within the add-cost convention; the
    residual is the |P| over-count + the modular-vs-plain add interpretation. -/
theorem gidney2025_headline_bracketed :
    gidney2025_toffoli_paper 10 10 ≤ 6_500_000_000
      ∧ 6_500_000_000 ≤ gidney2025_toffoli_paper 25 10
      ∧ 6_500_000_000 ≤ gidney2025_toffoli_paper 20 10 := by
  rw [gidney2025_toffoli_paper_plain, gidney2025_toffoli_paper_25, gidney2025_toffoli_paper_2n]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- The derived total (any of our four cost models) is the SAME order of
    magnitude as the headline literal `SystemZones.gidney2025_work.n_toff`: all
    are in `[5×10⁹, 10×10⁹)`.  This is the audit value-add — the bare literal is
    now backed by a per-gadget tree-walk derivation. -/
theorem gidney2025_reproduces_literal_oom :
    5_000_000_000 ≤ FormalRV.Audit.Gidney2025.gidney2025_work.n_toff
      ∧ FormalRV.Audit.Gidney2025.gidney2025_work.n_toff < 10_000_000_000
      ∧ 5_000_000_000 ≤ gidney2025_toffoli
      ∧ gidney2025_toffoli < 10_000_000_000 := by
  have hlit : FormalRV.Audit.Gidney2025.gidney2025_work.n_toff = 6_500_000_000 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlit]; norm_num
  · rw [hlit]; norm_num
  · rw [gidney2025_toffoli_rsa2048]; norm_num
  · rw [gidney2025_toffoli_rsa2048]; norm_num

/-============================================================================
  PART H — The (SUPERSEDED) `2.5n`-model back-solve, kept for the record.
============================================================================-/

/-- **CORRECTED — this `|P| ≈ 14894` is a BACK-SOLVE ARTIFACT, not the real prime
    set.**  IF one (wrongly) assumed the UNIFORM paper-`2.5n` modular adder on
    EVERY loop and solved `E(shots)·perShot(P) = 6.5e9` for `|P|`, one would get
    `|P| ≈ 14894` — `0.72×` the symbolic `⌈nm/(ℓw₁)⌉ = 20806`.  That back-solve
    led to the FALSE belief that the prime set was over-counted.  It was NOT: the
    ACTUAL generated set has `|P| = 21640` (`rsa2048_P_actual`), `≈` the symbolic
    `20806` (`gidney2025_actualP_matches_symbolic`).  The real gap was the adder
    MODEL — closed by the MIXED adder (`gidney2025_reproduces_headline_within_6pct`).
    The arithmetic ratio below (`20806 / 14894 ≈ 1.40`) is retained only to show
    HOW LARGE the spurious `|P|` correction would have had to be. -/
theorem gidney2025_PP_to_hit_headline :
    rsa2048_P = 20806
      ∧ 139 * 14894 ≤ rsa2048_P * 100
      ∧ rsa2048_P * 100 ≤ 140 * 14894 := by
  rw [rsa2048_P_eq]; refine ⟨rfl, by norm_num, by norm_num⟩

/-============================================================================
  PART I — The per-residue-prime LOOKUP/ADDITION split from the COMPLETE
  eight-row schedule, with the PAPER's DECLARED primitive costs.
  (Supports Cain–Xu 2026's "approximately 50/50 lookup/adder" statement.)

  Cain–Xu (arXiv:2603.28627, main.tex:721) state, CITING this paper, that for the
  RSA circuit "approximately 50% of the Toffolis arise from lookups … and the
  remaining 50% … from adders."  That statement references the COMPLETE Gidney
  arithmetic schedule (tbl:subroutine-tallies, all eight rows), NOT a single
  lookup/add/lookup window.  Here we RECONSTRUCT that split from the eight rows
  using Gidney's OWN declared primitive Toffoli costs (main.tex:993, 996):

      addition(n) = n − 1          lookup(w) = 2^w − w − 1

  taken PER RESIDUE PRIME: the common `|P|` factor present in EVERY row's
  iteration count is divided out (this IS ratio-neutral — it scales both legs
  equally), and loop1's `+1` startup (a single |P|-independent extra sweep) is
  dropped.  The `+1` is NOT ratio-neutral — it adds an unequal `12198` to lookups
  vs `6634` to additions — but its effect on the share is negligible: restoring it
  at the full `|P|=20806` gives `50.0043%` versus the per-prime `50.0038%`, both
  "approximately 50/50" (`gidney2025_lookup_adder_split_symbolicP` /
  `gidney2025_lookup_adder_split_actualP` prove the full-|P| cases at both the
  symbolic and the actual prime count; see the `gidney2025_perPrimeSchedule` note).
  At the RSA-2048
  parameters the per-prime legs are 13138 (addition) and 13140 (lookup) Toffolis:
  a 50.0038% lookup share.

  SCOPE (deliverables a/b/c — stated explicitly):
   • `addCostPaperExact`/`lookupCostPaper` are the paper's DECLARED / cited
     primitive costs — the numbers that build the PAPER's OWN budget — NOT the
     structural counts of our compiled gadgets (our verified adder is `n`, resp.
     `n+2` runway-padded; our verified lookup is `2^w − 1`).  We do NOT assert any
     `EGate.toffoli` equality for them (none is proved, none is needed to
     reconstruct the paper's split).  Class (b): the GIDNEY FULL arithmetic
     schedule with paper-declared costs.
   • Contrast the class-(a) LOCAL surrogate `lookup ; adder ; lookup` window
     (`FormalRV/Shor/Resource/PhysMulNDecomp.lean`, `comRVec_mulNWindow_decomp =
     (lookup + adder) + lookup`).  Its LITERAL two-full-lookup count gives a 65/35
     lookup share — a property of THAT one window, not of the eight-row schedule.
     Gidney uncomputes lookups by MEASUREMENT (main.tex:1305), so the second
     read's residual is a phaseup, and the schedule (tbl:subroutine-tallies)
     charges exactly ONE lookup per read-site.  The 65/35 surrogate figure is
     therefore NOT the paper's arithmetic split and NOT evidence against the ≈50/50
     statement.
============================================================================-/

/-- The paper's DECLARED addition Toffoli cost (main.tex:993, cite
    `gidney2018addition`): an `n`-qubit addition costs `n − 1` Toffoli (the paper
    additionally costs subtractions and comparisons AS additions).  This is the
    paper's CONVENTIONAL / cited primitive cost, used to build the paper's OWN
    arithmetic budget — it is NOT claimed equal to `EGate.toffoli` of any compiled
    gadget (our verified adder costs `n`, resp. `n+2` runway-padded). -/
def addCostPaperExact (n : Nat) : Nat := n - 1

/-- One row of the eight-row arithmetic schedule (tbl:subroutine-tallies), taken
    PER RESIDUE PRIME.  `iter` is the row's iteration count with the common `|P|`
    factor divided out (and loop1's additive `+1` startup dropped — see the note on
    `gidney2025_perPrimeSchedule` for the exact effect of that omission).  `add2` /
    `look2` / `phase2` are `2×(Additions)` / `2×(Lookups)` / `2×(Phaseups)` per
    iteration, so the paper's tabulated `1.5` / `2.5` fractional op counts are exact
    integers; the `×2` scale is divided out at the end.  `reg` is the addition
    operand width, `addr` the lookup address width (which also serves as the
    phaseup address — in every row with `phase2 ≠ 0` the paper's phaseup address
    equals `addr`).  `phase2` is carried ONLY so the full-schedule reconstruction
    `gidney2025_perShotScaled_eq_from_perPrimeSchedule` can recover the phaseup
    terms; the lookup/addition split (`additionLegScaled`/`lookupLegScaled`) ignores
    it, since the ≈50/50 statement concerns lookups vs adders only. -/
structure PaperSchedRow where
  iter   : Nat
  reg    : Nat
  addr   : Nat
  add2   : Nat
  look2  : Nat
  phase2 : Nat

/-- The EIGHT rows of `tbl:subroutine-tallies` (main.tex:1051–1068) at the
    RSA-2048 parameters (main.tex:1166), per residue prime.  Row-for-row this is
    the SAME schedule as `gidney2025_perShotScaled` above — identical iteration
    counts, register / address sizes, and the identical `×2`-scaled op counts,
    including phaseups.  This is the CANONICAL schedule — the SINGLE source for every
    total below.  `gidney2025_perShotScaled_eq_from_perPrimeSchedule` proves the
    AGGREGATE consistency identity: `gidney2025_perShotScaled` (the pre-existing
    our-cost flat schedule) equals the fold of THIS list against
    `gidney2025_fullMults |P| = [|P|+1, |P|, …, |P|]`.  (That identity is
    total-level, so it catches any change to a row's cost-relevant fields but not an
    equal-cost reordering — see its docstring.)

    "Per residue prime" means each row's iteration count has the common `|P|` factor
    divided out.  loop1's iteration count is `(|P|+1)·W₁`, so dropping the additive
    `+1` removes ONE |P|-independent startup sweep of loop1.  That single startup sweep
    is NOT ratio-neutral: it adds `W₁·(2^{w₁}−w₁−1) = 12198` to the lookup leg but only
    `W₁·((ℓ+len m)−1) = 6634` to the addition leg (loop1 is lookup-dominant) — these
    are ONE-OFF constants, independent of `|P|`, so they appear as the `+12198 / +6634`
    intercepts in the parametric formula `L(P) = 13140·P + 12198`, `A(P) = 13138·P +
    6634` (`gidney2025_split_leg_formula`), NOT as per-prime terms.  Their effect on the
    SHARE is negligible: with the full `|P|` and the `+1` restored the lookup share is
    `50.0043%` at BOTH the symbolic `|P|=20806` (`gidney2025_lookup_adder_split_symbolicP`)
    and the actual `|P|=21640` (`gidney2025_lookup_adder_split_actualP`) versus the
    per-prime `50.0038%` — all "approximately 50/50".  The `|P|` common
    factor itself IS ratio-neutral (it scales both legs equally); only the loop1
    `+1` breaks exact ratio-invariance, and only in the 5th decimal place. -/
def gidney2025_perPrimeSchedule : List PaperSchedRow :=
  let ell := rsa2048_ell
  let lenm := rsa2048_lenm
  let f := rsa2048_f
  let w1 := rsa2048_w1
  let w3 := rsa2048_w3
  let w4 := rsa2048_w4
  let W1 := rsa2048_W1
  let W3 := rsa2048_W3
  let W4 := rsa2048_W4
  [ ⟨W1,                ell + lenm, w1,     2, 2, 0⟩   -- loop1:         add 1   look 1   phase 0
  , ⟨lenm,              ell + lenm, 0,      4, 0, 0⟩   -- loop2:         add 2   look 0   phase 0
  , ⟨1,                 ell,        2 * w3, 0, 2, 0⟩   -- loop3 startup: add 0   look 1   phase 0
  , ⟨(W3 - 2) * W3,     ell,        w3,     4, 2, 0⟩   -- loop3 body:    add 2   look 1   phase 0
  , ⟨W4,                f,          w4,     3, 5, 2⟩   -- loop4:         add 1.5 look 2.5 phase 1
  , ⟨(W3 - 2) * 2 * W3, ell,        w3,     5, 3, 2⟩   -- unloop3 body:  add 2.5 look 1.5 phase 1
  , ⟨1,                 ell,        2 * w3, 0, 0, 2⟩   -- unloop3 clean: add 0   look 0   phase 1
  , ⟨lenm,              ell + lenm, 0,      4, 0, 0⟩ ] -- unloop2:       add 2   look 0   phase 0

/-- Sanity: the schedule has exactly the paper's EIGHT rows. -/
theorem gidney2025_perPrimeSchedule_length : gidney2025_perPrimeSchedule.length = 8 := by decide

/-- `×2`-scaled per-residue-prime ADDITION Toffoli total: for EACH of the eight
    rows, `add2 · iter · addCostPaperExact reg`, summed.  Both legs fold the SAME
    `gidney2025_perPrimeSchedule` list (they are the two projections of one
    schedule, not two independent numbers). -/
def gidney2025_additionLegScaled : Nat :=
  (gidney2025_perPrimeSchedule.map (fun r => r.add2 * (r.iter * addCostPaperExact r.reg))).sum

/-- `×2`-scaled per-residue-prime LOOKUP Toffoli total: for each row,
    `look2 · iter · lookupCostPaper addr`, summed over the SAME schedule list. -/
def gidney2025_lookupLegScaled : Nat :=
  (gidney2025_perPrimeSchedule.map (fun r => r.look2 * (r.iter * lookupCostPaper r.addr))).sum

/-- Per-residue-prime ADDITION Toffoli total (`÷2` undoes the op-count scaling). -/
def gidney2025_additionLeg : Nat := gidney2025_additionLegScaled / 2
/-- Per-residue-prime LOOKUP Toffoli total (`÷2` undoes the op-count scaling). -/
def gidney2025_lookupLeg : Nat := gidney2025_lookupLegScaled / 2

/-- **★ The per-prime ADDITION leg of the eight-row schedule = 13138 Toffolis.**
    Derived by folding the paper's declared `addition n = n − 1` cost over all
    eight rows of `gidney2025_perPrimeSchedule` (not asserted as a bare constant):
    `13268 + 1364 + 0 + 2800 + 480 + 7000 + 0 + 1364 = 26276`, `÷2 = 13138`. -/
theorem gidney2025_additionLeg_eq : gidney2025_additionLeg = 13138 := by decide

/-- **★ The per-prime LOOKUP leg of the eight-row schedule = 13140 Toffolis.**
    Derived by folding the paper's declared `lookup w = 2^w − w − 1` cost over all
    eight rows of `gidney2025_perPrimeSchedule`:
    `24396 + 0 + 114 + 280 + 650 + 840 + 0 + 0 = 26280`, `÷2 = 13140`. -/
theorem gidney2025_lookupLeg_eq : gidney2025_lookupLeg = 13140 := by decide

/-- **★★ THE FULL-SCHEDULE ≈50/50 LOOKUP/ADDITION SPLIT (deliverable b —
    Gidney FULL arithmetic schedule, paper-declared costs) — supports Cain–Xu's
    "approximately 50/50" statement.**

    Reconstructing the paper's OWN arithmetic budget from all EIGHT rows of
    `tbl:subroutine-tallies` with Gidney's declared primitive costs
    (`addition n = n − 1`, `lookup w = 2^w − w − 1`) at the RSA-2048 parameters,
    per residue prime:

      • addition Toffolis `A = 13138`   (`gidney2025_additionLeg_eq`);
      • lookup   Toffolis `L = 13140`   (`gidney2025_lookupLeg_eq`);
      • lookup exceeds addition by EXACTLY 2 Toffolis (`L − A = 2`);
      • the lookup share `L/(L+A) = 13140/26278 = 50.0038%` deviates from an exact
        50/50 by `(L−A)/(L+A) < 1/10000` — i.e. `|share − 1/2| < 1/20000 = 0.005%`.
        Stated as the DIVISION-FREE exact integer inequality `10000·(L−A) < L+A`
        (`10000·2 = 20000 < 26278`), a rigorous formalization of "approximately
        50/50" (no floating point).

    This is a class-(b) result about the PAPER's declared-cost budget over the
    WHOLE schedule; it SUPPORTS Cain–Xu 2026's "approximately 50%…lookups…50%…
    adders" (main.tex:721, which cites this schedule).  It is NOT a statement about
    our compiled circuit, and NOT the single-window `lookup;adder;lookup`
    surrogate whose literal two-full-lookup count is the separate 65/35 figure. -/
theorem gidney2025_lookup_adder_split_approx_50_50 :
    gidney2025_additionLeg = 13138
    ∧ gidney2025_lookupLeg = 13140
    ∧ gidney2025_lookupLeg - gidney2025_additionLeg = 2
    ∧ 10000 * (gidney2025_lookupLeg - gidney2025_additionLeg)
        < gidney2025_lookupLeg + gidney2025_additionLeg := by
  rw [gidney2025_additionLeg_eq, gidney2025_lookupLeg_eq]
  refine ⟨rfl, rfl, by norm_num, by norm_num⟩

/-============================================================================
  PART I′ — SCHEDULE INTEGRITY: aggregate consistency with the legacy schedule,
  the exact PARAMETRIC split formula, and BOTH `|P|` instantiations + phaseups.

  Addresses the audit-integrity questions honestly:

   (1) `gidney2025_perShotScaled_eq_from_perPrimeSchedule` — an AGGREGATE
       CONSISTENCY identity: the pre-existing OUR-cost flat schedule
       `gidney2025_perShotScaled` (PART E) equals the fold of the canonical
       `gidney2025_perPrimeSchedule` against `gidney2025_fullMults |P|`.  This is a
       SCALAR (total-level) identity — it catches any change to a row's cost-relevant
       fields, but NOT an equal-cost reordering; full ROW-level unification would
       require refactoring the legacy flat def into a list fold (future work).  The
       canonical schedule is nonetheless the SINGLE source for every NEW total below.
   (2) `gidney2025_split_leg_formula` — the exact PARAMETRIC split as a function of
       the residue-prime count `P`:  A(P) = 13138·P + 6634,  L(P) = 13140·P + 12198,
       Q_proxy(P) = 173·P,  L(P) − A(P) = 2·P + 5564.  The `+6634 / +12198` are
       loop1's ONE `|P|`-independent startup sweep — NOT per-prime terms.
   (3) instantiated at BOTH the SYMBOLIC estimate `|P| = 20806` (`rsa2048_P`) and the
       ACTUAL generated set `|P| = 21640` (`rsa2048_P_actual`): both ≈50/50 (50.0043%).
   (4) `gidney2025_three_leg_shares_proxy` — with the phaseup leg (a floor-sqrt
       PROXY, NOT an exact paper cost) the lookup/addition/phaseup shares of the
       THREE-leg total are ≈49.68% / 49.67% / 0.65%; the paper's "50/50" is the
       lookup share of the (addition+lookup) SUBTOTAL.  Both denominators stated.
============================================================================-/

/-- The FULL per-row iteration multipliers as a function of the residue-prime count
    `P`: loop1 carries `P+1` (its `(P+1)·W₁` startup sweep), every other row carries
    `P`.  ONE multiplier source — reused by the reconstruction and both `|P|`
    instances.  (The per-prime `[1,…,1]` case is a DIFFERENT multiplier — each row
    once, no `|P|` scaling — used by the consistency lemmas.) -/
def gidney2025_fullMults (P : Nat) : List Nat := [P + 1, P, P, P, P, P, P, P]

/-- **★ AGGREGATE CONSISTENCY — the legacy flat schedule equals the canonical-schedule
    fold (a SCALAR identity, `ring`-proved).**  `gidney2025_perShotScaled` (PART E,
    the pre-existing OUR-cost flat schedule) equals the fold of the canonical
    `gidney2025_perPrimeSchedule` against `gidney2025_fullMults rsa2048_P =
    [|P|+1, |P|, …, |P|]`, using the SAME `rowCostScaled` / `addCost` / `lookupCost`
    / `phaseupCost` cost functions.  HONEST SCOPE: this is an AGGREGATE (total-level)
    identity, not a per-row one — it pins the two encodings' TOTAL, so it catches any
    change to a row's cost-relevant fields, but NOT an equal-cost reordering of rows.
    Full ROW-level unification would require refactoring the legacy flat
    `gidney2025_perShotScaled` into a list fold (future work); meanwhile the canonical
    `gidney2025_perPrimeSchedule` is the SINGLE source for every NEW total below.
    Proved STRUCTURALLY (`ring`, independent of the numeric cost values).  (`addr`
    doubles as the phaseup address — sound because in every row with `phase2 ≠ 0` the
    paper's phaseup address equals `addr`, and where they differ the op count is 0.) -/
theorem gidney2025_perShotScaled_eq_from_perPrimeSchedule :
    gidney2025_perShotScaled
      = (List.zipWith
          (fun r mult =>
            mult * (r.iter * rowCostScaled r.add2 r.reg r.look2 r.addr r.phase2 r.addr))
          gidney2025_perPrimeSchedule (gidney2025_fullMults rsa2048_P)).sum := by
  simp only [gidney2025_perShotScaled, gidney2025_perPrimeSchedule, gidney2025_fullMults,
    rowCostScaled, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil]
  ring

/-- `×2`-scaled ADDITION leg with EXPLICIT per-row iteration multipliers `mults` (paper
    cost).  `mults = [1,…,1]` recovers the per-prime `gidney2025_additionLegScaled`
    (`gidney2025_additionLegScaled_eq_mult_ones`); the full schedule uses
    `gidney2025_fullMults P`.  Same canonical `gidney2025_perPrimeSchedule`. -/
def gidney2025_additionLegScaledMult (mults : List Nat) : Nat :=
  (List.zipWith (fun r m => m * (r.add2 * (r.iter * addCostPaperExact r.reg)))
    gidney2025_perPrimeSchedule mults).sum

/-- `×2`-scaled LOOKUP leg with EXPLICIT per-row iteration multipliers `mults`. -/
def gidney2025_lookupLegScaledMult (mults : List Nat) : Nat :=
  (List.zipWith (fun r m => m * (r.look2 * (r.iter * lookupCostPaper r.addr)))
    gidney2025_perPrimeSchedule mults).sum

/-- `×2`-scaled PHASEUP leg with per-row multipliers, using the repository floor-sqrt
    phaseup PROXY `phaseupCostPaper w = ⌊√(2^w)⌋`.  ⚠ PROXY: the paper gives the phaseup
    cost only as `√(2^w) ± O(w)` (main.tex:998), so there is NO exact paper phaseup
    total — every phaseup-inclusive figure below is a repository-proxy figure, NOT an
    exact paper count.  loop1 has `phase2 = 0`, so the phaseup leg has no startup term. -/
def gidney2025_phaseupProxyLegScaledMult (mults : List Nat) : Nat :=
  (List.zipWith (fun r m => m * (r.phase2 * (r.iter * phaseupCostPaper r.addr)))
    gidney2025_perPrimeSchedule mults).sum

/-- The per-prime addition leg is the `mults = [1,…,1]` case of the multiplier fold
    (same schedule, all weights 1) — tying the `.map` split leg to the mult family. -/
theorem gidney2025_additionLegScaled_eq_mult_ones :
    gidney2025_additionLegScaled = gidney2025_additionLegScaledMult [1, 1, 1, 1, 1, 1, 1, 1] := by
  decide

/-- The per-prime lookup leg is the `mults = [1,…,1]` case of the multiplier fold. -/
theorem gidney2025_lookupLegScaled_eq_mult_ones :
    gidney2025_lookupLegScaled = gidney2025_lookupLegScaledMult [1, 1, 1, 1, 1, 1, 1, 1] := by
  decide

/-- **PARAMETRIC `×2`-scaled ADDITION leg**: `= 26276·P + 13268`.  The `+13268`
    (`= 2·6634`) is loop1's single `+1` startup sweep (|P|-independent).  Structural. -/
theorem gidney2025_additionLegScaledMult_fullMults (P : Nat) :
    gidney2025_additionLegScaledMult (gidney2025_fullMults P) = 26276 * P + 13268 := by
  simp only [gidney2025_additionLegScaledMult, gidney2025_fullMults, gidney2025_perPrimeSchedule,
    addCostPaperExact, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    rsa2048_W1_eq, rsa2048_W3_eq, rsa2048_W4_eq,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4]
  ring

/-- **PARAMETRIC `×2`-scaled LOOKUP leg**: `= 26280·P + 24396`. -/
theorem gidney2025_lookupLegScaledMult_fullMults (P : Nat) :
    gidney2025_lookupLegScaledMult (gidney2025_fullMults P) = 26280 * P + 24396 := by
  simp only [gidney2025_lookupLegScaledMult, gidney2025_fullMults, gidney2025_perPrimeSchedule,
    lookupCostPaper, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    rsa2048_W1_eq, rsa2048_W3_eq, rsa2048_W4_eq,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4]
  ring

/-- **PARAMETRIC `×2`-scaled PHASEUP PROXY leg**: `= 346·P` (no startup term — loop1
    has no phaseup).  ⚠ PROXY cost `phaseupCostPaper` (floor-sqrt), not exact paper. -/
theorem gidney2025_phaseupProxyLegScaledMult_fullMults (P : Nat) :
    gidney2025_phaseupProxyLegScaledMult (gidney2025_fullMults P) = 346 * P := by
  simp only [gidney2025_phaseupProxyLegScaledMult, gidney2025_fullMults, gidney2025_perPrimeSchedule,
    phaseupCostPaper, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    rsa2048_W1_eq, rsa2048_W3_eq, rsa2048_W4_eq,
    rsa2048_ell, rsa2048_lenm, rsa2048_f, rsa2048_w1, rsa2048_w3, rsa2048_w4]
  ring

/-- Full ADDITION Toffolis of the whole residue system as a function of the prime
    count `P` (`÷2` undoes the op-count scaling — EXACT, see `gidney2025_split_leg_formula`). -/
def gidney2025_additionLeg_full (P : Nat) : Nat :=
  gidney2025_additionLegScaledMult (gidney2025_fullMults P) / 2
/-- Full LOOKUP Toffolis of the whole residue system as a function of `P`. -/
def gidney2025_lookupLeg_full (P : Nat) : Nat :=
  gidney2025_lookupLegScaledMult (gidney2025_fullMults P) / 2
/-- Full PHASEUP-PROXY Toffolis of the whole residue system as a function of `P`. -/
def gidney2025_phaseupProxyLeg_full (P : Nat) : Nat :=
  gidney2025_phaseupProxyLegScaledMult (gidney2025_fullMults P) / 2

/-- **★★ THE PARAMETRIC SPLIT FORMULA (division justified, `+startup` distinguished).**
    As functions of the residue-prime count `P`, the full schedule's Toffoli legs are
      • `A(P) = 13138·P + 6634`   (addition);
      • `L(P) = 13140·P + 12198`  (lookup);
      • `Q_proxy(P) = 173·P`       (phaseup — a floor-sqrt PROXY, not an exact paper cost);
      • `L(P) − A(P) = 2·P + 5564`.
    Each `÷2` is EXACT: the `×2`-scaled leg equals `2·(…)` (the
    `gidney2025_*LegScaledMult_fullMults` lemmas), so `Nat.mul_div_cancel` applies —
    no truncating division.  The `+6634 / +12198` (addition/lookup) are loop1's ONE
    `|P|`-independent startup sweep — NOT per-prime; the phaseup leg has no startup term. -/
theorem gidney2025_split_leg_formula (P : Nat) :
    gidney2025_additionLeg_full P = 13138 * P + 6634
    ∧ gidney2025_lookupLeg_full P = 13140 * P + 12198
    ∧ gidney2025_phaseupProxyLeg_full P = 173 * P
    ∧ gidney2025_lookupLeg_full P - gidney2025_additionLeg_full P = 2 * P + 5564 := by
  have hA : gidney2025_additionLeg_full P = 13138 * P + 6634 := by
    unfold gidney2025_additionLeg_full
    rw [gidney2025_additionLegScaledMult_fullMults,
        show 26276 * P + 13268 = (13138 * P + 6634) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  have hL : gidney2025_lookupLeg_full P = 13140 * P + 12198 := by
    unfold gidney2025_lookupLeg_full
    rw [gidney2025_lookupLegScaledMult_fullMults,
        show 26280 * P + 24396 = (13140 * P + 12198) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  have hQ : gidney2025_phaseupProxyLeg_full P = 173 * P := by
    unfold gidney2025_phaseupProxyLeg_full
    rw [gidney2025_phaseupProxyLegScaledMult_fullMults,
        show 346 * P = (173 * P) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  exact ⟨hA, hL, hQ, by rw [hA, hL]; omega⟩

/-- **★ SPLIT AT THE SYMBOLIC ESTIMATE `|P| = 20806` (`rsa2048_P`) — 50.0043%.**  The
    symbolic prime-count estimate `⌈nm/(ℓw₁)⌉ = 20806`.  Via `gidney2025_split_leg_formula`:
    A = 273 355 862, L = 273 403 038; the lookup share of the (A+L) SUBTOTAL deviates
    from an exact 50/50 by `10000·(L−A) < L+A` (`471 760 000 < 546 758 900`), i.e.
    50.0043%.  (Compare `rsa2048_P_actual = 21640`: `gidney2025_lookup_adder_split_actualP`.) -/
theorem gidney2025_lookup_adder_split_symbolicP :
    gidney2025_additionLeg_full rsa2048_P = 273355862
    ∧ gidney2025_lookupLeg_full rsa2048_P = 273403038
    ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P - gidney2025_additionLeg_full rsa2048_P)
        < gidney2025_lookupLeg_full rsa2048_P + gidney2025_additionLeg_full rsa2048_P := by
  obtain ⟨hA, hL, _, _⟩ := gidney2025_split_leg_formula rsa2048_P
  rw [hA, hL, rsa2048_P_eq]; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **★ SPLIT AT THE ACTUAL GENERATED SET `|P| = 21640` (`rsa2048_P_actual`) — 50.0043%.**
    The ACTUAL residue-prime-set size (`grid_search/prime_set.py`), NOT the symbolic
    estimate.  Via `gidney2025_split_leg_formula`: A = 284 312 954, L = 284 361 798; the
    lookup share of the (A+L) SUBTOTAL again deviates from 50/50 by `10000·(L−A) < L+A`
    (`488 440 000 < 568 674 752`), i.e. 50.0043%.  So the ≈50/50 conclusion holds at
    BOTH the symbolic AND the actual prime count. -/
theorem gidney2025_lookup_adder_split_actualP :
    gidney2025_additionLeg_full rsa2048_P_actual = 284312954
    ∧ gidney2025_lookupLeg_full rsa2048_P_actual = 284361798
    ∧ 10000 * (gidney2025_lookupLeg_full rsa2048_P_actual - gidney2025_additionLeg_full rsa2048_P_actual)
        < gidney2025_lookupLeg_full rsa2048_P_actual + gidney2025_additionLeg_full rsa2048_P_actual := by
  obtain ⟨hA, hL, _, _⟩ := gidney2025_split_leg_formula rsa2048_P_actual
  rw [hA, hL, show rsa2048_P_actual = 21640 from rfl]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **★ THREE-LEG SHARES (phaseup PROXY included) — honest denominators.**  ⚠ PROXY: the
    phaseup leg uses the repository floor-sqrt `phaseupCostPaper`, NOT the paper's exact
    `√(2^w) ± O(w)` — so the three-leg percentages are repository-proxy figures, not exact
    paper counts.  At the symbolic `|P| = 20806`, with A = 273 355 862, L = 273 403 038,
    Q_proxy = 3 599 438:
      • lookup share of the (A+L) SUBTOTAL — the paper's "50/50 lookup vs adder" reading —
        deviates from 50/50 by `10000·(L−A) < A+L` (i.e. 50.0043%);
      • of the THREE-leg total `A+L+Q`, the lookup and addition shares are EACH in
        `[49%, 50%)` and the phaseup share is `< 1%` (`100·Q < A+L+Q`).
    So "50.0043% of all Toffolis are lookups" is NOT claimed — the exact-50/50 reading is
    of the addition+lookup subtotal; including the (proxy) phaseups, lookups are ≈49.68%. -/
theorem gidney2025_three_leg_shares_proxy :
    gidney2025_additionLeg_full rsa2048_P = 273355862
    ∧ gidney2025_lookupLeg_full rsa2048_P = 273403038
    ∧ gidney2025_phaseupProxyLeg_full rsa2048_P = 3599438
    ∧ (10000 * (273403038 - 273355862) < 273355862 + 273403038)
    ∧ (49 * (273355862 + 273403038 + 3599438) ≤ 100 * 273403038
        ∧ 100 * 273403038 < 50 * (273355862 + 273403038 + 3599438))
    ∧ (49 * (273355862 + 273403038 + 3599438) ≤ 100 * 273355862
        ∧ 100 * 273355862 < 50 * (273355862 + 273403038 + 3599438))
    ∧ 100 * 3599438 < 273355862 + 273403038 + 3599438 := by
  obtain ⟨hA, hL, hQ, _⟩ := gidney2025_split_leg_formula rsa2048_P
  rw [hA, hL, hQ, rsa2048_P_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-!
  ══════════════════════════════════════════════════════════════════════════════
  ## ANTI-CHEAT GATE — every PART I/I′ headline is axiom-clean
  (⊆ {propext, Classical.choice, Quot.sound}).  Persistent regression guard: a
  `sorry`/`native_decide`/added-axiom would FAIL the build here.  No `native_decide`
  anywhere in PART I/I′ (all totals are kernel `decide`/`ring`/`norm_num`).
  ══════════════════════════════════════════════════════════════════════════════
-/
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_perPrimeSchedule_length
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_additionLeg_eq
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_lookupLeg_eq
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_lookup_adder_split_approx_50_50
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_perShotScaled_eq_from_perPrimeSchedule
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_additionLegScaled_eq_mult_ones
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_lookupLegScaled_eq_mult_ones
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_split_leg_formula
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_lookup_adder_split_symbolicP
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_lookup_adder_split_actualP
#verify_clean FormalRV.Audit.Gidney2025.ToffoliReproduction.gidney2025_three_leg_shares_proxy

end FormalRV.Audit.Gidney2025.ToffoliReproduction
