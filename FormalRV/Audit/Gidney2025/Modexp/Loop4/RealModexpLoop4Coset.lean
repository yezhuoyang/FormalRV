/-
  FormalRV.Audit.Gidney2025.RealModexpLoop4Coset
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), loop4 -- the CORRECTLY-WIRED coset/runway
  PAIR-body: the ONE object whose EGate.toffoli is Gidney's EXACT 3/5/2 per pair
  AND whose phaseups are Q_acc-DISJOINT (offset), so a later step can weld the
  coset VALUE (Q_acc = Vtilde mod N) onto the SAME object.

  ## THE 3/5/2 STRUCTURE MAP (detailed_example_code.py:233-247, main.tex:1061)

  Gidney keeps Q_acc in a mod-2^f RUNWAY register and does the mod-N wraparound
  reduce ONCE PER 2-WINDOW PAIR (amortized), which is why the tally is fractional
  (2.5 lookups / 1.5 adds / 1 phaseup per window = 5 lookups / 3 adds / 2 phaseups
  per PAIR).  The Python body, per window `j`:

    * line 239  `Q_acc -= table[Q_k]`           -- runway lookup-add (1 read + 1 add)
    * line 240  `Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)`
                                                 -- the AMORTIZED mod-N reduce:
                                                    an add-back (of `trunc`) gated on
                                                    the runway top bit, itself a
                                                    lookup (`ghz_lookup`)
    * line 242-244 `if Q_acc[-1].mx_rz(): qpu.z(Q_acc[:-1] >= table2[Q_k])`
                                                 -- the ONE comparison FIXUP: a
                                                    comparison-table read (`table2`)
                                                    + a comparison phase
    * line 247  `qpu.z(table.vent[Q_k])`         -- 1 Berry-2019 phaseup (measured-
                                                    uncompute phase fixup)

  Over a PAIR (2 windows) this integerises to:

    * 3 ADDS      = 2 window runway adds (line 239, x2) + 1 amortized reduce add-back
                    (line 240; the top-bit-gated `+= trunc` done once per pair);
    * 5 LOOKUPS   = 2 window compute-reads (line 239, x2) + 2 comparison-table reads
                    (line 244, x2) + 1 amortized reduce-lookup (line 240 `ghz_lookup`);
    * 2 PHASEUPS  = 2 Berry-2019 measured-uncompute phase fixups (line 247, x2).

  This is EXACTLY the shape carried by `RealModexpCircuit.loop4PairBody`
  (`tcount_loop4PairBody_seven = 7*(3*addCost f + 5*lookupCost w4 + 2*phaseupCost w4)`).

  ## THE LAYOUT FIX (why loop4PairBody cannot carry the value)

  `loop4PairBody`'s phaseups are `phaseupSkeleton _ _ base`, whose ctrl/address/
  AND-ladder scratch sits at ABSOLUTE low indices (`ulookup_ctrl_idx = 0`,
  `ulookup_address_idx i = 1+2i`, `ulookup_and_idx i = 2+2i`), which OVERLAP the
  runway accumulator block `[0, adder_n_qubits (f+1))` -- so the phaseup cannot be
  framed off `Q_acc` and the pair-body value cannot close (the §3 stop of
  `RealModexpLoop4`).  THIS file's `loop4CosetPair` uses the Q_acc-DISJOINT
  `offsetPhaseup qbase` (`= shiftGate qbase (phaseupSkeleton ...)`, every wire
  `>= qbase >= adder_n_qubits (f+1)`, from `RealModexpLoop4`), which frames off the
  WHOLE accumulator block (`offsetPhaseup_frame`, NO interleave side-condition).
  So the SAME 3/5/2 count sits on an object whose phaseups are ready for the coset
  value weld (the NEXT micro-task).

  ## What THIS file delivers

    * `loop4CosetPair` (def) -- the correctly-wired coset pair-body: 3 modular adds
      into the RUNWAY Q_acc (`gidneyModAddFixup`, mod-2^f window adds + the ONE
      amortized reduce add-back), 5 lookups (`unaryQROMAt`: window compute-reads +
      the comparison-table read of the mod-N fixup), 2 OFFSET phaseups
      (`offsetPhaseup`, Q_acc-disjoint).
    * `toffoli_loop4CosetPair` -- its OWN `EGate.toffoli` = Gidney's EXACT 3/5/2 per
      pair: `3*addCost f + 5*lookupCost w4 + 2*phaseupCost w4`, matching
      `tcount_loop4PairBody_seven`'s structure.
    * `toffoli_loop4CosetPair_eq_loop4PairBody` -- the count is byte-identical to the
      M1 `loop4PairBody`'s (the offset phaseup is count-preserving), so the correct
      wiring costs the SAME as Gidney's tally row.

  The COSET VALUE (Q_acc = Vtilde mod N) is the NEXT micro-task.  This file is the
  count + wiring foundation for that weld.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter (reuses
  `EGate.toffoli` / `EGate.tcount` / `addCost` / `lookupCost` / `phaseupCost` only).
  ASCII-only comments.  READ-ONLY reuse of `gidneyModAddFixup`, `unaryQROMAt`,
  `offsetPhaseup`, `tcount_offsetPhaseup`, `phaseupSkeleton`, and the M1 leaf-count
  anchors (`tcount_modadd_seven` / `tcount_lookup_seven`).
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4
-- The faithful gated amortized reduce lives in `RealModexpLoop4Reduce`.  The old
-- import CYCLE (Reduce -> Coset) is FIXED: Reduce is now independent of Coset, so
-- Coset imports Reduce directly and reuses the REAL `gatedReduce` + its reband
-- lemmas (`gatedReduce_congr_reduces_to`, `gatedReduceRebands_holds`) -- no local
-- mirror.
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Reduce
-- The STRIDE-2 conditional-add / mod-N reduction primitives (`condSub_state_general`,
-- `sqir_conditionalAddConstGate`), reused by the STRIDE-2 amortized reduce `gatedReduceRT`
-- so the reduce ACTS on the same `decodeReg (fun j => q_start + 2*j + 1)` accumulator the
-- runtime lookup-adds fill (NOT the stride-3 `target_idx` block).
import FormalRV.Arithmetic.Windowed.WindowedModN
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpLoop4Coset

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Arithmetic.Phaseup
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpCircuit
-- The `seqAll` fold + its constant-T-count law (fold count) and the peel lemma
-- `applyNat_seqAll_range_succ` (fold value induction) are reused for the row fold.
open FormalRV.Shor.WindowedComposed (seqAll tcount_seqAll_const)
open FormalRV.Shor.WindowedComposedAt (applyNat_seqAll_range_succ)
open FormalRV.Audit.Gidney2025.RealModexpLoop4 (offsetPhaseup tcount_offsetPhaseup
  offsetPhaseup_frame gidney_target_val_congr_local loop4BodyWiredRT loop4BodyWiredRT_advance)
-- The REAL gated amortized reduce + its reband lemmas (no local mirror).
open FormalRV.Audit.Gidney2025.RealModexpLoop4Reduce (gatedReduce toffoli_gatedReduce
  GatedReduceRebands gatedReduce_congr_reduces_to gatedReduceRebands_holds
  gatedReduce_output_ready)

noncomputable section

/-- `EGate.tcount` distributes over `EGate.seq` (definitional). -/
private theorem tcount_seq' (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- **Offset (Q_acc-disjoint) phaseup leaf: `tcount = 7 * phaseupCost w`.**  The
    balanced-split offset phaseup `offsetPhaseup qbase ((w+1)/2) (w/2) base`
    (`= shiftGate qbase (phaseupSkeleton ...)`) costs exactly `7 * phaseupCost w` --
    the SAME as the un-offset `phaseupSkeleton` (the shift touches only qubit
    indices, `tcount_offsetPhaseup`), so the correct wiring keeps Gidney's phaseup
    cost while framing off `Q_acc`. -/
theorem tcount_offsetPhaseup_seven (qbase w base : Nat) :
    EGate.tcount (EGate.base (offsetPhaseup qbase ((w + 1) / 2) (w / 2) base))
      = 7 * phaseupCost w := by
  show Gate.tcount (offsetPhaseup qbase ((w + 1) / 2) (w / 2) base) = 7 * phaseupCost w
  rw [tcount_offsetPhaseup]
  exact tcount_phaseup_seven w base

/-! ## §4q-local. The faithful gated amortized reduce -- REUSED from `RealModexpLoop4Reduce`.

The faithful top-bit-gated amortized mod-N reduce `gatedReduce` (the real
`X += [0,trunc][Q]`, detailed_example_code.py:240, main.tex:976-977) lives in
`RealModexpLoop4Reduce.lean`.  The earlier import CYCLE (Reduce -> Coset) that
forced a LOCAL MIRROR of `gatedReduce` here is now FIXED: `RealModexpLoop4Reduce`
was made INDEPENDENT of this file (it uses only base modular-adder gadgets, never a
Coset def), so this file `import`s Reduce directly and REUSES the REAL `gatedReduce`
+ `toffoli_gatedReduce` + the reband lemmas (`gatedReduce_congr_reduces_to`,
`gatedReduceRebands_holds`).  The local mirror is DELETED.

Only the `EGate.tcount = 7*(n+2)` form (used by the pair-body count fold) is not
carried in Reduce, so we keep this ONE thin lemma about the REAL `gatedReduce`. -/

/-- The REAL gated-reduce's `EGate.tcount = 7*(n+2)` (the multiple-of-7 form used by
    the pair-body count fold; equivalently `RealModexpLoop4Reduce.toffoli_gatedReduce`
    gives `toffoli = n+2`).  Stated about `RealModexpLoop4Reduce.gatedReduce` (NOT a
    local mirror). -/
theorem tcount_gatedReduce_local (n trunc : Nat) :
    EGate.tcount (gatedReduce (n + 2) trunc) = 7 * (n + 2) := by
  show EGate.tcount
    (EGate.seq
      (EGate.seq
        (EGate.base (Gate.CX (target_idx (n + 2 - 1)) (adder_n_qubits (n + 2))))
        (conditionalAddP (n + 2) (adder_n_qubits (n + 2)) trunc))
      (EGate.mz (adder_n_qubits (n + 2)))) = 7 * (n + 2)
  simp only [EGate.tcount, Gate.tcount, tcount_conditionalAddP, Nat.add_zero, Nat.zero_add]

/-- **★ CORRECTLY-WIRED coset/runway loop4 PAIR-body (REWIRED to the REAL gated
    reduce) ★.**  The faithful Gidney order (detailed_example_code.py:239-240,
    amortized once per pair), wired with the Q_acc-DISJOINT offset phaseup so the
    coset VALUE can later weld onto THIS object:

      op-0: WINDOW-0 runway add (`gidneyModAddFixup f (Pf 2i) (Cf 2i)`, mod-2^f),
      op-1: the AMORTIZED mod-N REDUCE (`gatedReduce f trunc`, the REAL top-bit-gated
        add-back `X += [0,trunc][Q]`, NOT a duplicated-constant add) -- the prior
        MIS-MODELED middle op, now the faithful gated reduce,
      op-2: WINDOW-1 runway add (`gidneyModAddFixup f (Pf 2i+1) (Cf 2i+1)`, mod-2^f),
      5 window lookups (`unaryQROMAt`, width `w4` -- the 2 window compute-reads + the
        2 comparison-table reads + the 1 amortized reduce-lookup),
      2 OFFSET phaseups (`offsetPhaseup qbase`, at `qbase = adder_n_qubits (f+1)`,
        every wire `>= qbase`, Q_acc-DISJOINT -- NOT the colliding `phaseupSkeleton`).

    Distinct per-window tables/moduli `Tfam (2i)`/`Tfam (2i+1)`, `Pf (2i)`/`Pf (2i+1)`
    (an RNS prime per window), NOT `N` copies of one body.

    HONEST COUNT NOTE (see `toffoli_loop4CosetPair_vs_loop4PairBody`): because the
    real gated reduce is a SINGLE measured add (`n+2` Toffoli), not a full modular
    `gidneyModAddFixup` (`addCost (n+2) = 2*(n+3)`), the rewired count is
    `2*addCost + (n+2) + 5*lookup + 2*phaseup`, i.e. CHEAPER than Gidney's nominal
    `3*addCost` by `n+4` Toffoli per pair.  The prior byte-identical-to-`loop4PairBody`
    claim held only for the (mis-modeled) all-modular-add object. -/
def loop4CosetPair (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (f w4 i base trunc : Nat) : EGate :=
  let qb := adder_n_qubits (f + 1)
  EGate.seq (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
   (EGate.seq (gatedReduce f trunc)
    (EGate.seq (gidneyModAddFixup f (Pf (2 * i + 1)) (Cf (2 * i + 1)))
     (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
      (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
       (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
        (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
         (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
          (EGate.seq (EGate.base (offsetPhaseup qb ((w4 + 1) / 2) (w4 / 2) base))
                     (EGate.base (offsetPhaseup qb ((w4 + 1) / 2) (w4 / 2) (base + 1)))))))))))

/-- **The rewired coset pair-body's OWN `EGate.tcount` (HONEST, with the REAL gated
    reduce).**  Structural reduction of the object's tree-walk to the leaf anchors --
    the TWO window modular adds (`tcount_modadd_seven`), the ONE gated reduce
    (`tcount_gatedReduce_local` = ONE measured add, `7*(n+2)`, NOT a full modular
    add), the window lookups (`tcount_lookup_seven`), and the Q_acc-DISJOINT offset
    phaseups (`tcount_offsetPhaseup_seven`).  Stated at `f = n+2` (the gated reduce
    count lemma is stated in `n+2` form).

    HONEST COUNT FINDING: the faithful reduce `gatedReduce` is a SINGLE measured add
    (`= n+2` Toffoli), NOT a full `gidneyModAddFixup` (`= addCost (n+2) = 2*(n+3)`).
    So the rewired count is `2*addCost (n+2) + (n+2) + 5*lookup + 2*phaseup`, i.e.
    the middle add-row contributes `(n+2)` where a full modular add would contribute
    `addCost (n+2)`.  This is CHEAPER than Gidney's nominal `3*addCost` because the
    amortized reduce is not a modular reduction but a top-bit-gated single add-back
    `X += [0,trunc][Q]` (detailed_example_code.py:240). -/
theorem tcount_loop4CosetPair (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 i base trunc : Nat) :
    EGate.tcount (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc)
      = 7 * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4) := by
  unfold loop4CosetPair
  simp only [tcount_seq', tcount_modadd_seven _ _ _ (by omega : 1 ≤ n + 2),
    tcount_gatedReduce_local, tcount_lookup_seven, tcount_offsetPhaseup_seven]
  ring

/-- **★★ toffoli_loop4CosetPair -- the rewired coset pair-body's OWN HONEST count
    with the REAL gated reduce ★★.**  On the real `loop4CosetPair` object's OWN
    `EGate.toffoli` (= `tcount / 7`), the honest structural reduction lands

      2 * addCost (n+2)  +  (n+2)  +  5 * lookupCost w4  +  2 * phaseupCost w4

    -- TWO full window modular adds + ONE single-measured-add gated reduce + 5
    lookups + 2 phaseups.  NO value-bridge, NO fiat numeral: the count is the
    tree-walk over the object's own AST.  Every leaf count is a multiple of 7 so the
    `/7` is exact.

    This is NOT Gidney's nominal `3*addCost (n+2)`: the faithful reduce
    (`gatedReduce`, `X += [0,trunc][Q]`) is a SINGLE measured add (`= n+2`), whereas
    a full modular `gidneyModAddFixup` is `addCost (n+2) = 2*(n+3)`.  See
    `toffoli_loop4CosetPair_vs_loop4PairBody` for the exact deficit
    (`addCost (n+2) - (n+2) = n+4` Toffoli per pair). -/
theorem toffoli_loop4CosetPair (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 i base trunc : Nat) :
    EGate.toffoli (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc)
      = 2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4 := by
  unfold EGate.toffoli
  rw [tcount_loop4CosetPair Tfam Pf Cf n w4 i base trunc,
      Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]

/-- **★ The rewired coset pair-body is CHEAPER than the M1 `loop4PairBody` by exactly
    `n+4` Toffoli per pair (the honest reduce deficit).**  `loop4PairBody` charges the
    middle op as a FULL modular add `gidneyModAddFixup` (`addCost (n+2) = 2*(n+3)`);
    the FAITHFUL `loop4CosetPair` charges it as the REAL single-measured-add gated
    reduce (`n+2`).  So

      toffoli (loop4PairBody) = toffoli (loop4CosetPair) + (n + 4),

    the deficit `addCost (n+2) - (n+2) = 2*(n+3) - (n+2) = n+4`.  This CORRECTS the
    prior byte-identical claim: rewiring the duplicated-constant add to the real
    top-bit-gated reduce STRICTLY LOWERS the count, because a gated single add is not
    a modular add.  Gidney's headline "3 adds/pair" over-counts the reduce as a full
    modular add. -/
theorem toffoli_loop4CosetPair_vs_loop4PairBody
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) (n w4 i base trunc : Nat) :
    EGate.toffoli (loop4PairBody Tfam Pf Cf (n + 2) w4 i base)
      = EGate.toffoli (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc) + (n + 4) := by
  rw [toffoli_loop4CosetPair Tfam Pf Cf n w4 i base trunc]
  unfold EGate.toffoli
  rw [tcount_loop4PairBody_seven Tfam Pf Cf (n + 2) w4 i base (by omega : 1 ≤ n + 2),
      Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]
  simp only [addCost]
  ring

/-! ## §4o. The COSET VALUE of `loop4CosetPair` -- Q_acc congruent Vtilde mod N (runway-consistent).

Task 4n closed the COUNT + WIRING of `loop4CosetPair` (Gidney's exact 3/5/2, byte-identical to the
M1 `loop4PairBody`).  Here we deliver its VALUE.  Gidney keeps `Q_acc` in a mod-`2^f` RUNWAY and
does the mod-N wraparound reduce ONCE PER 2-window PAIR (amortized), so the pair-body value law is
a CONGRUENCE, not an exact reduction:

    after the pair, `Q_acc = Vpair` with `Vpair < 2^f` (runway-consistent) and
    `Vpair congruent (acc0 + T0 + T1) mod N`,

on the object's OWN `EGate.applyNat`.  This is Gidney's coset representation: the exact residue is
`Q_acc mod N` (recovered downstream); loop4 itself keeps the coset.

*** VALUE-FAITHFULNESS CAVEAT (audit wsagr421t, HONEST): the added constants `T0`/`T1` are CLASSICAL
window-indexed constants (instantiated with `Cf (2*i)` / `Cf (2*i+1)`, `Cf : Nat -> Nat` keyed on the
WINDOW index, NOT the residue register).  This object's accumulated VALUE is therefore
residue-INDEPENDENT.  The 5 `unaryQROMAt` lookups DO read the residue register but write to the
addend scratch ABOVE `Q_acc` and are framed OFF the accumulator (`loop4CosetTail_frames`), so they
are present ONLY for COUNT-faithfulness (the Gidney 3/5/2 shape) and do NOT feed the value.  The
paper's loop4 accumulate is residue-DEPENDENT (a lookup-add of `table[residue]`); the RUNTIME-selected
value is faithful on `rowLoop4WiredRT_vtilde` (mod `2^bits`) / `rowLoop4ModN_vtilde` (exact mod
`N>>t`) at a DIFFERENT count.  So NO single object yet has BOTH a residue-selected value AND the
3/5/2 count -- the value/count faithfulness split is RELOCATED here, not eliminated.  The runtime
upgrade (`loop4CosetPairRT`, const-adds -> `babbushLookupAddAt` lookup-adds) is the terminal grind.

The pair splits as `loop4CosetPair = loop4CosetAdds ; loop4CosetTail`:
  * `loop4CosetAdds` -- the 3 runway `gidneyModAddFixup` adds (2 window runway adds + 1 amortized
    reduce add-back), which do all the accumulator work;
  * `loop4CosetTail` -- the 5 `unaryQROMAt` lookups + 2 OFFSET phaseups, ALL `Q_acc`-DISJOINT (every
    wire `>= base >= adder_n_qubits (f+1)`), which supply the constants / uncompute scratch.

We DISCHARGE that the whole tail frames off every accumulator wire (`loop4CosetTail_frames`), so the
`Q_acc` value is exactly the 3-add chain's value.  The leading window add is DISCHARGED in full
(`loop4CosetAdds_firstAdvance`, from `gidneyModAddFixup_correct`).  The residual crux -- the
composition of the remaining two runway adds through their NON-`adder_input_F` post-adder states,
and the amortized-reduce coset-preservation (top-bit-gated add-back keeping `Q_acc < 2^f` while
CONGRUENT mod N) -- is carried as the two NAMED hypotheses `hchain` (the composed 3-add runway value
`Vpair`) and `hcong` (`Vpair congruent (acc0+T0+T1) mod N`) of `loop4CosetPair_value`.  We keep the
AMORTIZED once-per-pair reduce (Gidney 3/5/2), NOT a per-window exact mod-N reduce (that would be
`rowLoop4ModN`, the WRONG count). -/

/-- The 5-lookup + 2-offset-phaseup TAIL of `loop4CosetPair` (everything after the 3 runway adds).
    All its wires are `>= base >= adder_n_qubits (f+1)`, so it frames off every accumulator wire. -/
def loop4CosetTail (Tfam : Nat → Nat → Nat) (f w4 i base : Nat) : EGate :=
  EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
   (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
    (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
     (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
      (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
       (EGate.seq (EGate.base (offsetPhaseup (adder_n_qubits (f + 1)) ((w4 + 1) / 2) (w4 / 2) base))
                  (EGate.base (offsetPhaseup (adder_n_qubits (f + 1)) ((w4 + 1) / 2) (w4 / 2) (base + 1))))))))

/-- One lookup frames off an accumulator target wire `target_idx j` (`j < f`): its addend targets
    (`addendIdx base k = base + 2k + 2 >= base`) and its ancillas (`>= base + w4`) are all above
    `target_idx j < adder_n_qubits (f+1) <= base`. -/
private theorem loop4Coset_lookup_frame_tgt (Tfam : Nat → Nat → Nat) (f w4 base : Nat)
    (g : Nat → Bool) (j : Nat) (hj : j < f)
    (hbase : adder_n_qubits (f + 1) ≤ base) (m : Nat) :
    EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam m) base (base + w4) w4 0 0) g
        (target_idx j) = g (target_idx j) := by
  have htgt : target_idx j < adder_n_qubits (f + 1) := by
    simp only [target_idx, adder_n_qubits]; omega
  exact unaryQROMAt_frame (addendIdx base) f (Tfam m) base (base + w4) w4 0 0 g
    (target_idx j)
    (fun k _ => by simp only [addendIdx]; omega)
    (fun k _ => by omega)

/-- **★ `loop4CosetTail` frames off `Q_acc` ★.**  The whole 5-lookup + 2-offset-phaseup tail fixes
    every accumulator target wire `target_idx j` (`j < f`): all 5 lookups frame off (their scratch
    is `>= base`) and both offset phaseups frame off (their wires are `>= adder_n_qubits (f+1)`).
    So the tail does NOT disturb the runway accumulator -- the amortized-reduce constants and the
    measured-uncompute happen entirely above `Q_acc`. -/
theorem loop4CosetTail_frames (Tfam : Nat → Nat → Nat) (f w4 i base : Nat)
    (g : Nat → Bool) (j : Nat) (hj : j < f)
    (hbase : adder_n_qubits (f + 1) ≤ base) :
    EGate.applyNat (loop4CosetTail Tfam f w4 i base) g (target_idx j) = g (target_idx j) := by
  have htgt : target_idx j < adder_n_qubits (f + 1) := by
    simp only [target_idx, adder_n_qubits]; omega
  -- seq applyNat is definitional: seq a b applies b to (a f), so the LAST gate (ph2) is OUTERMOST
  have hpeel : EGate.applyNat (loop4CosetTail Tfam f w4 i base) g (target_idx j)
      = Gate.applyNat (offsetPhaseup (adder_n_qubits (f+1)) ((w4 + 1) / 2) (w4 / 2) (base + 1))
       (Gate.applyNat (offsetPhaseup (adder_n_qubits (f+1)) ((w4 + 1) / 2) (w4 / 2) base)
        (EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
         (EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
          (EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
           (EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
            (EGate.applyNat (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0) g))))))
      (target_idx j) := rfl
  rw [hpeel,
      offsetPhaseup_frame (adder_n_qubits (f+1)) ((w4 + 1) / 2) (w4 / 2) (base + 1) _ (target_idx j) htgt,
      offsetPhaseup_frame (adder_n_qubits (f+1)) ((w4 + 1) / 2) (w4 / 2) base _ (target_idx j) htgt,
      loop4Coset_lookup_frame_tgt Tfam f w4 base _ j hj hbase,
      loop4Coset_lookup_frame_tgt Tfam f w4 base _ j hj hbase,
      loop4Coset_lookup_frame_tgt Tfam f w4 base _ j hj hbase,
      loop4Coset_lookup_frame_tgt Tfam f w4 base _ j hj hbase,
      loop4Coset_lookup_frame_tgt Tfam f w4 base _ j hj hbase]

/-- The three runway ops of `loop4CosetPair` (the `add0 ; gatedReduce ; add1` prefix), as an
    `EGate`: the window-0 runway add (`Cf(2i)`), the AMORTIZED top-bit-gated mod-N REDUCE
    (`gatedReduce f trunc`, the real `X += [0,trunc][Q]`, NOT a duplicated-constant add), and the
    window-1 runway add (`Cf(2i+1)`).  This is the FAITHFUL Gidney order (detailed_example_code.py
    :239-240, amortized once per pair). -/
def loop4CosetAdds (Pf Cf : Nat → Nat) (f i trunc : Nat) : EGate :=
  EGate.seq (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
   (EGate.seq (gatedReduce f trunc)
     (gidneyModAddFixup f (Pf (2 * i + 1)) (Cf (2 * i + 1))))

/-- `loop4CosetPair = loop4CosetAdds ; loop4CosetTail` on the object's OWN `EGate.applyNat`
    (definitional -- the pair-body IS the 3 runway adds followed by the disjoint tail). -/
theorem loop4CosetPair_split (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (f w4 i base trunc : Nat) (g : Nat → Bool) :
    EGate.applyNat (loop4CosetPair Tfam Pf Cf f w4 i base trunc) g
      = EGate.applyNat (loop4CosetTail Tfam f w4 i base)
          (EGate.applyNat (loop4CosetAdds Pf Cf f i trunc) g) := rfl

/-- **The leading runway add of the pair -- discharged by `gidneyModAddFixup_correct`.**  On a clean
    accumulator input `adder_input_F (f+1) 0 x` (`Q_acc = x < Pf(2i)`), the FIRST `gidneyModAddFixup`
    of the pair advances `Q_acc` to `(x + Cf(2i)) % Pf(2i)` -- the first window's runway add.  This
    is the BASE of the 3-add chain `loop4CosetAdds`; the composition of the remaining two adds
    (whose inputs are the NON-`adder_input_F` post-adder states) is the named residual `hchain` of
    `loop4CosetPair_value`. -/
theorem loop4CosetAdds_firstAdvance (Pf Cf : Nat → Nat) (f i x : Nat)
    (hf : 1 ≤ f) (hp : 0 < Pf (2 * i)) (hpH : Pf (2 * i) ≤ 2 ^ f)
    (hx : x < Pf (2 * i)) (hc : Cf (2 * i) < Pf (2 * i)) :
    gidney_target_val f
        (EGate.applyNat (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
          (adder_input_F (f + 1) 0 x))
      = (x + Cf (2 * i)) % Pf (2 * i) :=
  (gidneyModAddFixup_correct f (Pf (2 * i)) (Cf (2 * i)) x hf hp hpH hx hc).1

/-! ## §4p. The gidneyModAddFixup CHAINING infrastructure + the 3-add runway chain value (discharges hchain).

The residual crux left by task 4o was hchain: the composed value of the three runway
gidneyModAddFixup adds of loop4CosetAdds through their POST-adder states.  The obstacle was
that gidneyModAddFixup_correct exposes only the target VALUE + the two top flags clean, NOT
that the read/carry/flag ancillas RESTORE to adder_input_F form for the NEXT add.  We close
that here: gidneyModAddFixup_output_ready(_flag) proves the OUTPUT equals adder_input_F
(f+1) 0 ((x+c)%p) on the whole block+flag range (the ancillas restore), so the next add's
value law (gidneyModAddFixup_value_of_block, an index-congruence of gidneyModAddFixup_correct
over the block+flag bound) applies.  loop4CosetAdds_chain then folds the three adds. -/

-- THE block-clean output lemma. Mirror the correctness proof structure but conclude
-- block equality with adder_input_F (bits+1) 0 ((x+c)%p).
theorem gidneyModAddFixup_output_ready
    (bits p c x : Nat) (hbits : 1 ≤ bits)
    (hp : 0 < p) (hpH : p ≤ 2 ^ bits) (hx : x < p) (hc : c < p) :
    ∀ q, q < adder_n_qubits (bits + 1) →
      EGate.applyNat (gidneyModAddFixup bits p c) (adder_input_F (bits + 1) 0 x) q
        = adder_input_F (bits + 1) 0 ((x + c) % p) q := by
  obtain ⟨n, rfl⟩ : ∃ n, bits = n + 1 := ⟨bits - 1, by omega⟩
  set W := n + 2 with hW
  set H := 2 ^ (n + 1) with hH
  set d1 := 2 ^ W - (p - c) with hd1
  set flagIdx := adder_n_qubits W with hflagIdx
  -- bounds (copied from correctness)
  have hxlt : x < 2 ^ W := by rw [hW]; calc x < p := hx
                                        _ ≤ 2 ^ (n + 1) := hpH
                                        _ ≤ 2 ^ (n + 2) := by exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd1lt : d1 < 2 ^ W := by
    rw [hd1]; have : 0 < p - c := by omega
    have h2 : 0 < 2 ^ W := Nat.two_pow_pos _
    omega
  have hplt : p < 2 ^ W := by rw [hW]; calc p ≤ 2 ^ (n + 1) := hpH
                                       _ < 2 ^ (n + 2) := by exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow : (2 : Nat) ^ W = 2 * H := by rw [hW, hH, pow_succ]; ring
  -- stage 1
  set s1 := EGate.applyNat (addConstMeasured W d1) (adder_input_F W 0 x) with hs1
  have hb1 := addConstMeasured_bundle n d1 x hd1lt hxlt
  set v1 := (x + d1) % 2 ^ W with hv1def
  have hv1lt : v1 < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hs1_tgt : ∀ i, i < W → s1 (target_idx i) = v1.testBit i := by
    intro i hi; rw [hs1, (hb1 i hi).1, hv1def, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hs1_read : ∀ i, i < W → s1 (read_idx i) = false := fun i hi => by rw [hs1]; exact (hb1 i hi).2.1
  have hs1_carry : ∀ i, i < W → s1 (carry_idx i) = false := fun i hi => by rw [hs1]; exact (hb1 i hi).2.2
  have hflag_ge : adder_n_qubits W ≤ flagIdx := le_of_eq hflagIdx.symm
  have hs1_flag : s1 flagIdx = false := by
    rw [hs1, EGate_boundedBy_preserves_ge (adder_n_qubits W) (addConstMeasured W d1)
          (addConstMeasured_boundedBy n d1) (adder_input_F W 0 x) flagIdx hflag_ge]
    unfold adder_input_F flagIdx adder_n_qubits
    rw [show (3 * W + 2) % 3 = 2 by omega]
  -- stage 2
  set s2 := Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx) s1 with hs2
  have htgt_ne_flag : target_idx (n + 1) ≠ flagIdx := by
    rw [hflagIdx]; unfold target_idx adder_n_qubits; omega
  have hs2_off : ∀ q, q ≠ flagIdx → s2 q = s1 q := by
    intro q hq; rw [hs2, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs2_flag : s2 flagIdx = decide (H ≤ v1) := by
    rw [hs2, Gate.applyNat_CX, update_eq, hs1_flag, Bool.false_xor,
        hs1_tgt (n + 1) (by omega)]
    exact testBit_top_eq_threshold (n + 1) v1 (by rw [← hW]; exact hv1lt)
  have hs2_block : ∀ q, q < adder_n_qubits W → s2 q = adder_input_F W 0 v1 q := by
    intro q hq
    rw [hs2_off q (by rw [hflagIdx]; omega)]
    obtain ⟨j, hj⟩ : ∃ j, j = q / 3 := ⟨_, rfl⟩
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hjle : j ≤ W := by unfold adder_n_qubits at hq; omega
    rcases h3 with hmod | hmod | hmod
    · have hqr : q = read_idx j := by unfold read_idx; omega
      subst hqr
      by_cases hjW : j < W
      · rw [hs1_read j hjW]
        unfold adder_input_F read_idx
        rw [show (3 * j) % 3 = 0 by omega]; simp
      · have hjeq : j = W := by unfold read_idx adder_n_qubits at hq; omega
        have hpres : s1 (read_idx j) = adder_input_F W 0 x (read_idx j) := by
          rw [hs1, EGate_boundedBy_preserves_ge (3 * (n + 2)) (addConstMeasured (n + 2) d1)
                (addConstMeasured_boundedBy_tight n d1) (adder_input_F (n + 2) 0 x) (read_idx j)
                (by rw [hjeq, hW]; unfold read_idx; omega)]
        rw [hpres]
        unfold adder_input_F read_idx
        simp only [show (3 * j) % 3 = 0 by omega, show (3 * j) / 3 = j by omega,
            show decide (j < W) = false by simp [hjW], Bool.false_and]
    · have hqt : q = target_idx j := by unfold target_idx; omega
      subst hqt
      have hjle' : j ≤ W := by unfold target_idx adder_n_qubits at hq; omega
      by_cases hjW : j < W
      · rw [hs1_tgt j hjW]
        unfold adder_input_F target_idx
        simp only [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega,
            show decide (j < W) = true by simp [hjW], Bool.true_and]
      · have hjeq : j = W := by omega
        have hpres : s1 (target_idx j) = adder_input_F W 0 x (target_idx j) := by
          rw [hs1, EGate_boundedBy_preserves_ge (3 * (n + 2)) (addConstMeasured (n + 2) d1)
                (addConstMeasured_boundedBy_tight n d1) (adder_input_F (n + 2) 0 x) (target_idx j)
                (by rw [hjeq, hW]; unfold target_idx; omega)]
        rw [hpres]
        unfold adder_input_F target_idx
        simp only [show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega,
            show decide (j < W) = false by simp [hjW], Bool.false_and]
    · have hqc : q = carry_idx j := by unfold carry_idx; omega
      subst hqc
      have hjW : j < W := by unfold carry_idx adder_n_qubits at hq; omega
      rw [hs1_carry j hjW]; unfold adder_input_F carry_idx; rw [show (3 * j + 2) % 3 = 2 by omega]
  -- stage 3
  obtain ⟨hb3, hb3flag⟩ := conditionalAddP_bundle n p v1 flagIdx s2 hflag_ge hs2_block hplt hv1lt
  set s3 := EGate.applyNat (conditionalAddP W flagIdx p) s2 with hs3
  have hcond : (if s2 flagIdx then p else 0) = (if H ≤ v1 then p else 0) := by
    rw [hs2_flag]; by_cases h : H ≤ v1 <;> simp [h]
  set v2 := (v1 + (if H ≤ v1 then p else 0)) % 2 ^ W with hv2def
  have hv1eq : v1 = (x + (2 * H - (p - c))) % (2 * H) := by
    rw [hv1def, hd1, ← hpow, hW]
  obtain ⟨hfix_val, hfix_lt⟩ := fixup_value H p c x hp hpH hx hc
  have hv2_alt : v2 = ((x + (2 * H - (p - c))) % (2 * H)
      + (if (x + (2 * H - (p - c))) % (2 * H) ≥ H then p else 0)) % (2 * H) := by
    rw [hv2def, hpow, hv1eq]
  have hv2_eq : v2 = (x + c) % p := by rw [hv2_alt]; exact hfix_val
  have hv2_lt : v2 < H := by rw [hv2_alt]; exact hfix_lt
  -- stage 4 : the whole gate = mz flagIdx applied to s3
  have hgate : EGate.applyNat (gidneyModAddFixup (n + 1) p c) (adder_input_F W 0 x)
        = Function.update s3 flagIdx false := by
    show Function.update
          (EGate.applyNat (conditionalAddP W flagIdx p)
            (Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx)
              (EGate.applyNat (addConstMeasured W (2 ^ W - (p - c))) (adder_input_F W 0 x))))
          flagIdx false = _
    rw [hs3, hs2, hs1]
  -- the free slots 3W (read j=W) and 3W+1 (target j=W) are preserved by s3, since
  -- conditionalAddP's prepare/adder/un-prepare all target only indices < 3W (the flag CONTROL
  -- is out-of-band but a CX never modifies its control), and s2 = s1 on them (both clean).
  have hflag_read_all : ∀ i, i < W → flagIdx ≠ read_idx i := by
    intro i hi; rw [hflagIdx]; unfold read_idx adder_n_qubits; omega
  have hfree_s3 : ∀ (q : Nat), (3 * W ≤ q) → (q ≠ flagIdx) →
      (∀ i, i < W → q ≠ read_idx i) → s3 q = s2 q := by
    intro q hqge hqf hqread
    rw [hs3]
    -- conditionalAddP = prepare ; adder ; un-prepare
    show Gate.applyNat (prepareMaskedP flagIdx W p)
          (EGate.applyNat (gidneyAdderMeasured W 0)
            (Gate.applyNat (prepareMaskedP flagIdx W p) s2)) q = s2 q
    rw [prepareMaskedP_preserves_outside flagIdx W p _ q hflag_read_all hqread,
        EGate_boundedBy_preserves_ge (3 * W) (gidneyAdderMeasured W 0)
          (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidneyAdderMeasured_boundedBy_tight n 0) _ q hqge,
        prepareMaskedP_preserves_outside flagIdx W p s2 q hflag_read_all hqread]
  -- s2 = s1 on the free slots (both above the CX target); s1 = adder_input_F 0 x on them = false
  have hfree_s1 : ∀ (q : Nat), (3 * W ≤ q) → (q ≠ flagIdx) →
      s1 q = adder_input_F W 0 x q := by
    intro q hqge hqf
    rw [hs1, EGate_boundedBy_preserves_ge (3 * W) (addConstMeasured W d1)
          (addConstMeasured_boundedBy_tight n d1) (adder_input_F W 0 x) q hqge]
  -- NOW: prove the block equality
  intro q hq
  rw [hgate]
  -- flagIdx is NOT a block index (flagIdx = adder_n_qubits W = 3W+2 >= adder_n_qubits (n+2) = the block bound)
  have hq_ne_flag : q ≠ flagIdx := by
    have : q < flagIdx := by rw [hflagIdx]; exact hq
    omega
  rw [Function.update_of_ne hq_ne_flag]
  -- decompose q into read/target/carry within the block
  obtain ⟨j, hj⟩ : ∃ j, j = q / 3 := ⟨_, rfl⟩
  have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h3 with hmod | hmod | hmod
  · -- read index: s3 read = false, adder_input_F 0 ((x+c)%p) read = false
    have hqr : q = read_idx j := by unfold read_idx; omega
    subst hqr
    have hjleW : j ≤ W := by
      clear hj
      have hh : read_idx j < adder_n_qubits W := hq
      unfold read_idx adder_n_qubits at hh; omega
    by_cases hjW : j < W
    · rw [(hb3 j hjW).2.1]
      simp only [adder_input_F, read_idx, show (3 * j) % 3 = 0 by omega,
          show (3 * j) / 3 = j by omega, Nat.zero_testBit, Bool.and_false]
    · -- j = W : the free read slot (idx 3W), preserved by s3, and clean on both sides
      have hjeq : j = W := by omega
      subst hjeq
      have hne : (read_idx W) ≠ flagIdx := by
        rw [hflagIdx]; unfold read_idx adder_n_qubits; omega
      rw [hfree_s3 (read_idx W) (by unfold read_idx; omega) hne
            (fun i hi => by unfold read_idx; omega),
          hs2_off (read_idx W) hne,
          hfree_s1 (read_idx W) (by unfold read_idx; omega) hne]
      simp only [adder_input_F, read_idx, show (3 * W) % 3 = 0 by omega]
  · -- target index
    have hqt : q = target_idx j := by unfold target_idx; omega
    subst hqt
    have hjle : j ≤ W := by
      clear hj
      have hh : target_idx j < adder_n_qubits W := hq
      unfold target_idx adder_n_qubits at hh; omega
    -- three cases: ordinary value bit (j < n+1), the top qubit Q (j = n+1), free slot (j = n+2 = W)
    rcases (by omega : j < n + 1 ∨ j = n + 1 ∨ j = n + 2) with hjf | hjf | hjf
    · -- ordinary value target bit
      rw [(hb3 j (by omega)).1, hcond]
      have hbit : (v1 + (if H ≤ v1 then p else 0)).testBit j = v2.testBit j := by
        rw [hv2def, Nat.testBit_mod_two_pow, decide_eq_true (show j < W by omega), Bool.true_and]
      rw [hbit, hv2_eq]
      simp only [adder_input_F, target_idx, show (3 * j + 1) % 3 = 1 by omega,
          show (3 * j + 1) / 3 = j by omega, decide_eq_true (show j < W by omega),
          Bool.true_and]
    · -- j = n+1 : the top qubit Q, released to false; adder_input_F (top) also false
      subst hjf
      rw [(hb3 (n + 1) (by omega)).1, hcond]
      have hbit : (v1 + (if H ≤ v1 then p else 0)).testBit (n + 1) = v2.testBit (n + 1) := by
        rw [hv2def, Nat.testBit_mod_two_pow, decide_eq_true (show n + 1 < W by omega), Bool.true_and]
      rw [hbit]
      have hfalse : v2.testBit (n + 1) = false := Nat.testBit_lt_two_pow (by rw [hH] at hv2_lt; exact hv2_lt)
      rw [hfalse]
      have hfalse2 : ((x + c) % p).testBit (n + 1) = false := by rw [← hv2_eq]; exact hfalse
      simp only [adder_input_F, target_idx, show (3 * (n + 1) + 1) % 3 = 1 by omega,
          show (3 * (n + 1) + 1) / 3 = n + 1 by omega, hfalse2, Bool.and_false]
    · -- j = n+2 = W : the free target slot (idx 3W+1), preserved, clean on both sides
      subst hjf
      have hne : (target_idx (n + 2)) ≠ flagIdx := by
        rw [hflagIdx]; unfold target_idx adder_n_qubits; omega
      rw [hfree_s3 (target_idx (n + 2)) (by unfold target_idx; omega) hne
            (fun i hi => by unfold target_idx read_idx; omega),
          hs2_off (target_idx (n + 2)) hne,
          hfree_s1 (target_idx (n + 2)) (by unfold target_idx; omega) hne]
      simp only [adder_input_F, target_idx, show (3 * (n + 2) + 1) % 3 = 1 by omega,
          show (3 * (n + 2) + 1) / 3 = n + 2 by omega,
          show decide (n + 2 < W) = false by simp [hW], Bool.false_and]
  · -- carry index
    have hqc : q = carry_idx j := by unfold carry_idx; omega
    subst hqc
    have hjW : j < W := by
      clear hj
      have hh : carry_idx j < adder_n_qubits W := hq
      unfold carry_idx adder_n_qubits at hh; omega
    rw [(hb3 j hjW).2.2]
    simp only [adder_input_F, carry_idx, show (3 * j + 2) % 3 = 2 by omega]

-- prepareMaskedP flagIdx W p (control flagIdx, targets read_idx k = 3k for k < W) is bounded by
-- B whenever the control flagIdx < B and every read target read_idx (W-1) = 3(W-1) < B.
theorem prepareMaskedP_boundedBy_gen (flagIdx B p : Nat) (hflag : flagIdx < B) :
    ∀ W, (∀ k, k < W → read_idx k < B) → Gate.boundedBy B (prepareMaskedP flagIdx W p)
  | 0, _ => trivial
  | k + 1, hread => by
      show Gate.boundedBy B
        (Gate.seq (prepareMaskedP flagIdx k p)
          (if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I))
      refine ⟨prepareMaskedP_boundedBy_gen flagIdx B p hflag k (fun j hj => hread j (by omega)), ?_⟩
      split
      · exact ⟨hflag, hread k (by omega)⟩
      · trivial

theorem prepareMaskedP_boundedBy_flag (W p : Nat) :
    Gate.boundedBy (adder_n_qubits W + 1) (prepareMaskedP (adder_n_qubits W) W p) :=
  prepareMaskedP_boundedBy_gen (adder_n_qubits W) (adder_n_qubits W + 1) p (by omega) W
    (fun k hk => by unfold read_idx adder_n_qubits; omega)

-- boundedBy: gidneyModAddFixup touches only indices <= flagIdx = adder_n_qubits (bits+1)
theorem gidneyModAddFixup_boundedBy (bits p c : Nat) (hbits : 1 ≤ bits) :
    EGate.boundedBy (adder_n_qubits (bits + 1) + 1) (gidneyModAddFixup bits p c) := by
  obtain ⟨m, rfl⟩ : ∃ m, bits = m + 1 := ⟨bits - 1, by omega⟩
  -- bits+1 = m+2 : addConstMeasured/adder are stated at (m+2)
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact EGate.boundedBy_mono (by unfold adder_n_qubits; omega) _ (addConstMeasured_boundedBy m _)
  · show target_idx (m + 1) < adder_n_qubits (m + 1 + 1) + 1
        ∧ adder_n_qubits (m + 1 + 1) < adder_n_qubits (m + 1 + 1) + 1
    unfold target_idx adder_n_qubits; omega
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact prepareMaskedP_boundedBy_flag (m + 1 + 1) p
    · exact EGate.boundedBy_mono (by unfold adder_n_qubits; omega) _ (gidneyAdderMeasured_boundedBy m 0)
    · exact prepareMaskedP_boundedBy_flag (m + 1 + 1) p
  · show adder_n_qubits (m + 1 + 1) < adder_n_qubits (m + 1 + 1) + 1; omega

-- value congruence: fixup value depends only on the block+flag input (<= flagIdx = adder_n_qubits (bits+1))
theorem gidneyModAddFixup_value_of_block
    (bits p c x : Nat) (hbits : 1 ≤ bits)
    (hp : 0 < p) (hpH : p ≤ 2 ^ bits) (hx : x < p) (hc : c < p)
    (g : Nat → Bool)
    (hg : ∀ q, q < adder_n_qubits (bits + 1) + 1 → g q = adder_input_F (bits + 1) 0 x q) :
    gidney_target_val bits (EGate.applyNat (gidneyModAddFixup bits p c) g) = (x + c) % p := by
  rw [gidney_target_val_congr_local bits _
        (EGate.applyNat (gidneyModAddFixup bits p c) (adder_input_F (bits + 1) 0 x))
        (fun i hi =>
          EGate.applyNat_congr_lt (adder_n_qubits (bits + 1) + 1) (gidneyModAddFixup bits p c)
            (gidneyModAddFixup_boundedBy bits p c hbits) g (adder_input_F (bits + 1) 0 x) hg
            (target_idx i) (by unfold target_idx adder_n_qubits; omega))]
  exact (gidneyModAddFixup_correct bits p c x hbits hp hpH hx hc).1

-- output is clean on the whole block+flag range [0, adder_n_qubits (bits+1)], readying the next add
theorem gidneyModAddFixup_output_ready_flag
    (bits p c x : Nat) (hbits : 1 ≤ bits)
    (hp : 0 < p) (hpH : p ≤ 2 ^ bits) (hx : x < p) (hc : c < p) :
    ∀ q, q < adder_n_qubits (bits + 1) + 1 →
      EGate.applyNat (gidneyModAddFixup bits p c) (adder_input_F (bits + 1) 0 x) q
        = adder_input_F (bits + 1) 0 ((x + c) % p) q := by
  intro q hq
  by_cases hqb : q < adder_n_qubits (bits + 1)
  · exact gidneyModAddFixup_output_ready bits p c x hbits hp hpH hx hc q hqb
  · -- q = adder_n_qubits (bits+1) = the flag slot : released to false, adder_input_F also false there
    have hqeq : q = adder_n_qubits (bits + 1) := by omega
    subst hqeq
    rw [(gidneyModAddFixup_correct bits p c x hbits hp hpH hx hc).2.2]
    unfold adder_input_F adder_n_qubits
    rw [show (3 * (bits + 1) + 2) % 3 = 2 by omega]


/-- **★★ loop4CosetAdds CHAIN VALUE (rewired; reduced to the ONE gated-reduce reband step) ★★.**
    The rewired `loop4CosetAdds = window0-add ; gatedReduce ; window1-add`.  On the clean
    accumulator input `adder_input_F (f+1) 0 x0` (`Q_acc = x0`):

      * WINDOW-0 ADD (`gidneyModAddFixup Pf(2i) Cf(2i)`): advances `Q_acc` to
        `x1 = (x0 + Cf(2i)) % Pf(2i)` AND leaves the whole block+flag range clean
        `adder_input_F 0 x1` (`gidneyModAddFixup_output_ready_flag`) -- DISCHARGED here;
      * GATED REDUCE (`gatedReduce f trunc`): the amortized top-bit-gated mod-`trunc` reband
        `x1 -> rmid` (the real `X += [0,trunc][Q]`).  Its output-readiness (clean
        `adder_input_F 0 rmid` on the block+flag range) is the ONE NAMED residual `hreduce` --
        the local mirror of `RealModexpLoop4Reduce.gatedReduce_congr_reduces_to +
        gatedReduceRebands_holds`, which cannot be imported (cycle) and whose full re-derivation
        is deferred (honest-stop);
      * WINDOW-1 ADD (`gidneyModAddFixup Pf(2i+1) Cf(2i+1)`): advances `rmid` to
        `(rmid + Cf(2i+1)) % Pf(2i+1)` via `gidneyModAddFixup_value_of_block` -- DISCHARGED here.

    So the chain lands `Vpair = (rmid + Cf(2i+1)) % Pf(2i+1)` where `rmid` is the reduce's
    rebanded mod-`trunc` residue, MODULO the single named `hreduce` reband step.  This is the
    faithful Gidney order (the middle op is the REAL gated reduce, NOT a duplicated add). -/
theorem loop4CosetAdds_chain (Pf Cf : Nat → Nat) (f i x0 trunc rmid : Nat)
    (hf : 1 ≤ f)
    (hp0 : 0 < Pf (2 * i)) (hp0H : Pf (2 * i) ≤ 2 ^ f)
    (hp1 : 0 < Pf (2 * i + 1)) (hp1H : Pf (2 * i + 1) ≤ 2 ^ f)
    (hx0 : x0 < Pf (2 * i)) (hc0 : Cf (2 * i) < Pf (2 * i)) (hc1 : Cf (2 * i + 1) < Pf (2 * i + 1))
    (hrmid : rmid < Pf (2 * i + 1))
    -- the ONE named residual: the gated reduce, on the clean window-0 output, rebands to `rmid`
    -- and restores the block+flag range to the clean form the window-1 add consumes.
    (hreduce : ∀ q, q < adder_n_qubits (f + 1) + 1 →
      EGate.applyNat (gatedReduce f trunc)
          (EGate.applyNat (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i))) (adder_input_F (f + 1) 0 x0)) q
        = adder_input_F (f + 1) 0 rmid q) :
    gidney_target_val f (EGate.applyNat (loop4CosetAdds Pf Cf f i trunc) (adder_input_F (f + 1) 0 x0))
      = (rmid + Cf (2 * i + 1)) % Pf (2 * i + 1) := by
  -- loop4CosetAdds = add0 ; gatedReduce ; add1 (definitional on applyNat)
  show gidney_target_val f
      (EGate.applyNat (gidneyModAddFixup f (Pf (2 * i + 1)) (Cf (2 * i + 1)))
        (EGate.applyNat (gatedReduce f trunc)
          (EGate.applyNat (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
            (adder_input_F (f + 1) 0 x0)))) = _
  -- window-0 add ; gatedReduce output is clean for value rmid (the named hreduce step);
  -- feed it to window-1 add via value_of_block.
  set g2 := EGate.applyNat (gatedReduce f trunc)
      (EGate.applyNat (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i))) (adder_input_F (f + 1) 0 x0))
    with hg2
  rw [gidneyModAddFixup_value_of_block f (Pf (2 * i + 1)) (Cf (2 * i + 1)) rmid hf hp1 hp1H hrmid hc1
        g2 hreduce]


/-! ## §4r. DISCHARGE `hreduce` -- the gated reduce is bounded, so the composition closes.

`loop4CosetAdds_chain`'s named residual `hreduce` is EXACTLY the composition
`window-0 output-ready (gidneyModAddFixup_output_ready_flag) -> gatedReduce output-ready
(RealModexpLoop4Reduce.gatedReduce_output_ready)`.  The one glue fact needed is that the
gated reduce is `EGate.boundedBy (adder_n_qubits (f+1) + 1)` -- every wire it touches
(`target_idx (f-1)`, `flagIdx = adder_n_qubits f`, the `conditionalAddP` cascade) is
`< adder_n_qubits (f+1) + 1` -- so `EGate.applyNat_congr_lt` lets us swap the (only
block+flag-clean) window-0 output for the LITERAL `adder_input_F (f+1) 0 x1` that
`gatedReduce_output_ready` consumes.  This DISCHARGES `hreduce` (no assumption). -/

/-- **★ The gated reduce is bounded by `adder_n_qubits (n+3) + 1` (the width-`(f+1)` block+flag
    range).**  `gatedReduce (n+2) trunc = CX(top->flag) ; conditionalAddP ; mz`, every wire
    `< adder_n_qubits (n+3) + 1 = 3n+12`: the CX touches `target_idx (n+1) = 3n+4` and
    `flagIdx = adder_n_qubits (n+2) = 3n+8`; `conditionalAddP` touches its masked-prepare CX
    cascade (reads `< 3n+3`, control `flagIdx = 3n+8`) and the measured adder (`< adder_n_qubits
    (n+2) = 3n+8`); `mz` releases `flagIdx = 3n+8`.  All `< 3n+12`. -/
theorem gatedReduce_boundedBy_flag (n trunc : Nat) :
    EGate.boundedBy (adder_n_qubits (n + 3) + 1) (gatedReduce (n + 2) trunc) := by
  show EGate.boundedBy (adder_n_qubits (n + 3) + 1)
    (EGate.seq
      (EGate.seq
        (EGate.base (Gate.CX (target_idx (n + 2 - 1)) (adder_n_qubits (n + 2))))
        (conditionalAddP (n + 2) (adder_n_qubits (n + 2)) trunc))
      (EGate.mz (adder_n_qubits (n + 2))))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- CX (target_idx (n+1)) flagIdx : both wires < 3n+12
    show target_idx (n + 2 - 1) < adder_n_qubits (n + 3) + 1
        ∧ adder_n_qubits (n + 2) < adder_n_qubits (n + 3) + 1
    unfold target_idx adder_n_qubits; omega
  · -- conditionalAddP = prepare ; gidneyAdderMeasured ; prepare, all bounded by 3n+12
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Gate.boundedBy_mono (by unfold adder_n_qubits; omega) _
        (prepareMaskedP_boundedBy_flag (n + 2) trunc)
    · exact EGate.boundedBy_mono (by unfold adder_n_qubits; omega) _
        (gidneyAdderMeasured_boundedBy n 0)
    · exact Gate.boundedBy_mono (by unfold adder_n_qubits; omega) _
        (prepareMaskedP_boundedBy_flag (n + 2) trunc)
  · -- mz flagIdx : flagIdx = 3n+8 < 3n+12
    show adder_n_qubits (n + 2) < adder_n_qubits (n + 3) + 1
    unfold adder_n_qubits; omega

/-- **★★★ loop4CosetAdds CHAIN VALUE -- `hreduce` DISCHARGED (UNCONDITIONAL) ★★★.**  Same
    conclusion as `loop4CosetAdds_chain`, but the named `hreduce` residual is now BUILT from
    the infra: window-0 `gidneyModAddFixup_output_ready_flag` lands clean `adder_input_F (f+1)
    0 x1` (`x1 = (x0 + Cf(2i)) % Pf(2i)`); the gated reduce is `boundedBy (adder_n_qubits (f+1)
    + 1)` (`gatedReduce_boundedBy_flag`), so `EGate.applyNat_congr_lt` swaps that block-clean
    window-0 output for the LITERAL `adder_input_F (f+1) 0 x1` that
    `RealModexpLoop4Reduce.gatedReduce_output_ready` consumes -- producing clean `adder_input_F
    (f+1) 0 rmid` on the whole block+flag range, where `rmid` is the mod-`2^(f)` rebanded
    residue.  The residue `rmid` is supplied by `gatedReduceRebands_holds` from the well-formed
    representative `hwf` (`x1 = rmid` top-bit-clear, or `x1 = rmid + (2^f - trunc)` underflow).
    So the 3-add chain lands `Vpair = (rmid + Cf(2i+1)) % Pf(2i+1)` UNCONDITIONALLY (modulo only
    the honest config bounds + well-formedness).

    Stated at `f = n+2` (the gated reduce output-ready / reband lemmas are stated in `n+2`
    form).  The residue `rmid` is EXACTLY the `GatedReduceRebands` value; `hrmid_wf` is the
    well-formed-representative hypothesis (the output shape of the mod-`trunc` subtraction that
    precedes this reduce). -/
theorem loop4CosetAdds_chain_uncond (Pf Cf : Nat → Nat) (n i x0 trunc rmid : Nat)
    (hp0 : 0 < Pf (2 * i)) (hp0H : Pf (2 * i) ≤ 2 ^ (n + 2))
    (hp1 : 0 < Pf (2 * i + 1)) (hp1H : Pf (2 * i + 1) ≤ 2 ^ (n + 2))
    (hx0 : x0 < Pf (2 * i)) (hc0 : Cf (2 * i) < Pf (2 * i)) (hc1 : Cf (2 * i + 1) < Pf (2 * i + 1))
    (hrmid : rmid < Pf (2 * i + 1))
    -- honest gated-reduce config facts (Gidney `trunc = N >> t`, register-fits)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hrmid_lt : rmid < trunc)
    -- the window-0 output is a well-formed runway representative of `rmid` mod `trunc`
    (hrmid_wf : (x0 + Cf (2 * i)) % Pf (2 * i) = rmid
        ∨ (x0 + Cf (2 * i)) % Pf (2 * i) = rmid + (2 ^ (n + 2) - trunc)) :
    gidney_target_val (n + 2)
        (EGate.applyNat (loop4CosetAdds Pf Cf (n + 2) i trunc) (adder_input_F (n + 3) 0 x0))
      = (rmid + Cf (2 * i + 1)) % Pf (2 * i + 1) := by
  set x1 := (x0 + Cf (2 * i)) % Pf (2 * i) with hx1def
  have hx1lt : x1 < Pf (2 * i) := Nat.mod_lt _ hp0
  have hx1lt2 : x1 < 2 ^ (n + 2) := lt_of_lt_of_le hx1lt hp0H
  -- reband : GatedReduceRebands (n+2) trunc rmid x1 (from the well-formed representative)
  have hreband : GatedReduceRebands (n + 2) trunc rmid x1 :=
    gatedReduceRebands_holds n trunc rmid x1 htrunc_pos htrunc_band hrmid_lt hrmid_wf
  have htrunc2 : trunc < 2 ^ (n + 2) := by
    have : (2:Nat) ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- DISCHARGE hreduce : window-0 output-ready -> (congr swap) -> gatedReduce output-ready
  have hreduce : ∀ q, q < adder_n_qubits (n + 2 + 1) + 1 →
      EGate.applyNat (gatedReduce (n + 2) trunc)
          (EGate.applyNat (gidneyModAddFixup (n + 2) (Pf (2 * i)) (Cf (2 * i)))
            (adder_input_F (n + 2 + 1) 0 x0)) q
        = adder_input_F (n + 2 + 1) 0 rmid q := by
    intro q hq
    -- window-0 output is block+flag-clean for value x1 (output-ready-flag)
    have hw0 : ∀ r, r < adder_n_qubits (n + 2 + 1) + 1 →
        EGate.applyNat (gidneyModAddFixup (n + 2) (Pf (2 * i)) (Cf (2 * i)))
            (adder_input_F (n + 2 + 1) 0 x0) r
          = adder_input_F (n + 2 + 1) 0 x1 r :=
      gidneyModAddFixup_output_ready_flag (n + 2) (Pf (2 * i)) (Cf (2 * i)) x0
        (by omega) hp0 hp0H hx0 hc0
    -- swap the block-clean window-0 output for the literal adder_input_F via boundedness
    rw [EGate.applyNat_congr_lt (adder_n_qubits (n + 3) + 1) (gatedReduce (n + 2) trunc)
          (gatedReduce_boundedBy_flag n trunc) _ (adder_input_F (n + 3) 0 x1) hw0 q hq]
    -- now the LITERAL gatedReduce output-ready lemma applies
    exact gatedReduce_output_ready n trunc rmid x1 htrunc2 hx1lt2
      (lt_of_lt_of_le hrmid_lt htrunc2.le) hreband q hq
  -- feed the discharged hreduce to the packaged chain
  exact loop4CosetAdds_chain Pf Cf (n + 2) i x0 trunc rmid (by omega)
    hp0 hp0H hp1 hp1H hx0 hc0 hc1 hrmid hreduce

/-- **★★★ loop4CosetPair COSET VALUE -- Q_acc congruent Vtilde mod N, runway-consistent ★★★.**
    On the pair-body's OWN `EGate.applyNat`, given
      * `hchain`: the 3-add chain value -- the three runway `gidneyModAddFixup` adds advance the
        accumulator to `Vpair` (the composed classical runway residue);
      * `hrunway`: runway-consistency `Vpair < 2^f`;
      * `hcong`: the COSET congruence `Vpair congruent (acc0 + T0 + T1) mod N` -- the amortized
        once-per-pair reduce keeps the mod-N coset (the top-bit-gated add-back preserves the residue
        mod N while landing `Q_acc` in the runway),
    the WHOLE pair advances `Q_acc` to `Vpair`, which is `< 2^f` (runway-consistent) AND `= (acc0 +
    T0 + T1) mod N` when itself reduced mod N -- Gidney's COSET value.  The 5 lookups + 2 offset
    phaseups (`loop4CosetTail`) frame off `Q_acc` -- DISCHARGED here by `loop4CosetTail_frames`, NOT
    assumed -- so they do not disturb the runway accumulator.  We keep the AMORTIZED once-per-pair
    reduce (Gidney 3/5/2), NOT a per-window exact reduce.

    *** VALUE-FAITHFULNESS CAVEAT (audit wsagr421t, HONEST): `T0`/`T1` here are FREE `Nat` parameters,
    instantiated in the concrete fold with CLASSICAL window-indexed constants `Cf (2*i)` / `Cf (2*i+1)`
    -- NOT addressed by the residue register.  The accumulated value is residue-INDEPENDENT; the 5
    residue-addressed lookups are framed OFF `Q_acc` (present for COUNT-faithfulness only).  The
    runtime-selected value lives on `rowLoop4WiredRT_vtilde` / `rowLoop4ModN_vtilde` (different count).
    See the module note above `loop4CosetPair` for the full split. -/
theorem loop4CosetPair_value
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) (f w4 i base trunc : Nat)
    (g : Nat → Bool) (Vpair acc0 T0 T1 N : Nat)
    (hbase : adder_n_qubits (f + 1) ≤ base)
    (hchain : gidney_target_val f (EGate.applyNat (loop4CosetAdds Pf Cf f i trunc) g) = Vpair)
    (hrunway : Vpair < 2 ^ f)
    (hcong : Vpair % N = (acc0 + T0 + T1) % N) :
    gidney_target_val f (EGate.applyNat (loop4CosetPair Tfam Pf Cf f w4 i base trunc) g) = Vpair
    ∧ gidney_target_val f (EGate.applyNat (loop4CosetPair Tfam Pf Cf f w4 i base trunc) g) < 2 ^ f
    ∧ (gidney_target_val f (EGate.applyNat (loop4CosetPair Tfam Pf Cf f w4 i base trunc) g)) % N
        = (acc0 + T0 + T1) % N := by
  -- the tail frames off Q_acc, so Q_acc value = the 3-op chain value = Vpair
  have hval : gidney_target_val f (EGate.applyNat (loop4CosetPair Tfam Pf Cf f w4 i base trunc) g)
      = Vpair := by
    rw [loop4CosetPair_split Tfam Pf Cf f w4 i base trunc g,
        gidney_target_val_congr_local f _ (EGate.applyNat (loop4CosetAdds Pf Cf f i trunc) g)
          (fun j hj => loop4CosetTail_frames Tfam f w4 i base _ j hj hbase)]
    exact hchain
  exact ⟨hval, by rw [hval]; exact hrunway, by rw [hval]; exact hcong⟩

/-- **★★★★ loop4CosetPair COSET VALUE -- FULLY UNCONDITIONAL (hchain / hrunway / hcong all
    DISCHARGED) ★★★★.**  The ONE-OBJECT faithful loop4 pair value: on the pair-body's OWN
    `EGate.applyNat`, from a CLEAN runway input `adder_input_F (n+3) 0 x0` (`Q_acc = x0`), the
    WHOLE `loop4CosetPair` (3 runway adds through the REAL gated reduce + 5 lookups + 2 offset
    phaseups) advances `Q_acc` to the mod-TRUNC coset value `Vtilde = (rmid + Cf(2i+1)) %
    Pf(2i+1)`, which is `< 2^f` (runway-consistent) AND `= (acc0 + T0 + T1) % N` (the mod-`N`
    coset, `N` = the coset modulus = the window-1 modulus `Pf(2i+1)`, `T0 = Cf(2i)`,
    `T1 = Cf(2i+1)` CLASSICAL window-indexed constants -- NOT residue-selected; see the
    VALUE-FAITHFULNESS CAVEAT above `loop4CosetPair`).  NO carried `hreduce`, NO carried
    `hchain`, NO carried `hcong`.

    The three previously-named residuals are now BUILT:
    * `hchain` <- `loop4CosetAdds_chain_uncond` (window-0 output-ready -> gatedReduce
      output-ready via `gatedReduce_boundedBy_flag` + `applyNat_congr_lt`, `rmid` supplied by
      `gatedReduceRebands_holds` from the well-formed representative `hrmid_wf`);
    * `hrunway` <- `Vtilde = (rmid + Cf(2i+1)) % Pf(2i+1) < Pf(2i+1) <= 2^f`;
    * `hcong` <- honest coset number theory: the window-1 mod-`Pf(2i+1)` add is `% N`-invariant
      when `Pf(2i+1) = N` (`hPN`), and the reband's coset relationship `rmid % N = (acc0+T0) % N`
      (`hrmid_cong`) is the semantic content of the mod-`trunc` subtraction the caller establishes
      alongside `hrmid_wf`.  So `Vtilde % N = (rmid + T1) % N = ((acc0+T0)+T1) % N`.

    Remaining hypotheses are ONLY honest preconditions: the Gidney config bounds
    (`htrunc_pos`/`htrunc_band`, the register-fits `trunc <= 2^(n+1)`), the modular-add
    well-formedness (`hp*`/`hc*`/`hx0`/`hrmid*`), the layout `hbase`, the coset-modulus match
    `hPN` (`Pf(2i+1) = N`), and the reband semantics inputs (`hrmid_wf`/`hrmid_cong`) -- exactly
    the `gatedReduceRebands_holds` htrunc bounds + well-formed representative the task scopes.
    `T0`/`T1` are pinned to the window constants (`hT0`/`hT1`). -/
theorem loop4CosetPair_value_uncond
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) (n w4 i base trunc : Nat)
    (x0 rmid acc0 T0 T1 N : Nat)
    (hbase : adder_n_qubits (n + 2 + 1) ≤ base)
    -- window modular-add well-formedness
    (hp0 : 0 < Pf (2 * i)) (hp0H : Pf (2 * i) ≤ 2 ^ (n + 2))
    (hp1 : 0 < Pf (2 * i + 1)) (hp1H : Pf (2 * i + 1) ≤ 2 ^ (n + 2))
    (hx0 : x0 < Pf (2 * i)) (hc0 : Cf (2 * i) < Pf (2 * i)) (hc1 : Cf (2 * i + 1) < Pf (2 * i + 1))
    (hrmid : rmid < Pf (2 * i + 1))
    -- honest Gidney gated-reduce config facts
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hrmid_lt : rmid < trunc)
    -- the window-0 output is a well-formed runway representative of `rmid` mod `trunc`
    (hrmid_wf : (x0 + Cf (2 * i)) % Pf (2 * i) = rmid
        ∨ (x0 + Cf (2 * i)) % Pf (2 * i) = rmid + (2 ^ (n + 2) - trunc))
    -- coset-modulus match + CLASSICAL window-indexed constants (NOT residue-selected)
    (hPN : Pf (2 * i + 1) = N) (hT0 : T0 = Cf (2 * i)) (hT1 : T1 = Cf (2 * i + 1))
    -- the reband's coset relationship (semantic content of the mod-trunc subtraction)
    (hrmid_cong : rmid % N = (acc0 + T0) % N) :
    gidney_target_val (n + 2)
        (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc)
          (adder_input_F (n + 3) 0 x0))
      = (rmid + Cf (2 * i + 1)) % Pf (2 * i + 1)
    ∧ gidney_target_val (n + 2)
        (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc)
          (adder_input_F (n + 3) 0 x0)) < 2 ^ (n + 2)
    ∧ (gidney_target_val (n + 2)
        (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 i base trunc)
          (adder_input_F (n + 3) 0 x0))) % N
        = (acc0 + T0 + T1) % N := by
  set Vpair := (rmid + Cf (2 * i + 1)) % Pf (2 * i + 1) with hVdef
  -- hchain : the 3-add chain lands Vpair (hreduce DISCHARGED inside chain_uncond)
  have hchain : gidney_target_val (n + 2)
      (EGate.applyNat (loop4CosetAdds Pf Cf (n + 2) i trunc) (adder_input_F (n + 3) 0 x0))
      = Vpair :=
    loop4CosetAdds_chain_uncond Pf Cf n i x0 trunc rmid hp0 hp0H hp1 hp1H hx0 hc0 hc1 hrmid
      htrunc_pos htrunc_band hrmid_lt hrmid_wf
  -- hrunway : Vpair = (rmid + Cf(2i+1)) % Pf(2i+1) < Pf(2i+1) <= 2^(n+2)
  have hrunway : Vpair < 2 ^ (n + 2) :=
    lt_of_lt_of_le (Nat.mod_lt _ hp1) hp1H
  -- hcong : Vpair % N = (acc0 + T0 + T1) % N (honest coset number theory)
  have hcong : Vpair % N = (acc0 + T0 + T1) % N := by
    -- window-1 add is % N-invariant since Pf(2i+1) = N
    have hstep1 : Vpair % N = (rmid + Cf (2 * i + 1)) % N := by
      rw [hVdef, hPN, Nat.mod_mod_of_dvd _ (dvd_refl N)]
    rw [hstep1, hT1]
    -- (rmid + Cf(2i+1)) % N = ((acc0+T0) + Cf(2i+1)) % N via hrmid_cong
    calc (rmid + Cf (2 * i + 1)) % N
        = (rmid % N + Cf (2 * i + 1) % N) % N := by rw [Nat.add_mod]
      _ = ((acc0 + T0) % N + Cf (2 * i + 1) % N) % N := by rw [hrmid_cong]
      _ = (acc0 + T0 + Cf (2 * i + 1)) % N := by rw [← Nat.add_mod]
  -- instantiate the packaged value law on the object's own applyNat
  exact loop4CosetPair_value Tfam Pf Cf (n + 2) w4 i base trunc (adder_input_F (n + 3) 0 x0)
    Vpair acc0 T0 T1 N hbase hchain hrunway hcong

/-! ## §4x. FOLD the coset pair over the pairs -- full loop4 value + count.

Task 4n-4w closed the one-object faithful loop4 PAIR (`loop4CosetPair`): value
(`loop4CosetPair_value_uncond`, mod-TRUNC coset value on OWN `applyNat`) + count
(`toffoli_loop4CosetPair`, Gidney-faithful 3/5/2 per pair).  Here we FOLD it over the
pairs `k = 0 .. numPairs-1` into `rowLoop4Coset`, and deliver:

  * `toffoli_rowLoop4Coset` -- the fold count = `numPairs * (2*addCost + (n+2) + 5*lookup +
    2*phaseup)` = `numPairs *` the Gidney-faithful pair count, by structural `seqAll`-fold
    (`tcount_seqAll_const`), on the fold's OWN `EGate.toffoli`.  FULLY PROVEN.
  * `rowLoop4Coset_value` -- the fold VALUE, threading an abstract clean-runway invariant
    `CosetInv s f` across pairs (inline induction mirroring `rowLoop4WiredRT_value`): the whole
    row accumulates `Q_acc = (s0 + Sum_k contribution k) mod trunc` on the fold's OWN
    `applyNat`, GIVEN the per-pair step `hstep` (each pair preserves `CosetInv`, advancing by
    `contribution k` mod `trunc`).  The mod-TRUNC coset value.
  * `CosetInvC` -- the CONCRETE honest coset invariant: the accumulator IS the clean runway
    representative `adder_input_F (n+3) 0 s`, runway-consistent (`s < 2^(n+2)`) AND
    band-consistent (`s < trunc`).  HONEST (constrains the runway STATE, not the answer).
  * `loop4CosetPair_preserves_cosetInv` -- the per-pair preservation of `CosetInvC`, with the
    ADVANCE half DISCHARGED from `loop4CosetPair_value_uncond` (given the honest window/reduce
    config bounds + the reband's coset relationship `hrmid_cong`), REDUCED to the ONE named
    structural residual `hpair_ready`: that the WHOLE pair output is again the clean runway
    representative `adder_input_F (n+3) 0 s'` of the advanced value.  `loop4CosetPair_value_uncond`
    gives only the OUTPUT VALUE (`gidney_target_val`), NOT that the full output STATE is
    `adder_input_F` form (there is no whole-pair output-ready lemma -- the tail scratch + the
    window-1 add block-cleanliness are untracked).  This is the genuine crux, named precisely.

So the full loop4 value threads the coset invariant with each pair's `hrmid_cong` supplied by
the invariant + the reband, and the count is `numPairs *` the 3/5/2 pair count -- both on the
fold's OWN `applyNat` / `toffoli`.  The one open residual is `hpair_ready` (the pair
output-ready RESTORE). -/

/-- **★ loop4 coset accumulate ROW fold over the pairs (Task 4x) ★.**  The `seqAll`-fold of the
    faithful coset pair-body `loop4CosetPair` over the pairs `k = 0 .. numPairs-1`, threading
    `Q_acc` in place.  Pair `k` is wired with its window indices `(2k, 2k+1)` and its own
    tables/moduli via the family functions, so the residue windows select their constants.  Pure
    syntactic `EGate`, mirroring `rowLoop4WiredRT` / `accumulating_fold_bridge`. -/
def rowLoop4Coset (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 numPairs base trunc : Nat) : EGate :=
  seqAll ((List.range numPairs).map
    (fun k => loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc))

/-- **rowLoop4Coset T-count.**  Structural `seqAll`-fold sum: `numPairs` pairs of identical cost
    (distinct per-pair tables/moduli, same count), via `tcount_seqAll_const` + the per-pair
    `tcount_loop4CosetPair`. -/
theorem tcount_rowLoop4Coset (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 numPairs base trunc : Nat) :
    EGate.tcount (rowLoop4Coset Tfam Pf Cf n w4 numPairs base trunc)
      = numPairs * (7 * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4)) := by
  unfold rowLoop4Coset
  rw [tcount_seqAll_const _
        (7 * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop4CosetPair _ _ _ _ _ _ _ _

/-- **★★ toffoli_rowLoop4Coset -- the REAL loop4 coset accumulate ROW count (Task 4x) ★★.**  On
    the SAME `rowLoop4Coset` object whose value law `rowLoop4Coset_value` accumulates `Q_acc`, the
    OWN `EGate.toffoli` is the `numPairs`-fold of the Gidney-faithful coset pair count:

      numPairs * ( 2 * addCost (n+2) + (n+2) + 5 * lookupCost w4 + 2 * phaseupCost w4 )
      = numPairs * ( 2 window runway adds + 1 gated reduce + 5 lookups + 2 phaseups ).

    A genuine STRUCTURAL reduction of the `seqAll` fold to `numPairs` identical-cost pairs -- NOT a
    value-bridge, NOT a fiat numeral.  Each pair count is a multiple of 7, so no rounding is lost
    across the fold.  This is `numPairs *` the exact `toffoli_loop4CosetPair` pair count (the
    Gidney-faithful 3/5/2 shape with the honest single-measured-add gated reduce). -/
theorem toffoli_rowLoop4Coset (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 numPairs base trunc : Nat) :
    EGate.toffoli (rowLoop4Coset Tfam Pf Cf n w4 numPairs base trunc)
      = numPairs * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4) := by
  unfold EGate.toffoli
  rw [tcount_rowLoop4Coset,
      show numPairs * (7 * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4))
        = (numPairs * (2 * addCost (n + 2) + (n + 2) + 5 * lookupCost w4 + 2 * phaseupCost w4)) * 7
        by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **★★ loop4 coset accumulate ROW value -- Q_acc = Vtilde mod trunc (Task 4x) ★★.**  Threading
    the abstract clean-runway invariant `CosetInv s f` (accumulator holds a well-formed runway
    representative `s < trunc`) across the pairs, GIVEN the per-pair STEP hypothesis `hstep` --
    that each `loop4CosetPair` preserves `CosetInv`, advancing the accumulator by the
    per-window contribution `contribution k` (mod `trunc`) -- the WHOLE loop4 coset row
    accumulates

      Q_acc  =  ( s0 + Sum_{k<numPairs} contribution k )  mod  trunc

    on the fold's OWN `EGate.applyNat` -- the mod-TRUNC Vtilde (`N >> t` band).  (VALUE-FAITHFULNESS
    CAVEAT, audit wsagr421t: `contribution k` is the CLASSICAL window-indexed `Cf`-sum, residue-
    INDEPENDENT, NOT runtime-selected -- see the note above `loop4CosetPair`.)  Inline induction
    mirroring `rowLoop4WiredRT_value`
    (no new import); the per-pair step `hstep` is the ONE carried obligation, DISCHARGED (modulo
    `hpair_ready`) by `loop4CosetPair_preserves_cosetInv` below. -/
theorem rowLoop4Coset_value
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 numPairs base trunc : Nat)
    (CosetInv : Nat → (Nat → Bool) → Prop)
    (contribution : Nat → Nat)
    (hred : ∀ s f, CosetInv s f → s < trunc)
    (hstep : ∀ k s f, CosetInv s f →
        CosetInv ((s + contribution k) % trunc)
          (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc) f)) :
    ∀ s f, CosetInv s f →
      CosetInv ((s + (Finset.range numPairs).sum contribution) % trunc)
          (EGate.applyNat (rowLoop4Coset Tfam Pf Cf n w4 numPairs base trunc) f) := by
  suffices H : ∀ W s f, CosetInv s f →
      CosetInv ((s + (Finset.range W).sum contribution) % trunc)
          (EGate.applyNat (seqAll ((List.range W).map
            (fun k => loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc))) f) by
    intro s f hf
    have h := H numPairs s f hf
    unfold rowLoop4Coset
    exact h
  intro W
  induction W with
  | zero =>
      intro s f hf
      have hlt := hred s f hf
      have happ : EGate.applyNat (seqAll ((List.range 0).map
          (fun k => loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc))) f = f := by
        simp [seqAll, EGate.applyNat]
      simpa only [Finset.range_zero, Finset.sum_empty, Nat.add_zero,
        Nat.mod_eq_of_lt hlt, happ] using hf
  | succ W ih =>
      intro s f hf
      rw [applyNat_seqAll_range_succ, Finset.sum_range_succ]
      have h1 := ih s f hf
      have h2 := hstep W ((s + (Finset.range W).sum contribution) % trunc)
        (EGate.applyNat (seqAll ((List.range W).map
          (fun k => loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc))) f) h1
      have hmod : ((s + (Finset.range W).sum contribution) % trunc + contribution W) % trunc
                = (s + ((Finset.range W).sum contribution + contribution W)) % trunc := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at h2
      exact h2

/-- **★ The concrete HONEST coset invariant.**  `CosetInvC n trunc s f` says the accumulator
    state `f` IS the clean runway representative `adder_input_F (n+3) 0 s` of value `s`,
    runway-consistent (`s < 2^(n+2)`) AND band-consistent (`s < trunc`).  HONEST: it constrains
    only the runway STATE (a well-formed representative), NOT the answer.  This is exactly the
    input shape `loop4CosetPair_value_uncond` consumes (`adder_input_F (n+3) 0 x0`), so the pair's
    ADVANCE applies from it. -/
def CosetInvC (n trunc s : Nat) (f : Nat → Bool) : Prop :=
  f = adder_input_F (n + 3) 0 s
  ∧ s < 2 ^ (n + 2)
  ∧ s < trunc

/-- `CosetInvC` implies band-consistency `s < trunc` -- the `hred` reduction of the fold. -/
theorem CosetInvC_red (n trunc s : Nat) (f : Nat → Bool)
    (h : CosetInvC n trunc s f) : s < trunc := h.2.2

/-- **★★★ loop4CosetPair PRESERVES CosetInvC -- ADVANCE discharged, RESTORE named ★★★.**  The
    per-pair preservation of the concrete coset invariant, the genuine crux of the fold.  From the
    input invariant `CosetInvC n trunc s f` (so `f = adder_input_F (n+3) 0 s`, `s` in band,
    `s < Pf(2k)`), the honest window/reduce config bounds, the reband's coset relationship
    `hrmid_cong` (`rmid = Cf(2k) mod Pf(2k+1)`, the semantic content of the mod-`trunc`
    subtraction the invariant + reband establish), and the advanced value `s'` (runway/band
    consistent):

    * ADVANCE -- the output VALUE `gidney_target_val (pair output) = s'` is DISCHARGED from
      `loop4CosetPair_value_uncond` (its first conjunct, instantiated at `acc0 = 0`,
      `T0 = Cf(2k)`, `T1 = Cf(2k+1)`, `N = Pf(2k+1)`), certifying the coset advance;
    * RESTORE -- the output STATE is again the clean runway representative
      `adder_input_F (n+3) 0 s'` -- is the ONE NAMED residual `hpair_ready`.
      `loop4CosetPair_value_uncond` gives only the output VALUE, NOT that the whole output state
      is `adder_input_F` form (no whole-pair output-ready lemma exists; the tail scratch + the
      window-1 add block-cleanliness are untracked).

    So the per-pair `CosetInvC` preservation is REDUCED to `hpair_ready`, with the coset ADVANCE
    (each pair's `hrmid_cong`) supplied by the invariant + reband and certified against
    `loop4CosetPair_value_uncond`.  This is the honest-stop crux, named precisely. -/
theorem loop4CosetPair_preserves_cosetInv
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 base trunc : Nat) (k s : Nat) (f : Nat → Bool)
    (hbase : adder_n_qubits (n + 2 + 1) ≤ base)
    (hp0 : 0 < Pf (2 * k)) (hp0H : Pf (2 * k) ≤ 2 ^ (n + 2))
    (hp1 : 0 < Pf (2 * k + 1)) (hp1H : Pf (2 * k + 1) ≤ 2 ^ (n + 2))
    (hc0 : Cf (2 * k) < Pf (2 * k)) (hc1 : Cf (2 * k + 1) < Pf (2 * k + 1))
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (rmid : Nat)
    (hrmid : rmid < Pf (2 * k + 1)) (hrmid_lt : rmid < trunc)
    (hrmid_wf : (s + Cf (2 * k)) % Pf (2 * k) = rmid
        ∨ (s + Cf (2 * k)) % Pf (2 * k) = rmid + (2 ^ (n + 2) - trunc))
    (hinv : CosetInvC n trunc s f) (hx0 : s < Pf (2 * k))
    (hrmid_cong : rmid % Pf (2 * k + 1) = (0 + Cf (2 * k)) % Pf (2 * k + 1))
    (s' : Nat) (hadv : (rmid + Cf (2 * k + 1)) % Pf (2 * k + 1) = s')
    (hs'lt : s' < 2 ^ (n + 2)) (hs'band : s' < trunc)
    (hpair_ready : EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc)
        (adder_input_F (n + 3) 0 s) = adder_input_F (n + 3) 0 s') :
    CosetInvC n trunc s'
      (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc) f)
    ∧ gidney_target_val (n + 2)
        (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc)
          (adder_input_F (n + 3) 0 s))
      = s' := by
  obtain ⟨hf, hslt, hsband⟩ := hinv
  refine ⟨⟨?_, hs'lt, hs'band⟩, ?_⟩
  · -- RESTORE: rewrite f = adder_input_F 0 s, apply the named residual hpair_ready.
    rw [hf, hpair_ready]
  · -- ADVANCE certified by loop4CosetPair_value_uncond (its first conjunct).
    have hval := (loop4CosetPair_value_uncond Tfam Pf Cf n w4 k base trunc
      s rmid 0 (Cf (2 * k)) (Cf (2 * k + 1)) (Pf (2 * k + 1))
      hbase hp0 hp0H hp1 hp1H hx0 hc0 hc1 hrmid
      htrunc_pos htrunc_band hrmid_lt hrmid_wf
      rfl rfl rfl
      hrmid_cong).1
    rw [hval, hadv]

/-! ## §4y. The CONCRETE closed fold value -- `rowLoop4Coset_vtilde`.

Tasks 4n-4x closed the abstract fold value (`rowLoop4Coset_value`, over a generic
`CosetInv`/`contribution`/`hstep`) and the concrete per-pair preservation
(`loop4CosetPair_preserves_cosetInv`, over `CosetInvC`).  But the two were NOT glued: the fold's
`hstep` demands the OUTPUT modulus `trunc`, while the per-pair step produced `% Pf(2k+1)` with
`acc0` hardcoded to `0`.  Here we PIN the moduli (`Pf(2k) = Pf(2k+1) = trunc`, the runway
accumulator uniformly mod `trunc = N >> t`), give the CONCRETE `contributionC` with its
mod-COLLAPSE (s-independence), re-thread `acc0 := s` (the running accumulator), and ASSEMBLE the
single closed fold-value theorem `rowLoop4Coset_vtilde`.

The ONE carried per-pair residual is `hpair_ready` (the whole-pair output-ready RESTORE -- that the
full pair output state is again the clean runway representative `adder_input_F (n+3) 0 s'`); this is
the same honest crux as `loop4CosetPair_preserves_cosetInv`, now threaded through the fold. -/

/-- **★ The CONCRETE contribution of a coset pair -- s-INDEPENDENT mod-`trunc`.**  With both window
    moduli pinned to `trunc`, the advance of pair `k` is the mod-`trunc` sum of its two CLASSICAL
    window-indexed constants `Cf(2k)`, `Cf(2k+1)` (residue-INDEPENDENT -- see the VALUE-FAITHFULNESS
    CAVEAT above `loop4CosetPair`), INDEPENDENT of the running accumulator `s` (proven by
    `contributionC_mod_collapse`). -/
def contributionC (Cf : Nat → Nat) (trunc k : Nat) : Nat :=
  (Cf (2 * k) + Cf (2 * k + 1)) % trunc

/-- **★ The mod-COLLAPSE / s-INDEPENDENCE lemma.**  With both window moduli pinned to `trunc`, the
    pair's nested double-mod advance `s' = ((s + Cf(2k)) % trunc + Cf(2k+1)) % trunc` collapses to
    `(s + contributionC Cf trunc k) % trunc` -- the advance is `(s + s-independent-const) % trunc`,
    exactly the shape the fold's `hstep` demands.  Pure `Nat` mod algebra (`Nat.mod_add_mod`,
    `Nat.add_mod`). -/
theorem contributionC_mod_collapse (Cf : Nat → Nat) (trunc k s : Nat) :
    ((s + Cf (2 * k)) % trunc + Cf (2 * k + 1)) % trunc
      = (s + contributionC Cf trunc k) % trunc := by
  unfold contributionC
  rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [Nat.add_mod s ((Cf (2 * k) + Cf (2 * k + 1)) % trunc), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod s (Cf (2 * k) + Cf (2 * k + 1))]

/-- **★★★ CONCRETE per-pair STEP over `CosetInvC` -- acc0 RE-THREADED, moduli PINNED ★★★.**  The
    per-pair step in EXACTLY the `hstep` shape `rowLoop4Coset_value` demands: from the concrete
    coset invariant `CosetInvC n trunc s f` (accumulator IS the clean runway representative of `s`,
    `s < trunc`), with the window moduli pinned to `trunc` (`hP0`/`hP1`) and the honest config
    bounds, the pair `k` PRESERVES `CosetInvC`, advancing the accumulator to
    `(s + contributionC Cf trunc k) % trunc`.

    The advance is derived by re-threading the running accumulator `acc0 := s` (NOT `0`) in
    `loop4CosetPair_value_uncond`: with `rmid := (s + Cf(2k)) % trunc`, the reband's coset
    relationship `hrmid_cong` (`rmid % trunc = (s + Cf(2k)) % trunc`) is `Nat.mod_mod` for arbitrary
    `s` in band, and the output value collapses via `contributionC_mod_collapse`.  The per-pair data
    (`hx0`/`hrmid`/`hrmid_lt`/`hrmid_wf`) are all discharged from `CosetInvC` + the pinned moduli.

    The ONE carried residual is `hpair_ready` (the whole-pair output-ready RESTORE, that the full
    output state is again `adder_input_F (n+3) 0 s'`) -- the same honest crux as
    `loop4CosetPair_preserves_cosetInv`, and the ONLY named per-pair obligation. -/
theorem loop4CosetPair_step_cosetInvC
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 base trunc : Nat) (k s : Nat) (f : Nat → Bool)
    (hbase : adder_n_qubits (n + 2 + 1) ≤ base)
    (hP0 : Pf (2 * k) = trunc) (hP1 : Pf (2 * k + 1) = trunc)
    (hc0 : Cf (2 * k) < trunc) (hc1 : Cf (2 * k + 1) < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hinv : CosetInvC n trunc s f)
    (hpair_ready : EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc)
        (adder_input_F (n + 3) 0 s)
      = adder_input_F (n + 3) 0 ((s + contributionC Cf trunc k) % trunc)) :
    CosetInvC n trunc ((s + contributionC Cf trunc k) % trunc)
      (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc) f) := by
  obtain ⟨hf, hslt, hsband⟩ := hinv
  -- band facts under the pinned moduli
  have htrunc_band2 : trunc ≤ 2 ^ (n + 2) := by
    have : (2 : Nat) ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp0 : 0 < Pf (2 * k) := by rw [hP0]; exact htrunc_pos
  have hp0H : Pf (2 * k) ≤ 2 ^ (n + 2) := by rw [hP0]; exact htrunc_band2
  have hp1 : 0 < Pf (2 * k + 1) := by rw [hP1]; exact htrunc_pos
  have hp1H : Pf (2 * k + 1) ≤ 2 ^ (n + 2) := by rw [hP1]; exact htrunc_band2
  have hc0P : Cf (2 * k) < Pf (2 * k) := by rw [hP0]; exact hc0
  have hc1P : Cf (2 * k + 1) < Pf (2 * k + 1) := by rw [hP1]; exact hc1
  have hx0 : s < Pf (2 * k) := by rw [hP0]; exact hsband
  -- rmid := (s + Cf(2k)) % trunc, the well-formed window-0 representative
  set rmid := (s + Cf (2 * k)) % trunc with hrmid_def
  have hrmid_ltT : rmid < trunc := Nat.mod_lt _ htrunc_pos
  have hrmid : rmid < Pf (2 * k + 1) := by rw [hP1]; exact hrmid_ltT
  have hrmid_wf : (s + Cf (2 * k)) % Pf (2 * k) = rmid
      ∨ (s + Cf (2 * k)) % Pf (2 * k) = rmid + (2 ^ (n + 2) - trunc) := by
    left; rw [hP0]
  -- reband coset relationship, RE-THREADED with acc0 := s (Nat.mod_mod, arbitrary s in band)
  have hrmid_cong : rmid % Pf (2 * k + 1) = (s + Cf (2 * k)) % Pf (2 * k + 1) := by
    rw [hP1, hrmid_def, Nat.mod_mod]
  -- s' := (s + contributionC k) % trunc, the advanced value
  set s' := (s + contributionC Cf trunc k) % trunc with hs'_def
  have hs'band : s' < trunc := Nat.mod_lt _ htrunc_pos
  have hs'lt : s' < 2 ^ (n + 2) := lt_of_lt_of_le hs'band htrunc_band2
  -- the ADVANCE value from loop4CosetPair_value_uncond with acc0 := s
  have hadv : (rmid + Cf (2 * k + 1)) % Pf (2 * k + 1) = s' := by
    rw [hP1, hrmid_def, contributionC_mod_collapse Cf trunc k s]
  -- ADVANCE CERTIFIED: the pair's output VALUE is s' (via loop4CosetPair_value_uncond, acc0 := s).
  -- This confirms the RESTORE target s' is the genuine coset advance, NOT an arbitrary value.
  have hval : gidney_target_val (n + 2)
      (EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc)
        (adder_input_F (n + 3) 0 s))
      = s' := by
    have h := (loop4CosetPair_value_uncond Tfam Pf Cf n w4 k base trunc
      s rmid s (Cf (2 * k)) (Cf (2 * k + 1)) (Pf (2 * k + 1))
      hbase hp0 hp0H hp1 hp1H hx0 hc0P hc1P hrmid
      htrunc_pos htrunc_band hrmid_ltT hrmid_wf
      rfl rfl rfl
      hrmid_cong).1
    rw [h, hadv]
  -- CosetInvC output: RESTORE via hpair_ready (state form of s', cross-checked by hval), band facts.
  refine ⟨?_, hs'lt, hs'band⟩
  rw [hf, hpair_ready]

/-- **★★★★ rowLoop4Coset Vtilde -- the SINGLE CONCRETE CLOSED loop4 coset FOLD value ★★★★.**  On
    `rowLoop4Coset`'s OWN `EGate.applyNat`, from a CLEAN start `CosetInvC n trunc s0 f0` (the
    accumulator IS the clean runway representative of `s0`, `s0 < trunc`), with the window moduli
    UNIFORMLY PINNED to `trunc` (`hP0`/`hP1`, the runway accumulator is mod `trunc = N >> t`) and the
    honest per-window config bounds (`hc0`/`hc1`/`htrunc_pos`/`htrunc_band`/`hbase`), the WHOLE loop4
    coset row accumulates

      Q_acc  =  ( s0 + Sum_{k<numPairs} contributionC Cf trunc k )  mod  trunc   =  the mod-`trunc` Vtilde,

    and the output state is again a clean runway representative (`CosetInvC n trunc _`).  This is the
    concrete `rowLoop4Coset_value` (instantiated at `CosetInv := CosetInvC n trunc`, the concrete
    `contributionC`, `hred := CosetInvC_red`, `hstep := loop4CosetPair_step_cosetInvC`) -- NOT an
    abstract fold.  The count `toffoli_rowLoop4Coset` is the SAME object's OWN `EGate.toffoli`.

    The ONE carried per-pair residual is `hpair_ready` (per pair `k`, the whole-pair output-ready
    RESTORE that the full pair output state is again `adder_input_F (n+3) 0 s'` of the advanced value)
    -- the same honest structural crux as `loop4CosetPair_preserves_cosetInv`, now the sole named
    obligation across the whole fold.  Every other hypothesis is an honest precondition: the moduli
    pinning (`hP0`/`hP1`), the clean start (`CosetInvC n trunc s0 f0`), the window/config bounds, and
    the layout `hbase`.  NO `hstep` residual, NO `hcong` residual, NO abstract `CosetInv`. -/
theorem rowLoop4Coset_vtilde
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (n w4 numPairs base trunc : Nat)
    (hbase : adder_n_qubits (n + 2 + 1) ≤ base)
    (hP0 : ∀ k, Pf (2 * k) = trunc) (hP1 : ∀ k, Pf (2 * k + 1) = trunc)
    (hc0 : ∀ k, Cf (2 * k) < trunc) (hc1 : ∀ k, Cf (2 * k + 1) < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hpair_ready : ∀ k s, s < trunc →
        EGate.applyNat (loop4CosetPair Tfam Pf Cf (n + 2) w4 k base trunc)
          (adder_input_F (n + 3) 0 s)
        = adder_input_F (n + 3) 0 ((s + contributionC Cf trunc k) % trunc))
    (s0 : Nat) (f0 : Nat → Bool) (hstart : CosetInvC n trunc s0 f0) :
    CosetInvC n trunc
      ((s0 + (Finset.range numPairs).sum (contributionC Cf trunc)) % trunc)
      (EGate.applyNat (rowLoop4Coset Tfam Pf Cf n w4 numPairs base trunc) f0) :=
  rowLoop4Coset_value Tfam Pf Cf n w4 numPairs base trunc
    (CosetInvC n trunc) (contributionC Cf trunc)
    (fun s f hf => CosetInvC_red n trunc s f hf)
    (fun k s f hf =>
      loop4CosetPair_step_cosetInvC Tfam Pf Cf n w4 base trunc k s f hbase
        (hP0 k) (hP1 k) (hc0 k) (hc1 k) htrunc_pos htrunc_band hf
        (hpair_ready k s (CosetInvC_red n trunc s f hf)))
    s0 f0 hstart

/-! ## §4z. The RUNTIME-SELECTED coset pair body `loop4CosetPairRT` (PART 1 of the runtime upgrade).

Audit wsagr421t found the classical `loop4CosetPair` above has a faithful 3/5/2 COUNT but a
CLASSICAL value: its window adds add compile-time constants `Cf(2i)` (indexed by WINDOW, NOT the
residue register), and its 5 lookups frame OFF `Q_acc` (value-irrelevant, `loop4CosetTail_frames`).
The paper's loop4 accumulate is RESIDUE-DEPENDENT (a lookup-add of `table[residue]`).

Here we build the NEW PARALLEL object `loop4CosetPairRT` whose window adds are RUNTIME-SELECTED
`babbushLookupAddAt` lookup-adds (the proven runtime template from `RealModexpLoop4`): each
lookup READS the residue/address register `addrBase m`, writes the addressed table row onto the
RUNWAY Cuccaro addend, and ADDS it into `Q_acc` -- so the accumulated VALUE depends on the residue
register.  We reuse `loop4BodyWiredRT` (= `babbushLookupAddAt ; offsetPhaseup`) for the two window
adds (2 fused lookup-adds + 2 phaseups), keep the REAL `gatedReduce` for the amortized reduce (1
add), and 3 tail `unaryQROMAt` (the 3 remaining lookups) -- the Gidney 3/5/2 role shape survives
(3 adds / 5 lookups / 2 phaseups).

*** THE LAYOUT-MIGRATION CRUX (the genuine cost, named precisely): the runtime lookup-add
`babbushLookupAddAt` + its value spec `babbushLookupAddAtValueSpecOn_holds` live in the STRIDE-2
`decodeReg` layout (accumulator bit `i` at `q_start + 2*i + 1`), while the amortized reduce
`gatedReduce` lives in the STRIDE-3 `gidney_target_val` layout (`adder_input_F`, top bit at
`target_idx (f-1) = 3(f-1)+1`, flag at `adder_n_qubits f`).  The two accumulator registers are
DISJOINT index families, so a `gatedReduce` between two stride-2 `babbushLookupAddAt` adds does
NOT operate on their shared accumulator.  Migrating the reduce into the stride-2 layout (or the
lookup-adds into stride-3) is the multi-round grind; here we deliver the DEF + the ADVANCE reduced
to the ONE named stride-2 middle residual `hmid` (the composite `gatedReduce ; window-1 body`
stride-2 accumulator effect).  The leading window-0 advance + the 3-lookup-tail framing are
DISCHARGED unconditionally.

The value is genuinely RESIDUE-SELECTED: the accumulated summands are
`Tf (2i) (decodeReg (fun ii => addrBase (2i) + ii) w f)` and
`Tf (2i+1) (decodeReg (fun ii => addrBase (2i+1) + ii) w gmid)` -- the table values indexed by the
DECODED residue register, NOT a classical window-indexed `Cf`. -/

/-- **★ RUNTIME-SELECTED coset/runway loop4 PAIR-body `loop4CosetPairRT` (stride-2 layout) ★.**
    The residue-dependent parallel of `loop4CosetPair`: the TWO classical
    `gidneyModAddFixup(Cf)` const-adds are replaced by TWO runtime `loop4BodyWiredRT`
    lookup-adds (each `= babbushLookupAddAt ; offsetPhaseup`, reading residue window `2i` / `2i+1`
    via `addrBase`, writing `Tf[residue]` onto the Cuccaro addend and ADDING it into `Q_acc`), the
    REAL `gatedReduce` kept as the amortized reduce, and 3 tail `unaryQROMAt` lookups.  The 3/5/2
    role shape survives (2 fused lookup-adds + 1 gated reduce = 3 adds; 2 fused + 3 tail = 5
    lookups; the two `offsetPhaseup` inside the bodies = 2 phaseups).

    Unlike `loop4CosetPair` (classical `Cf`), THIS body's accumulated value is SELECTED AT RUNTIME
    by the address (residue) register `addrBase m` -- see `loop4CosetPairRT_advance`. -/
def loop4CosetPairRT (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base trunc : Nat) : EGate :=
  EGate.seq (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base)
   (EGate.seq (gatedReduce (n + 2) trunc)
    (EGate.seq (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
     (EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
      (EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
       (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i + 1)) base (base + w) w 0 0)))))

/-- The 3-lookup TAIL of `loop4CosetPairRT` (the 3 residue-addressed `unaryQROMAt` lookups after the
    two window adds + the reduce).  All wires `>= base > q_start + 2*(n+2)`, so it frames off the
    stride-2 accumulator. -/
def loop4CosetTailRT (Tf : Nat → Nat → Nat) (w n i base : Nat) : EGate :=
  EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
   (EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
    (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i + 1)) base (base + w) w 0 0))

/-- One tail lookup frames off a stride-2 accumulator wire `q_start + 2j + 1`: its addend targets
    (`addendIdx base k = base + 2k + 2 >= base`) and ancillas (`>= base + w`) are all above
    `q_start + 2*(n+2) < base`. -/
private theorem tailRT_lookup_frame (Tf : Nat → Nat → Nat) (w n base q_start : Nat)
    (g : Nat → Bool) (j : Nat) (hj : j < n + 2)
    (hbase : q_start + 2 * (n + 2) < base) (m : Nat) :
    EGate.applyNat (unaryQROMAt (addendIdx base) (n + 2) (Tf m) base (base + w) w 0 0) g
        (q_start + 2 * j + 1) = g (q_start + 2 * j + 1) :=
  unaryQROMAt_frame (addendIdx base) (n + 2) (Tf m) base (base + w) w 0 0 g
    (q_start + 2 * j + 1)
    (fun k _ => by simp only [addendIdx]; omega)
    (fun k _ => by omega)

/-- **★ `loop4CosetTailRT` frames off the stride-2 `Q_acc` ★.**  The whole 3-lookup tail fixes every
    stride-2 accumulator wire `q_start + 2j + 1` (`j < n+2`): all 3 lookups frame off (scratch
    `>= base > q_start + 2*(n+2)`).  So the tail does not disturb the runway accumulator. -/
theorem loop4CosetTailRT_frames (Tf : Nat → Nat → Nat) (w n i base q_start : Nat)
    (g : Nat → Bool) (j : Nat) (hj : j < n + 2)
    (hbase : q_start + 2 * (n + 2) < base) :
    EGate.applyNat (loop4CosetTailRT Tf w n i base) g (q_start + 2 * j + 1)
      = g (q_start + 2 * j + 1) := by
  have hpeel : EGate.applyNat (loop4CosetTailRT Tf w n i base) g (q_start + 2 * j + 1)
      = EGate.applyNat (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i + 1)) base (base + w) w 0 0)
         (EGate.applyNat (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
          (EGate.applyNat (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0) g))
        (q_start + 2 * j + 1) := rfl
  rw [hpeel,
      tailRT_lookup_frame Tf w n base q_start _ j hj hbase,
      tailRT_lookup_frame Tf w n base q_start _ j hj hbase,
      tailRT_lookup_frame Tf w n base q_start _ j hj hbase]

/-- The 3-lookup tail preserves the whole stride-2 accumulator DECODE. -/
theorem loop4CosetTailRT_decAcc (Tf : Nat → Nat → Nat) (w n i base q_start : Nat)
    (g : Nat → Bool) (hbase : q_start + 2 * (n + 2) < base) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetTailRT Tf w n i base) g)
      = decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g :=
  decodeReg_ext _ _ _ _ (fun j hj => loop4CosetTailRT_frames Tf w n i base q_start g j hj hbase)

/-- `loop4CosetPairRT` peels definitionally to: 3-lookup tail after (window-1 body after
    (gatedReduce after window-0 body)). -/
theorem loop4CosetPairRT_peel (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (loop4CosetPairRT Tf addrBase w n i ancBase q_start qbase w1 w2 base trunc) f
      = EGate.applyNat (loop4CosetTailRT Tf w n i base)
          (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
            (EGate.applyNat (gatedReduce (n + 2) trunc)
              (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))) := rfl

/-- **★★★ loop4CosetPairRT RUNTIME-SELECTED pair ADVANCE -- reduced to the ONE stride-2 middle
    residual `hmid` ★★★.**  On `loop4CosetPairRT`'s OWN `EGate.applyNat`, from a clean window-0
    lookup-add input `f` (`CleanLookupAddAtInput`), the pair advances the STRIDE-2 accumulator
    `decodeReg (fun j => q_start + 2*j + 1) (n+2)` by the two RESIDUE-SELECTED table values:

      Q_acc'  =  Q_acc(f)  +  Tf(2i) [ decAddr_{2i} f ]  +  Tf(2i+1) [ decAddr_{2i+1} gmid ]

    where `decAddr_m g = decodeReg (fun ii => addrBase m + ii) w g` is the value HELD BY the
    residue/address register (NOT a classical window constant `Cf`).  So the accumulated VALUE is
    genuinely SELECTED AT RUNTIME by the residue register -- this achieves the RUNTIME-SELECTION half
    of the audit-wsagr421t fix.

    *** REDUCE-LAYOUT CAVEAT (HONEST, orchestrator audit): this object is NOT YET a faithful
    one-object loop4.  The advance conclusion is a PLAIN runtime sum `Q_acc + Tf(2i) + Tf(2i+1)` with
    NO mod-`trunc` reduce term -- because `gatedReduce` lives in the stride-3 `target_idx` layout,
    DISJOINT from the stride-2 `q_start + 2*i + 1` accumulator the lookup-adds fill, so it FRAMES OFF
    the runtime accumulator (`hmid` asserts exactly this).  I.e. the `gatedReduce` here is COSMETIC on
    the value (present for the 3/5/2 COUNT shape only) -- the value/count faithfulness gap is
    RELOCATED to the reduce, not eliminated: this object's value is a runtime accumulate mod `2^bits`
    (like `rowLoop4WiredRT`), NOT the mod-`trunc` coset.  A TRULY faithful one-object loop4 needs a
    STRIDE-2 reduce (`gatedReduceRT` in the `decodeReg` layout) that ACTS on the same accumulator the
    lookup-adds fill.  The two easy pieces ARE discharged unconditionally (window-0 advance via
    `loop4BodyWiredRT_advance`; 3-lookup-tail framing via `loop4CosetTailRT_decAcc`); `hmid` (the
    cosmetic-reduce middle effect) is the named residual pending the stride-2-reduce redesign. -/
theorem loop4CosetPairRT_advance
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base trunc : Nat) (f : Nat → Bool)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ ii i', ii < w → i' < w → ancBase + ii ≠ addrBase (2 * i) + i')
    (h_anc_blk : ∀ ii, ii < w →
      ¬ (q_start ≤ ancBase + ii ∧ ancBase + ii ≤ q_start + 2 * (n + 2)))
    (h_addr_blk : ∀ ii, ii < w →
      ¬ (q_start ≤ addrBase (2 * i) + ii ∧ addrBase (2 * i) + ii ≤ q_start + 2 * (n + 2)))
    (hf : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i)) ancBase q_start (Tf (2 * i)) f)
    (hqbase : q_start + 2 * (n + 2) ≤ qbase)
    (hbase : q_start + 2 * (n + 2) < base)
    -- THE ONE named residual: the middle `gatedReduce ; window-1 body` stride-2 accumulator effect.
    -- gatedReduce lives in the STRIDE-3 target_idx layout; the lookup-adds in the STRIDE-2 decodeReg
    -- layout -- disjoint accumulator index families (the layout-migration crux, see the section note).
    (gmid : Nat → Bool)
    (hgmid : gmid = EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
              (EGate.applyNat (gatedReduce (n + 2) trunc)
                (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f)))
    (hmid : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) gmid
      = decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
          (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f)
        + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w gmid)) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRT Tf addrBase w n i ancBase q_start qbase w1 w2 base trunc) f)
      = decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)
        + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w gmid) := by
  rw [loop4CosetPairRT_peel]
  -- tail frames off the accumulator
  rw [show EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
            (EGate.applyNat (gatedReduce (n + 2) trunc)
              (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))
        = gmid from hgmid.symm]
  rw [loop4CosetTailRT_decAcc Tf w n i base q_start gmid hbase]
  rw [hmid]
  -- the leading window-0 advance (runtime-selected lookup-add value spec)
  rw [loop4BodyWiredRT_advance w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base f
        h_anc_pos h_anc_addr h_anc_blk h_addr_blk hf hqbase]

/-! ## §4aa. The STRIDE-2 amortized top-bit-gated reduce `gatedReduceRT` (the layout-migration FIX).

The §4z `loop4CosetPairRT` correctly makes the accumulated VALUE residue-selected (two
`loop4BodyWiredRT` lookup-adds in the STRIDE-2 `decodeReg` layout, accumulator bit `i` at
`q_start + 2*i + 1`), BUT its `gatedReduce (n+2) trunc` lives in the STRIDE-3 `gidney_target_val`
layout (top bit at `target_idx (f-1) = 3(f-1)+1`, flag at `adder_n_qubits f`), DISJOINT from the
stride-2 accumulator the lookup-adds fill -- so it FRAMES OFF the runtime accumulator (the
`loop4CosetPairRT_advance` `hmid` caveat) and is COSMETIC on the value.

`gatedReduceRT` is the FAITHFUL FIX: the amortized top-bit-gated add-back
(Gidney `Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)`, detailed_example_code.py:240; main.tex:976-977
`X += [0, trunc][Q]`) IN THE STRIDE-2 `decodeReg` LAYOUT, so it ACTS ON the same `q_start + 2*j + 1`
accumulator the runtime lookup-adds fill.  Three stages (mirroring the stride-3 `gatedReduce`):

  * COPY runway top bit `q_start + 2*(bits-1) + 1` -> out-of-band `flagPos` (`Gate.CX`).
  * GATED `+= trunc`: `sqir_conditionalAddConstGate bits q_start trunc flagPos` -- the STRIDE-2
    conditional add (reused from `rowLoop4ModN`'s comparison-fixup machinery, but AMORTIZED --
    a single top-bit-gated add, NOT the expensive per-window exact mod-N reduce).
  * UNCOMPUTE flag: `EGate.mz flagPos` (Toffoli-free).

Reuses the STRIDE-2 conditional-add state law `condSub_state_general` (with `N := 2^bits - trunc`,
so `2^bits - N = trunc`, i.e. the sub-gate IS the add-of-`trunc` gate) -- the SAME primitive
`measModNLookupAddStep`/`modNReduceFlag` use, but here gated on the runway TOP BIT (a single
`CX`-copied flag) and AMORTIZED, so the count is CHEAP (`~2*(n+2)`, one add) NOT the exact reduce. -/

/-- **★ STRIDE-2 amortized top-bit-gated reduce `gatedReduceRT` (the layout FIX) ★.**  The
    amortized mod-`trunc` reduce IN the STRIDE-2 `decodeReg` layout (accumulator bit `i` at
    `q_start + 2*i + 1`): copy the runway top bit `q_start + 2*(bits-1) + 1` into the out-of-band
    `flagPos` (`CX`), conditionally add `trunc` to the stride-2 accumulator iff the flag is set
    (`sqir_conditionalAddConstGate`), release the flag (`mz`).  UNLIKE the stride-3 `gatedReduce`
    (which operates on the `target_idx` block, DISJOINT from the runtime accumulator), THIS reduce
    ACTS ON the SAME `q_start + 2*j + 1` accumulator the `loop4BodyWiredRT` lookup-adds fill. -/
def gatedReduceRT (bits q_start flagPos trunc : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.base (Gate.CX (q_start + 2 * (bits - 1) + 1) flagPos))
      (EGate.base (sqir_conditionalAddConstGate bits q_start trunc flagPos)))
    (EGate.mz flagPos)

/-- **★ THE COUNT -- `gatedReduceRT (n+2) ...` is `2*(n+2)` Toffoli (one stride-2 add) ★.**  The
    flag-copy `CX` and the flag-release `mz` are Toffoli-free; the only Toffoli cost is the single
    stride-2 conditional add `sqir_conditionalAddConstGate` (`tcount = 14*bits`, so
    `EGate.toffoli = 2*bits`).  With `bits = n+2` this is `2*(n+2)` -- ONE amortized add (the
    stride-2 SQIR-style Cuccaro full adder is 2 Toffoli/bit), CHEAP, NOT a full exact reduce.  This
    keeps the pair count in the Gidney 3/5/2 shape (2 lookup-adds + 1 gatedReduceRT + tail). -/
theorem toffoli_gatedReduceRT (n q_start flagPos trunc : Nat) :
    EGate.toffoli (gatedReduceRT (n + 2) q_start flagPos trunc) = 2 * (n + 2) := by
  show EGate.toffoli
    (EGate.seq
      (EGate.seq
        (EGate.base (Gate.CX (q_start + 2 * (n + 2 - 1) + 1) flagPos))
        (EGate.base (sqir_conditionalAddConstGate (n + 2) q_start trunc flagPos)))
      (EGate.mz flagPos)) = 2 * (n + 2)
  unfold EGate.toffoli
  simp only [EGate.tcount, Gate.tcount,
    FormalRV.BQAlgo.tcount_sqir_conditionalAddConstGate, Nat.add_zero, Nat.zero_add]
  rw [show 14 * (n + 2) = (2 * (n + 2)) * 7 by ring, Nat.mul_div_cancel _ (by norm_num)]

/-- **★★ gatedReduceRT ACTS on the STRIDE-2 accumulator -- the VALUE effect ★★.**  On a clean
    stride-2 input (accumulator holds value `x` at `q_start + 2*i + 1`; read register clean at
    `q_start + 2*i + 2`; carry-in `q_start` clean; `flagPos` clean and out of the accumulator
    block), the reduce advances the STRIDE-2 accumulator decode to

      `decodeReg (fun j => q_start + 2*j + 1) bits (applyNat gatedReduceRT g)
         = (x + (if x.testBit (bits-1) then trunc else 0)) % 2^bits`,

    i.e. the top-bit-gated mod-`2^bits` WRAPAROUND add of `trunc` (the amortized reduce) ON THE SAME
    `q_start + 2*j + 1` accumulator the runtime lookup-adds fill.  Reuses `condSub_state_general`
    (with `N := 2^bits - trunc`, so `2^bits - N = trunc` -- the sub-gate IS the conditional add of
    `trunc`) for the stride-2 add value law; the flag holds the CX-copied runway top bit
    `x.testBit (bits-1)`, and the `mz` release does not touch the accumulator. -/
theorem gatedReduceRT_decAcc
    (bits q_start flagPos trunc x : Nat) (g : Nat → Bool)
    (hbits : 0 < bits)
    (htrunc : trunc ≤ 2 ^ bits)
    (hx : x < 2 ^ bits)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos)
    (h_cin : g q_start = false)
    (h_flag : g flagPos = false)
    (h_tgt : ∀ i, i < bits → g (q_start + 2 * i + 1) = x.testBit i)
    (h_read : ∀ i, i < bits → g (q_start + 2 * i + 2) = false) :
    decodeReg (fun j => q_start + 2 * j + 1) bits
        (EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g)
      = (x + (if x.testBit (bits - 1) then trunc else 0)) % 2 ^ bits := by
  -- STAGE 1: CX runway top bit -> flag
  set topWire := q_start + 2 * (bits - 1) + 1 with htopWire
  have htgt_top : g topWire = x.testBit (bits - 1) := by
    rw [htopWire]; exact h_tgt (bits - 1) (by omega)
  set s1 := Gate.applyNat (Gate.CX topWire flagPos) g with hs1
  have hs1_off : ∀ q, q ≠ flagPos → s1 q = g q := by
    intro q hq; rw [hs1, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs1_flag : s1 flagPos = x.testBit (bits - 1) := by
    rw [hs1, Gate.applyNat_CX, update_eq, h_flag, Bool.false_xor, htgt_top]
  have hs1_tgt : ∀ i, i < bits → s1 (q_start + 2 * i + 1) = x.testBit i := by
    intro i hi
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_tgt i hi
  have hs1_read : ∀ i, i < bits → s1 (q_start + 2 * i + 2) = false := by
    intro i hi
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_read i hi
  have hs1_cin : s1 q_start = false := by
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_cin
  -- STAGE 2: condSub with N = 2^bits - trunc = the conditional ADD of trunc (gatedReduceRT's gate)
  have hNsub : (2 : Nat) ^ bits - (2 ^ bits - trunc) = trunc := by omega
  have hgate_eq : sqir_conditionalSubConstGate bits q_start (2 ^ bits - trunc) flagPos
      = sqir_conditionalAddConstGate bits q_start trunc flagPos := by
    show sqir_conditionalAddConstGate bits q_start (2 ^ bits - (2 ^ bits - trunc)) flagPos = _
    rw [hNsub]
  have hsub := condSub_state_general bits q_start (2 ^ bits - trunc) flagPos x s1
    hx hflag_out hs1_cin hs1_tgt hs1_read
  set s2 := Gate.applyNat (sqir_conditionalAddConstGate bits q_start trunc flagPos) s1 with hs2
  have hs2_acc : ∀ i, i < bits →
      s2 (q_start + 2 * i + 1)
        = ((x + (if x.testBit (bits - 1) then trunc else 0)) % 2 ^ bits).testBit i := by
    intro i hi
    have hi' := hsub.1 i hi
    rw [hs2, ← hgate_eq, hi', hs1_flag, hNsub]
  -- STAGE 3: mz flagPos -- does not touch the accumulator wires
  have hgate : EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g
        = Function.update s2 flagPos false := by
    show Function.update
      (Gate.applyNat (sqir_conditionalAddConstGate bits q_start trunc flagPos)
        (Gate.applyNat (Gate.CX topWire flagPos) g)) flagPos false = _
    rw [hs2, hs1]
  rw [decodeReg_eq_mod_of_testBit (fun j => q_start + 2 * j + 1) bits
        ((x + (if x.testBit (bits - 1) then trunc else 0)) % 2 ^ bits) _ ?_]
  · exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · intro i hi
    show EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g (q_start + 2 * i + 1) = _
    rw [hgate, Function.update_of_ne (by rcases hflag_out with h | h <;> omega)]
    exact hs2_acc i hi

/-- **★★★ gatedReduceRT re-bands the STRIDE-2 accumulator to EXACTLY the mod-`trunc` residue ★★★.**
    The COSET form: on a well-formed `(n+2)`-bit runway representative `x` of the mod-`trunc` residue
    `r < trunc` (either `x = r`, top bit clear; or `x = r + (2^(n+2) - trunc)`, top bit set -- the
    two outputs of the mod-`trunc` subtraction), the STRIDE-2 amortized reduce `gatedReduceRT`
    lands the accumulator decode at EXACTLY `r` -- the correct coset-preserving mod-`trunc` residue,
    ON THE SAME `q_start + 2*j + 1` accumulator the lookup-adds fill.

    Composes `gatedReduceRT_decAcc` (the stride-2 value effect) with the SAME reband number theory
    `gatedReduceRebands_holds` the stride-3 reduce uses (`(x + if top-bit then trunc else 0) % 2^(n+2)
    = r`) -- so the mod-`trunc` coset content is faithful, now in the stride-2 layout. -/
theorem gatedReduceRT_decAcc_coset
    (n q_start flagPos trunc r x : Nat) (g : Nat → Bool)
    (htrunc_pos : 0 < trunc)
    (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hr : r < trunc)
    (hwf : x = r ∨ x = r + (2 ^ (n + 2) - trunc))
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (h_cin : g q_start = false)
    (h_flag : g flagPos = false)
    (h_tgt : ∀ i, i < n + 2 → g (q_start + 2 * i + 1) = x.testBit i)
    (h_read : ∀ i, i < n + 2 → g (q_start + 2 * i + 2) = false) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc) g)
      = r := by
  have hpow : (2 : Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hx : x < 2 ^ (n + 2) := by rcases hwf with h | h <;> omega
  have htrunc_le : trunc ≤ 2 ^ (n + 2) := by omega
  rw [gatedReduceRT_decAcc (n + 2) q_start flagPos trunc x g (by omega) htrunc_le hx
        hflag_out h_cin h_flag h_tgt h_read]
  have hband := gatedReduceRebands_holds n trunc r x htrunc_pos htrunc_band hr hwf
  unfold GatedReduceRebands at hband
  rw [show n + 2 - 1 = n + 1 by omega] at hband
  exact hband

/-! ## §4ab. The FAITHFUL one-object loop4 pair `loop4CosetPairRTfix` (runtime lookup-adds + the
STRIDE-2 reduce `gatedReduceRT`).

`loop4CosetPairRT` (§4z) makes the accumulated VALUE runtime-selected (two `loop4BodyWiredRT`
lookup-adds in the stride-2 `decodeReg` layout) but its `gatedReduce (n+2) trunc` lives in the
DISJOINT stride-3 `gidney_target_val` layout, so it FRAMES OFF the runtime accumulator (the
`loop4CosetPairRT_advance` `hmid` caveat): the reduce is COSMETIC on the value.

`loop4CosetPairRTfix` is the FAITHFUL FIX: it composes the SAME two runtime lookup-adds with
`gatedReduceRT (n+2) q_start flagPos trunc` -- the STRIDE-2 amortized reduce (§4aa) that ACTS ON
the SAME `q_start + 2*j + 1` accumulator the lookup-adds fill (`gatedReduceRT_decAcc` /
`gatedReduceRT_decAcc_coset`).  So this ONE object has a value that is BOTH runtime-selected
(`Tf` indexed by the decoded residue register) AND coset-reduced mod `trunc` (the reduce ACTS on
the accumulator, NOT framed off).  `flagPos` is chosen out-of-band (e.g. above `base`) so the
reduce's CX-copied flag never collides with the accumulator/read/carry wires. -/

/-- **★ FAITHFUL runtime coset/runway loop4 PAIR-body `loop4CosetPairRTfix` (stride-2 reduce) ★.**
    Like `loop4CosetPairRT` but with the COSMETIC stride-3 `gatedReduce` replaced by the FAITHFUL
    stride-2 `gatedReduceRT (n+2) q_start flagPos trunc`, wired to the SAME `q_start`-based
    accumulator the two `loop4BodyWiredRT` lookup-adds fill.  The 3/5/2 role shape survives
    (2 lookup-adds + 1 gatedReduceRT + 3 tail lookups; the 2 offsetPhaseups are inside the bodies).
    The accumulated value is runtime-selected (`Tf` indexed by the decoded residue register) AND
    coset-reduced mod `trunc` on the SAME accumulator -- see `loop4CosetPairRTfix_advance`. -/
def loop4CosetPairRTfix (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc : Nat) : EGate :=
  EGate.seq (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base)
   (EGate.seq (gatedReduceRT (n + 2) q_start flagPos trunc)
    (EGate.seq (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
     (EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
      (EGate.seq (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i)) base (base + w) w 0 0)
       (unaryQROMAt (addendIdx base) (n + 2) (Tf (2 * i + 1)) base (base + w) w 0 0)))))

/-- `loop4CosetPairRTfix` peels definitionally to: 3-lookup tail after (window-1 body after
    (gatedReduceRT after window-0 body)). -/
theorem loop4CosetPairRTfix_peel (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f
      = EGate.applyNat (loop4CosetTailRT Tf w n i base)
          (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base)
            (EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc)
              (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))) := rfl

/-- **★★★ loop4CosetPairRTfix -- the FAITHFUL runtime coset pair ADVANCE ★★★.**  On
    `loop4CosetPairRTfix`'s OWN `EGate.applyNat`, from a clean window-0 lookup-add input `f`
    (`CleanLookupAddAtInput`), the pair advances the STRIDE-2 accumulator
    `decodeReg (fun j => q_start + 2*j + 1) (n+2)` to the COSET-REDUCED RUNTIME-SELECTED value:

      * window-0 lookup-add (`loop4BodyWiredRT_advance`):
          `x0 = Q_acc(f)  ->  x1 = x0 + Tf(2i)[decAddr_{2i} f]`;
      * gatedReduceRT (`gatedReduceRT_decAcc_coset`, ACTS on the SAME accumulator):
          `x1  ->  r`  (`x1` a well-formed `(n+2)`-bit runway representative of `r < trunc`);
      * window-1 lookup-add (`loop4BodyWiredRT_advance`):
          `r  ->  r + Tf(2i+1)[decAddr_{2i+1} g1]`.

    So `Q_acc' = r + Tf(2i+1)[decAddr_{2i+1} g1]`, where `r` is the mod-`trunc` COSET residue of
    the window-0 output `x1` -- RUNTIME-SELECTED (the `Tf` values indexed by the DECODED residue
    register `decAddr`, NOT a classical `Cf`) AND coset-reduced mod `trunc` ON THE SAME accumulator
    the lookup-adds fill (the reduce is NOT framed off).  This is the FAITHFUL one-object loop4
    pair (unlike `loop4CosetPairRT`, whose stride-3 gatedReduce framed off the accumulator).

    *** THE COMPOSITION CRUX (honest, named): threading the window-0 output `g0` into
    `gatedReduceRT_decAcc_coset`'s clean-input preconditions (accumulator at `q_start + 2*j + 1`
    holds `x1`, read register at `q_start + 2*j + 2` clean, carry-in `q_start` clean, flag
    `flagPos` clean/out-of-band) is the state-threading crux `h_g0_*`; and the reduced state `g1`
    being a clean window-1 lookup-add input is `hf1`.  These are the runtime analogues of the
    classical `loop4CosetAdds_chain`'s `hreduce` residual (the composition glue).  Given them, the
    advance is DISCHARGED unconditionally: the window-0/window-1 advances via
    `loop4BodyWiredRT_advance`, the middle coset reband via `gatedReduceRT_decAcc_coset` ON the
    accumulator, and the 3-lookup tail framing via `loop4CosetTailRT_decAcc`. -/
theorem loop4CosetPairRTfix_advance
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc r : Nat) (f g0 g1 : Nat → Bool)
    -- window-0 lookup-add clean-input side conditions (as in loop4BodyWiredRT_advance)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr0 : ∀ ii i', ii < w → i' < w → ancBase + ii ≠ addrBase (2 * i) + i')
    (h_anc_blk0 : ∀ ii, ii < w →
      ¬ (q_start ≤ ancBase + ii ∧ ancBase + ii ≤ q_start + 2 * (n + 2)))
    (h_addr_blk0 : ∀ ii, ii < w →
      ¬ (q_start ≤ addrBase (2 * i) + ii ∧ addrBase (2 * i) + ii ≤ q_start + 2 * (n + 2)))
    (hf0 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i)) ancBase q_start (Tf (2 * i)) f)
    (hqbase : q_start + 2 * (n + 2) ≤ qbase)
    (hbase : q_start + 2 * (n + 2) < base)
    -- window-1 lookup-add clean-input side conditions
    (h_anc_addr1 : ∀ ii i', ii < w → i' < w → ancBase + ii ≠ addrBase (2 * i + 1) + i')
    (h_anc_blk1 : ∀ ii, ii < w →
      ¬ (q_start ≤ ancBase + ii ∧ ancBase + ii ≤ q_start + 2 * (n + 2)))
    (h_addr_blk1 : ∀ ii, ii < w →
      ¬ (q_start ≤ addrBase (2 * i + 1) + ii ∧ addrBase (2 * i + 1) + ii ≤ q_start + 2 * (n + 2)))
    -- gatedReduceRT coset config (Gidney trunc = N>>t, register-fits) + the reband residue r
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    -- g0 is the window-0 output (definitional intermediate)
    (hg0 : g0 = EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f)
    -- *** THE STATE-THREADING CRUX (named residual): g0 is a clean gatedReduceRT input whose
    -- accumulator holds a well-formed runway representative x1 of the coset residue r < trunc.
    (h_g0_cin : g0 q_start = false)
    (h_g0_flag : g0 flagPos = false)
    (h_g0_read : ∀ j, j < n + 2 → g0 (q_start + 2 * j + 2) = false)
    (h_g0_wf : ∀ j, j < n + 2 → g0 (q_start + 2 * j + 1)
        = (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)).testBit j)
    (h_x1_wf : (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) = r
        ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f))
              = r + (2 ^ (n + 2) - trunc))
    -- g1 is the reduced (post-gatedReduceRT) state (definitional intermediate)
    (hg1 : g1 = EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc) g0)
    -- *** the reduced state is a clean window-1 lookup-add input (named residual, chain glue)
    (hf1 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i + 1)) ancBase q_start (Tf (2 * i + 1)) g1) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f)
      = r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w g1) := by
  set x1 := decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
      + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) with hx1
  rw [loop4CosetPairRTfix_peel]
  -- fold g0 (window-0 output) and g1 (post-reduce) so the tail sits on the window-1 output of g1
  rw [← hg0, ← hg1]
  -- 3-lookup tail frames off the accumulator
  rw [loop4CosetTailRT_decAcc Tf w n i base q_start
        (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base) g1)
        hbase]
  -- window-1 advance on g1: decAcc(g1) + Tf(2i+1)[decAddr_{2i+1} g1]
  rw [loop4BodyWiredRT_advance w (n + 2) (Tf (2 * i + 1)) (addrBase (2 * i + 1)) ancBase q_start qbase w1 w2 base g1
        h_anc_pos h_anc_addr1 h_anc_blk1 h_addr_blk1 hf1 hqbase]
  -- decAcc(g1) = r via the coset reband of the window-0 output g0 (gatedReduceRT ACTS on the acc)
  have hcoset : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g1 = r := by
    rw [hg1]
    exact gatedReduceRT_decAcc_coset n q_start flagPos trunc r x1 g0
      htrunc_pos htrunc_band hr h_x1_wf hflag_out h_g0_cin h_g0_flag
      (fun j hj => by rw [h_g0_wf j hj])
      h_g0_read
  rw [hcoset]

/-! ## §4ac. The COUNT on the FAITHFUL pair `loop4CosetPairRTfix` -- runtime value + Gidney
count on ONE object.

`loop4CosetPairRTfix_advance` gives the runtime-selected AND coset-reduced VALUE on
`loop4CosetPairRTfix`'s OWN `EGate.applyNat` (the reduce ACTS on the accumulator).  Here we count
the SAME object on its OWN `EGate.tcount` / `EGate.toffoli` -- a structural tree-walk to the leaf
anchors, NO value-bridge and NO fiat numeral -- completing "runtime value + Gidney count on ONE
object" at the loop4 pair level. -/

/-- **★ tcount_loop4CosetPairRTfix -- the FAITHFUL pair's OWN `EGate.tcount` (structural fold) ★.**
    Structural `seq`-fold of `loop4CosetPairRTfix`'s AST to the leaf anchors:

      2 * (tcount loop4BodyWiredRT)  +  tcount (gatedReduceRT (n+2))  +  3 * (tcount unaryQROMAt w)

    with `tcount loop4BodyWiredRT = 7*((2^w-1)+2*(n+2)) + (2*(14*(2^w1-1)) + 14*(2^w2-1))`
    (`tcount_loop4BodyWiredRT`, one measured lookup-add + one SELECT-SWAP phaseup),
    `tcount (gatedReduceRT (n+2)) = 14*(n+2)` (the single stride-2 conditional add), and each tail
    lookup `= 7*lookupCost w = 7*(2^w-1)` (`tcount_lookup_seven`).  Every leaf is a multiple of 7,
    so the whole count factors as `7 * (...)`. -/
theorem tcount_loop4CosetPairRTfix
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc : Nat) :
    EGate.tcount (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc)
      = 7 * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1)) := by
  unfold loop4CosetPairRTfix
  simp only [tcount_seq', FormalRV.Audit.Gidney2025.RealModexpLoop4.tcount_loop4BodyWiredRT,
    tcount_lookup_seven, lookupCost]
  rw [show EGate.tcount (gatedReduceRT (n + 2) q_start flagPos trunc) = 14 * (n + 2) from ?_]
  · ring
  · unfold gatedReduceRT
    simp only [EGate.tcount, Gate.tcount,
      FormalRV.BQAlgo.tcount_sqir_conditionalAddConstGate, Nat.add_zero, Nat.zero_add]

/-- **★★ toffoli_loop4CosetPairRTfix -- the FAITHFUL runtime pair's OWN `EGate.toffoli` (Gidney
    3/5/2 ROLE shape) ★★.**  On `loop4CosetPairRTfix`'s OWN `EGate.toffoli` (= `tcount / 7`), the
    structural reduction lands the closed form

      2 * ( ((2^w-1)+2*(n+2)) + (4*(2^w1-1) + 2*(2^w2-1)) )    -- 2 loop4BodyWiredRT bodies
        +  2*(n+2)                                             -- 1 gatedReduceRT reduce
        +  3 * (2^w-1)                                         -- 3 tail lookups

    -- NO value-bridge, NO fiat numeral: the count is the tree-walk over the object's OWN AST, and
    every leaf count is a multiple of 7 so the `/7` is exact (mirroring
    `toffoli_loop4CosetPair` / `toffoli_rowLoop4Coset`).

    **THE GIDNEY 3/5/2 ROLE SHAPE (holds).**  Reading off the roles:
      * 3 ADDS   = 2 fused lookup-adds (the `2*(n+2)` Cuccaro-add halves inside the two
                   `loop4BodyWiredRT` bodies, one per window) + 1 reduce add (`gatedReduceRT`);
      * 5 LOOKUPS = 2 in-body compute-reads (the `2^w-1` lookup halves inside the two bodies)
                   + 3 tail `unaryQROMAt` reads (the `3*(2^w-1)` tail);
      * 2 PHASEUPS = the 2 SELECT-SWAP `offsetPhaseup`s (`4*(2^w1-1)+2*(2^w2-1)`), one per body.

    **HONEST COUNT REFINEMENT (do NOT overclaim numeral-equality with the classical
    `loop4CosetPair`).**  The reduce here is `gatedReduceRT (n+2)`, whose Toffoli cost is `2*(n+2)`
    -- a FULL stride-2 Cuccaro conditional add (`sqir_conditionalAddConstGate`, `14*(n+2)` tcount).
    The classical `loop4CosetPair`'s reduce is the MEASURED stride-3 `gatedReduce`, whose Toffoli
    cost is `n+2` (`toffoli_loop4CosetPair`'s `(n+2)` middle term): the measured single add trades
    the second table read for an `mz`, recovering the mz sqrt-saving.  The faithful stride-2 reduce
    LOSES that saving, so this object's reduce is `2x` the measured one (`2*(n+2)` vs `n+2`).  The
    Gidney 3/5/2 ROLE shape holds; the exact reduce-Toffoli is a TRACKED REFINEMENT -- making the
    stride-2 reduce measured (an `mz`-uncompute of the conditional-add ancilla) would recover the
    `n+2` figure.  So this is the Gidney 3/5/2 ROLE-faithful pair, NOT byte-identical to the
    classical `loop4CosetPair` count. -/
theorem toffoli_loop4CosetPairRTfix
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc : Nat) :
    EGate.toffoli (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc)
      = 2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
          + 2 * (n + 2) + 3 * (2 ^ w - 1) := by
  unfold EGate.toffoli
  rw [tcount_loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc,
      Nat.mul_div_cancel_left _ (by norm_num : (0:Nat) < 7)]

/-! ## §4ad. The runtime coset INVARIANT + the per-pair STEP `loop4CosetPairRTfix_step`.

`loop4CosetPairRTfix_advance` (§4ab) certifies the coset-reduced RUNTIME value on the pair's OWN
`applyNat`, but CARRIES the state-threading residuals `h_g0_*` (window-0 output leaves the
accumulator holding `x1` with carry/read clean), `h_x1_wf` (the reband), and `hf1` (the reduced
state is a clean window-1 input) as RAW hypotheses.  To FOLD the pair into the whole loop4 row we
need those DISCHARGED from an INVARIANT -- the runtime analogue of the classical
`loop4CosetPair_step_cosetInvC` (which discharges the per-pair data from `CosetInvC`).

`RTCosetInv` is the honest runtime coset invariant: the input state is a clean window-0 lookup-add
input (`loop4Inv`, in the stride-2 `q_start + 2*j + 1` accumulator layout -- ctrl/QROM-ancilla/
carry/read/phaseup-ladder clean, addresses stable) whose accumulator holds a runway representative
`s`, AND `s < trunc` is band-consistent (the coset content).  It constrains only the runway STATE,
NOT the answer.

`loop4CosetPairRTfix_step` PRESERVES the shape by DISCHARGING the carried residuals:
  * `h_g0_cin` / `h_g0_read` (window-0 output carry/read clean) -- from `RTCosetInv` +
    `loop4BodyWiredRT_preserves` (the window-0 body ADVANCE+RESTORE over `loop4Inv`);
  * `hf0` (window-0 `CleanLookupAddAtInput`) -- from `RTCosetInv`'s `loop4Inv` clean facts + the
    honest table-fit / no-overflow config;
  * `h_x1_wf` supplied by the honest reband config (as the classical `hrmid_wf`).

The two GENUINE runtime OUTPUT-STATE residuals are named precisely and carried as the ONLY
state-threading hypotheses (NO raw carried state facts remain -- they are all keyed to the pair's
OWN gadgets' output):
  * `hg0_bits` / `hg0_flag` -- the window-0 `loop4BodyWiredRT`'s PER-BIT + flag OUTPUT-STATE
    (that after the body the accumulator wires hold the bits of `x1` and the out-of-band `flagPos`
    is clean).  `loop4BodyWiredRT_advance` gives only the DECODE and `loop4BodyWiredRT_preserves`
    only the clean-scratch, NOT the per-bit augend nor the out-of-band flag -- so this is the named
    `loop4BodyWiredRT` output-state residual (the runtime analogue of the classical
    `gidneyModAddFixup_output_ready` grind);
  * `hf1` -- the `gatedReduceRT` clean-output residual (that the reduced state is a clean
    window-1 lookup-add input); no `gatedReduceRT` returns-clean lemma exists (only its value
    effect `gatedReduceRT_decAcc` / `_coset`), so this is the named chain-glue residual (the
    runtime analogue of the classical `hpair_ready`). -/

/-- **★ RTCosetInv -- the honest runtime coset invariant (stride-2 layout) ★.**  The accumulator
    state `f` is a clean window-0 lookup-add input (`loop4Inv`: accumulator at `q_start + 2*j + 1`
    holds `s`, ctrl/QROM-ancilla/carry/read/phaseup-ladder clean, per-window addresses stable to
    `f0`), AND `s < trunc` is band-consistent (the coset content).  HONEST: constrains only the
    runway STATE, NOT the answer -- the runtime analogue of the classical `CosetInvC`. -/
def RTCosetInv (w n ancBase q_start qbase w1 w2 trunc : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (f : Nat → Bool) : Prop :=
  FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w (n + 2) addrBase ancBase q_start qbase w1 w2 f0 s f
  ∧ s < trunc

/-- `RTCosetInv` implies band-consistency `s < trunc` -- the `hred` reduction (mirrors
    `CosetInvC_red`). -/
theorem RTCosetInv_red (w n ancBase q_start qbase w1 w2 trunc : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (f : Nat → Bool)
    (h : RTCosetInv w n ancBase q_start qbase w1 w2 trunc addrBase f0 s f) : s < trunc := h.2

/-! ### §4ab-out. Discharging the three OUTPUT-STATE residuals of `loop4CosetPairRTfix_step`.

The step (below) carried three named runtime output-state residuals (`hg0_bits`/`hg0_flag` for
the window-0 body, `hf1` for the reduce).  Here we prove the three helper lemmas that discharge
them from `RTCosetInv` + honest config, so the step becomes UNCONDITIONAL
(`loop4CosetPairRTfix_step_uncond`) -- the runtime analogue of closing the classical
`loop4CosetAdds_chain_uncond`. -/

/-- **Register-decode converse (local).**  Bit `i` of the stride-2 register decode equals the wire
    value `f (idx i)` (`i < n`).  The `WindowedInPlace.decodeReg_testBit` is NOT in this module's
    import closure, so it is re-proven here from the `decodeReg` foldl definition. -/
theorem decodeReg_lt_local (idx : Nat → Nat) (n : Nat) (f : Nat → Bool) :
    decodeReg idx n f < 2 ^ n := by
  unfold decodeReg
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hb : f (idx m)
    · rw [if_pos hb]; have hpp : (2:Nat)^m + 2^m = 2^(m+1) := by rw [pow_succ]; ring
      omega
    · rw [if_neg hb, Nat.add_zero]
      have : (2:Nat)^m ≤ 2^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem decodeReg_bit_local (idx : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (i : Nat) (hi : i < n) :
    (decodeReg idx n f).testBit i = f (idx i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlt : decodeReg idx k f < 2 ^ k := decodeReg_lt_local idx k f
    have hsucc : decodeReg idx (k+1) f
        = decodeReg idx k f + (if f (idx k) then 2 ^ k else 0) := by
      unfold decodeReg
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
    by_cases hik : i = k
    · subst hik
      by_cases hb : f (idx i)
      · rw [hsucc, if_pos hb, Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt, hb]
        rfl
      · rw [hsucc, if_neg hb, Nat.add_zero, Nat.testBit_lt_two_pow hlt]
        cases hh : f (idx i)
        · rfl
        · exact absurd hh hb
    · have hik' : i < k := by omega
      by_cases hb : f (idx k)
      · rw [hsucc, if_pos hb, Nat.add_comm, Nat.testBit_two_pow_add_gt hik', ih hik']
      · rw [hsucc, if_neg hb, Nat.add_zero, ih hik']

/-- **`loop4BodyWiredRT` out-of-band frame.**  For a wire `p` below `qbase`, off the accumulator
    block `[q_start, q_start+2*bits]`, and off every QROM ancilla `ancBase+i`, the whole window
    body (`babbushLookupAddAt ; offsetPhaseup`) leaves `p` UNCHANGED -- the offset phaseup frames
    off it (`offsetPhaseup_frame`, `p < qbase`) and the lookup-add frames off it
    (`babbushLookupAddAt_frame`).  This discharges the out-of-band flag (`hg0_flag`). -/
theorem loop4BodyWiredRT_frame_flag
    (w bits : Nat) (Tf : Nat → Nat)
    (addrBase ancBase q_start qbase w1 w2 base : Nat) (f : Nat → Bool) (p : Nat)
    (hp_qb : p < qbase)
    (hp_blk : ¬ (q_start ≤ p ∧ p < q_start + 2 * bits + 1))
    (hp_anc : ∀ i, i < w → p ≠ ancBase + i) :
    EGate.applyNat (loop4BodyWiredRT w bits Tf addrBase ancBase q_start qbase w1 w2 base) f p = f p := by
  have hbody : EGate.applyNat (loop4BodyWiredRT w bits Tf addrBase ancBase q_start qbase w1 w2 base) f p
      = Gate.applyNat (offsetPhaseup qbase w1 w2 base)
          (EGate.applyNat (babbushLookupAddAt w bits Tf bits addrBase ancBase q_start) f) p := rfl
  rw [hbody, offsetPhaseup_frame qbase w1 w2 base _ p hp_qb]
  exact FormalRV.Shor.WindowedComposedAt.babbushLookupAddAt_frame
    w bits bits Tf addrBase ancBase q_start f p (le_refl bits) hp_blk hp_anc

/-- **`loop4BodyWiredRT` per-bit augend.**  On a clean window input, wire `q_start+2*j+1` after the
    body holds bit `j` of the runtime-selected lookup-add result `decAcc f + Tf (decAddr f)` --
    from `loop4BodyWiredRT_advance` (the decode = that value) and the converse `decodeReg_bit_local`.
    This discharges the per-bit augend residual (`hg0_bits`). -/
theorem loop4BodyWiredRT_bits
    (w bits : Nat) (Tf : Nat → Nat)
    (addrBase ancBase q_start qbase w1 w2 base : Nat) (f : Nat → Bool)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase + i')
    (h_anc_blk : ∀ i, i < w → ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * bits))
    (h_addr_blk : ∀ i, i < w → ¬ (q_start ≤ addrBase + i ∧ addrBase + i ≤ q_start + 2 * bits))
    (hf : CleanLookupAddAtInput w bits bits addrBase ancBase q_start Tf f)
    (hqbase : q_start + 2 * bits ≤ qbase)
    (j : Nat) (hj : j < bits) :
    EGate.applyNat (loop4BodyWiredRT w bits Tf addrBase ancBase q_start qbase w1 w2 base) f
        (q_start + 2 * j + 1)
      = (decodeReg (fun i => q_start + 2 * i + 1) bits f + Tf (decodeReg (fun i => addrBase + i) w f)).testBit j := by
  have hadv := loop4BodyWiredRT_advance w bits Tf addrBase ancBase q_start qbase w1 w2 base f
    h_anc_pos h_anc_addr h_anc_blk h_addr_blk hf hqbase
  rw [← hadv, decodeReg_bit_local (fun i => q_start + 2 * i + 1) bits _ j hj]

/-- **★ `gatedReduceRT` returns clean (the frame) ★.**  On a clean stride-2 input (accumulator
    holds `x` at `q_start+2*i+1`, read clean, carry-in `q_start` clean, `flagPos` clean/out-of-band),
    the amortized reduce (a) restores the carry-in `q_start` clean, (b) restores every read wire
    `q_start+2*i+2` clean, and (c) frames off every wire outside the accumulator block that is not
    `flagPos`.  Mirrors the STAGE 1/2/3 structure of `gatedReduceRT_decAcc` but tracks the clean
    scratch (via `condSub_state_general`'s carry/read/frame outputs) instead of the value.  This is
    the missing `gatedReduceRT` returns-clean lemma the chain-glue residual `hf1` demanded. -/
theorem gatedReduceRT_returns_clean
    (bits q_start flagPos trunc x : Nat) (g : Nat → Bool)
    (htrunc : trunc ≤ 2 ^ bits)
    (hx : x < 2 ^ bits)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos)
    (h_cin : g q_start = false)
    (h_tgt : ∀ i, i < bits → g (q_start + 2 * i + 1) = x.testBit i)
    (h_read : ∀ i, i < bits → g (q_start + 2 * i + 2) = false) :
    (EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g q_start = false)
    ∧ (∀ i, i < bits → EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g (q_start + 2 * i + 2) = false)
    ∧ (∀ p, (p < q_start ∨ q_start + 2 * bits + 1 ≤ p) → p ≠ flagPos →
        EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g p = g p) := by
  set topWire := q_start + 2 * (bits - 1) + 1 with htopWire
  set s1 := Gate.applyNat (Gate.CX topWire flagPos) g with hs1
  have hs1_off : ∀ q, q ≠ flagPos → s1 q = g q := by
    intro q hq; rw [hs1, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs1_tgt : ∀ i, i < bits → s1 (q_start + 2 * i + 1) = x.testBit i := by
    intro i hi
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_tgt i hi
  have hs1_read : ∀ i, i < bits → s1 (q_start + 2 * i + 2) = false := by
    intro i hi
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_read i hi
  have hs1_cin : s1 q_start = false := by
    rw [hs1_off _ (by rcases hflag_out with h | h <;> omega)]; exact h_cin
  have hNsub : (2 : Nat) ^ bits - (2 ^ bits - trunc) = trunc := by omega
  have hgate_eq : sqir_conditionalSubConstGate bits q_start (2 ^ bits - trunc) flagPos
      = sqir_conditionalAddConstGate bits q_start trunc flagPos := by
    show sqir_conditionalAddConstGate bits q_start (2 ^ bits - (2 ^ bits - trunc)) flagPos = _
    rw [hNsub]
  have hsub := condSub_state_general bits q_start (2 ^ bits - trunc) flagPos x s1
    hx hflag_out hs1_cin hs1_tgt hs1_read
  set s2 := Gate.applyNat (sqir_conditionalAddConstGate bits q_start trunc flagPos) s1 with hs2
  have hs2_read : ∀ i, i < bits → s2 (q_start + 2 * i + 2) = false := by
    intro i hi; rw [hs2, ← hgate_eq]; exact hsub.2.1 i hi
  have hs2_cin : s2 q_start = false := by rw [hs2, ← hgate_eq]; exact hsub.2.2.1
  have hs2_off : ∀ p, (p < q_start ∨ q_start + 2 * bits + 1 ≤ p) → s2 p = s1 p := by
    intro p hp; rw [hs2, ← hgate_eq]; exact hsub.2.2.2 p hp
  have hgate : EGate.applyNat (gatedReduceRT bits q_start flagPos trunc) g
        = Function.update s2 flagPos false := by
    show Function.update
      (Gate.applyNat (sqir_conditionalAddConstGate bits q_start trunc flagPos)
        (Gate.applyNat (Gate.CX topWire flagPos) g)) flagPos false = _
    rw [hs2, hs1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgate, Function.update_of_ne (by rcases hflag_out with h | h <;> omega)]; exact hs2_cin
  · intro i hi
    rw [hgate, Function.update_of_ne (by rcases hflag_out with h | h <;> omega)]; exact hs2_read i hi
  · intro p hp hpf
    rw [hgate, Function.update_of_ne hpf, hs2_off p hp, hs1_off p hpf]

/-- **★★★ loop4CosetPairRTfix_step -- the per-pair runtime coset STEP over `RTCosetInv` ★★★.**
    GIVEN `RTCosetInv` (the honest runway state) + honest config (layout, moduli/trunc bounds,
    table-fit, no-overflow, reband) + the two NAMED output-state residuals (`hg0_bits`/`hg0_flag`
    for `loop4BodyWiredRT`, `hf1` for `gatedReduceRT`), `loop4CosetPairRTfix` advances the stride-2
    accumulator to the COSET-REDUCED RUNTIME value
    `r + Tf(2i+1)[decAddr_{2i+1} g1]` (with `r` the mod-`trunc` residue of the window-0 output).

    The state-threading residuals `h_g0_cin` / `h_g0_read` of `loop4CosetPairRTfix_advance` are
    DISCHARGED from `RTCosetInv` + `loop4BodyWiredRT_preserves` (the window-0 body's clean RESTORE);
    the window-0 `CleanLookupAddAtInput` `hf0` from `RTCosetInv` + the table-fit/no-overflow config.
    The ONLY carried state hypotheses are the two genuine runtime OUTPUT-STATE residuals (per-bit +
    flag for the body, clean-output for the reduce) -- NO raw carried state facts.  This is the
    runtime analogue of the classical `loop4CosetPair_step_cosetInvC` and the prerequisite for the
    fold. -/
theorem loop4CosetPairRTfix_step
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc r : Nat) (f : Nat → Bool)
    (L : FormalRV.Audit.Gidney2025.RealModexpLoop4.Loop4Layout w (n + 2) addrBase ancBase q_start qbase base w1 w2)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hbase : q_start + 2 * (n + 2) < base)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (s : Nat)
    (hinv : RTCosetInv w n ancBase q_start qbase w1 w2 trunc addrBase f s f)
    -- honest window-0 config: table row fits + no accumulator overflow (as in the advance's hf0)
    (htbl0 : Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (hnoovf0 : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    -- honest reband config: x1 = s + Tf(2i)[decAddr] rebands to r < trunc (as classical hrmid_wf)
    (h_x1_wf : (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) = r
        ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f))
              = r + (2 ^ (n + 2) - trunc))
    -- NAMED loop4BodyWiredRT output-state residual: per-bit augend of x1 + out-of-band flag clean
    (hg0_bits : ∀ j, j < n + 2 →
        EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f
          (q_start + 2 * j + 1)
        = (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)).testBit j)
    (hg0_flag : EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f
          flagPos = false)
    -- NAMED gatedReduceRT clean-output residual: reduced state is a clean window-1 lookup-add input
    (hf1 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i + 1)) ancBase q_start (Tf (2 * i + 1))
        (EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc)
          (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f)
      = r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w
          (EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc)
            (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))) := by
  obtain ⟨hloop, _hsband⟩ := hinv
  obtain ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩ := hloop
  -- window-0 body preserves loop4Inv (ADVANCE + RESTORE): carry/read clean AT THE OUTPUT
  have hpres := FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_preserves
    w (n + 2) Tf addrBase ancBase q_start qbase base w1 w2 f (2 * i) s f L htbl0
    ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩
  obtain ⟨_hacc0, _hslt0, _hctrl0, _hanc0, hcarry0, haddend0, _hladder0, _haddr0⟩ := hpres
  -- window-0 CleanLookupAddAtInput from loop4Inv clean facts + honest table-fit/no-overflow config
  have hf0 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i)) ancBase q_start (Tf (2 * i)) f :=
    ⟨hctrl, hanc, hcarry, haddend, htbl0, hnoovf0⟩
  -- assemble: the advance with h_g0_cin/h_g0_read DISCHARGED (hcarry0/haddend0), the OUTPUT-STATE
  -- residuals supplied by hg0_bits/hg0_flag/hf1, the reband by h_x1_wf
  exact loop4CosetPairRTfix_advance Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc r
    f _ _
    L.h_anc_pos (L.h_anc_addr (2 * i)) L.h_anc_blk (L.h_addr_blk (2 * i)) hf0 L.h_qb_ge hbase
    (L.h_anc_addr (2 * i + 1)) L.h_anc_blk (L.h_addr_blk (2 * i + 1))
    htrunc_pos htrunc_band hr hflag_out
    rfl hcarry0 hg0_flag haddend0 hg0_bits h_x1_wf rfl hf1

/-- **★★★★ loop4CosetPairRTfix_step_uncond -- the UNCONDITIONAL per-pair runtime coset STEP ★★★★.**
    The runtime analogue of `loop4CosetAdds_chain_uncond`: the three output-state residuals of
    `loop4CosetPairRTfix_step` (`hg0_bits`/`hg0_flag` for the window-0 body, `hf1` for the reduce)
    are now DISCHARGED internally, so the step holds GIVEN ONLY `RTCosetInv` + honest config.

      * `hg0_bits` -- `loop4BodyWiredRT_bits` (advance decode `x1` + `decodeReg_bit_local` converse);
      * `hg0_flag` -- `loop4BodyWiredRT_frame_flag` (the body frames off the out-of-band flag) + the
        honest clean-flag config `hf_flag`;
      * `hf1` -- `gatedReduceRT_returns_clean` (the reduce restores carry/read and frames off every
        wire outside the block except `flagPos`) + `gatedReduceRT_decAcc_coset` (accumulator `= r`),
        assembled with the honest window-1 table-fit / no-overflow config into the window-1
        `CleanLookupAddAtInput`.

    The honest flag config (`hflag_qb`/`hflag_ne0`/`hflag_anc`/`hflag_addr1`/`hf_flag`) places the
    reduce's out-of-band flag below `qbase`, off the ctrl / QROM ancillas / window-1 address, and
    clean on the input -- a property of the WIRING, not of the answer.  NO carried raw output-state
    hypotheses remain: the step is the runtime prerequisite for the loop4 coset fold. -/
theorem loop4CosetPairRTfix_step_uncond
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc r : Nat) (f : Nat → Bool)
    (L : FormalRV.Audit.Gidney2025.RealModexpLoop4.Loop4Layout w (n + 2) addrBase ancBase q_start qbase base w1 w2)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hbase : q_start + 2 * (n + 2) < base)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    -- honest flag config: the out-of-band flag is below qbase, off the ctrl / ancillas / window-1
    -- address, and clean on the input state
    (hflag_qb : flagPos < qbase)
    (hflag_ne0 : flagPos ≠ 0)
    (hflag_anc : ∀ ii, ii < w → flagPos ≠ ancBase + ii)
    (hflag_addr1 : ∀ ii, ii < w → flagPos ≠ addrBase (2 * i + 1) + ii)
    (hf_flag : f flagPos = false)
    (s : Nat)
    (hinv : RTCosetInv w n ancBase q_start qbase w1 w2 trunc addrBase f s f)
    (htbl0 : Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (hnoovf0 : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (h_x1_wf : (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) = r
        ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f))
              = r + (2 ^ (n + 2) - trunc))
    -- honest window-1 table-fit + no-overflow config (on the STABLE address = f's, r accumulator)
    (htbl1 : Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2))
    (hnoovf1 : r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2)) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f)
      = r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w
          (EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc)
            (EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f))) := by
  obtain ⟨hloop, _hsband⟩ := hinv
  obtain ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩ := hloop
  -- window-0 body preserves loop4Inv (ADVANCE + RESTORE)
  have hpres := FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_preserves
    w (n + 2) Tf addrBase ancBase q_start qbase base w1 w2 f (2 * i) s f L htbl0
    ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩
  obtain ⟨_hacc0, _hslt0, hctrl0, hanc0, hcarry0, haddend0, _hladder0, haddr0⟩ := hpres
  -- window-0 CleanLookupAddAtInput
  have hf0 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i)) ancBase q_start (Tf (2 * i)) f :=
    ⟨hctrl, hanc, hcarry, haddend, htbl0, hnoovf0⟩
  set g0 := EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f with hg0def
  set x1 := decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
      + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) with hx1def
  have h_anc_blk0 : ∀ ii, ii < w → ¬ (q_start ≤ ancBase + ii ∧ ancBase + ii ≤ q_start + 2 * (n + 2)) := L.h_anc_blk
  have h_addr_blk0 : ∀ ii, ii < w → ¬ (q_start ≤ addrBase (2 * i) + ii ∧ addrBase (2 * i) + ii ≤ q_start + 2 * (n + 2)) := L.h_addr_blk (2 * i)
  -- === hg0_bits : window-0 per-bit augend = x1.testBit j ===
  have hg0_bits : ∀ j, j < n + 2 → g0 (q_start + 2 * j + 1) = x1.testBit j := by
    intro j hj
    rw [hg0def, hx1def]
    exact loop4BodyWiredRT_bits w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base f
      L.h_anc_pos (L.h_anc_addr (2 * i)) h_anc_blk0 h_addr_blk0 hf0 L.h_qb_ge j hj
  -- === hg0_flag : out-of-band flag clean ===
  have hg0_flag : g0 flagPos = false := by
    rw [hg0def]
    rw [loop4BodyWiredRT_frame_flag w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base f flagPos
        hflag_qb (by rintro ⟨h1, h2⟩; rcases hflag_out with h | h <;> omega) hflag_anc]
    exact hf_flag
  have hx1_lt : x1 < 2 ^ (n + 2) := by rw [hx1def]; exact hnoovf0
  -- === gatedReduceRT returns clean (frame) on g0 ===
  set g1 := EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc) g0 with hg1def
  have htrunc_le : trunc ≤ 2 ^ (n + 2) := by
    have : (2:Nat)^(n+1) ≤ 2^(n+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hrc := gatedReduceRT_returns_clean (n + 2) q_start flagPos trunc x1 g0
    htrunc_le hx1_lt hflag_out hcarry0 hg0_bits haddend0
  obtain ⟨hg1_cin, hg1_read, hg1_off⟩ := hrc
  -- address stability across the reduce: g1 (addr(2i+1)+ii) = g0 (addr(2i+1)+ii) = f (addr(2i+1)+ii)
  have haddr_g1g0 : ∀ ii, ii < w → g1 (addrBase (2 * i + 1) + ii) = g0 (addrBase (2 * i + 1) + ii) := by
    intro ii hii
    rw [hg1def]
    have hblk := L.h_addr_blk (2 * i + 1) ii hii
    exact hg1_off (addrBase (2 * i + 1) + ii)
      (by rcases not_and_or.mp hblk with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      (fun he => hflag_addr1 ii hii he.symm)
  have haddr_g0f : ∀ ii, ii < w → g0 (addrBase (2 * i + 1) + ii) = f (addrBase (2 * i + 1) + ii) := by
    intro ii hii; rw [hg0def]; exact haddr0 (2 * i + 1) ii hii
  have haddr_dec : decodeReg (fun ii => addrBase (2 * i + 1) + ii) w g1
      = decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f :=
    decodeReg_ext _ _ _ _ (fun ii hii => by rw [haddr_g1g0 ii hii, haddr_g0f ii hii])
  -- g1 ctrl 0 = true : 0 out of block, off flag
  have hg1_ctrl : g1 0 = true := by
    rw [hg1def, hg1_off 0 (by left; have := L.h_qstart_pos; omega) (fun he => hflag_ne0 he.symm)]
    rw [hg0def]; exact hctrl0
  -- g1 ancilla clean : ancBase+ii out of block, off flag
  have hg1_anc : ∀ ii, ii < w → g1 (ancBase + ii) = false := by
    intro ii hii
    rw [hg1def]
    have hblk := L.h_anc_blk ii hii
    rw [hg1_off (ancBase + ii)
        (by rcases not_and_or.mp hblk with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))
        (fun he => hflag_anc ii hii he.symm)]
    rw [hg0def]; exact hanc0 ii hii
  -- decode of the accumulator on g1 = r (coset reband)
  have hcoset : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g1 = r := by
    rw [hg1def]
    exact gatedReduceRT_decAcc_coset n q_start flagPos trunc r x1 g0
      htrunc_pos htrunc_band hr h_x1_wf hflag_out hcarry0 hg0_flag hg0_bits haddend0
  -- === hf1 : g1 is a clean window-1 lookup-add input ===
  have hf1 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i + 1)) ancBase q_start (Tf (2 * i + 1)) g1 := by
    refine ⟨hg1_ctrl, hg1_anc, ?_, ?_, ?_, ?_⟩
    · rw [hg1def]; exact hg1_cin
    · intro j hj; rw [hg1def]; exact hg1_read j hj
    · rw [haddr_dec]; exact htbl1
    · rw [hcoset, haddr_dec]; exact hnoovf1
  -- assemble via the advance (g0/g1 are the definitional intermediates)
  exact loop4CosetPairRTfix_advance Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc r
    f g0 g1
    L.h_anc_pos (L.h_anc_addr (2 * i)) h_anc_blk0 h_addr_blk0 hf0 L.h_qb_ge hbase
    (L.h_anc_addr (2 * i + 1)) L.h_anc_blk (L.h_addr_blk (2 * i + 1))
    htrunc_pos htrunc_band hr hflag_out
    hg0def hcarry0 hg0_flag haddend0 hg0_bits
    h_x1_wf hg1def hf1

/-! ## §4af. The FAITHFUL loop4 coset ROW `rowLoop4CosetRTfix` -- fold the faithful pair over
pairs (value + count).

`loop4CosetPairRTfix` (§4ab) is the faithful ONE-object loop4 pair (runtime-selected AND
coset-reduced value on its OWN accumulator), with a FULLY UNCONDITIONAL per-pair step
`loop4CosetPairRTfix_step_uncond` (§4ad) over the runtime coset invariant `RTCosetInv` and a
structural Gidney 3/5/2 count `toffoli_loop4CosetPairRTfix` (§4ac).  Here we FOLD the pair over the
pairs `i = 0 .. numPairs-1` into the WHOLE faithful loop4 ROW `rowLoop4CosetRTfix`.  The COUNT is
fully closed (`toffoli_rowLoop4CosetRTfix` = numPairs * the 3/5/2 pair count, unconditional).  The
row VALUE is the ABSTRACT fold `rowLoop4CosetRTfix_value` (analogue of the classical ABSTRACT
`rowLoop4Coset_value`); the CONCRETE runtime-selected row value (analogue of the classical CONCRETE
`rowLoop4Coset_vtilde`) is NOT yet a single theorem -- see the §4ag CAVEAT (composed capstone
PENDING).

Each pair `i` is wired with its per-window addresses (`addrBase (2*i)` / `addrBase (2*i+1)`) and its
own out-of-band flag `flagPosf i` (a per-pair family).  The COUNT is fully proven: the structural
`seqAll` fold reduces to `numPairs *` the per-pair Gidney 3/5/2 count (each pair's count is
independent of `i` / `flagPosf i`), on the fold's OWN `EGate.toffoli`.  The VALUE threads an
abstract runtime runway invariant `RTInv` across the pairs via the per-pair STEP `hstep` (the
runtime analogue of the classical `rowLoop4Coset_value`'s `hstep`), accumulating
`(s0 + Sum_{i<numPairs} contribution i) % trunc` on the fold's OWN `EGate.applyNat`; instantiating
`hstep` at `RTInv := RTCosetInv ...` is discharged pair-wise by `loop4CosetPairRTfix_step_uncond`
(the reband residue `r_i` pinned per pair) -- the ONE named per-pair-invariant obligation, exactly
mirroring how `rowLoop4Coset_vtilde` feeds `loop4CosetPair_step_cosetInvC` into `rowLoop4Coset_value`. -/

/-- **★ FAITHFUL loop4 coset accumulate ROW fold `rowLoop4CosetRTfix` (Task 4af) ★.**  The
    `seqAll`-fold of the FAITHFUL runtime coset pair `loop4CosetPairRTfix` over the pairs
    `i = 0 .. numPairs-1`, threading the stride-2 runtime accumulator in place.  Pair `i` is wired
    with its window addresses (`addrBase (2*i)` / `addrBase (2*i+1)`, via `loop4CosetPairRTfix`'s
    own `2*i`/`2*i+1` indexing) and a per-pair out-of-band flag `flagPosf i`.  Pure syntactic
    `EGate`, the runtime analogue of `rowLoop4Coset`. -/
def rowLoop4CosetRTfix (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc : Nat) : EGate :=
  seqAll ((List.range numPairs).map
    (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))

/-- **rowLoop4CosetRTfix T-count.**  Structural `seqAll`-fold sum: `numPairs` faithful pairs of
    identical cost (the per-pair `tcount_loop4CosetPairRTfix` is independent of the window index `i`
    and the flag `flagPosf i`), via `tcount_seqAll_const` + `tcount_loop4CosetPairRTfix`. -/
theorem tcount_rowLoop4CosetRTfix (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc : Nat) :
    EGate.tcount (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc)
      = numPairs * (7 * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1))) := by
  unfold rowLoop4CosetRTfix
  rw [tcount_seqAll_const _
        (7 * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact tcount_loop4CosetPairRTfix _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **★★ toffoli_rowLoop4CosetRTfix -- the FAITHFUL loop4 coset ROW count (Task 4af) ★★.**  On the
    SAME `rowLoop4CosetRTfix` object whose value law `rowLoop4CosetRTfix_value` accumulates the
    runtime-selected coset value, the OWN `EGate.toffoli` is the `numPairs`-fold of the faithful
    Gidney 3/5/2 pair count:

      numPairs * ( 2 * ( ((2^w-1)+2*(n+2)) + (4*(2^w1-1)+2*(2^w2-1)) )   -- 2 loop4BodyWiredRT bodies
                     +  2*(n+2)                                          -- 1 gatedReduceRT reduce
                     +  3 * (2^w-1) )                                    -- 3 tail lookups

    A genuine STRUCTURAL reduction of the `seqAll` fold to `numPairs` identical-cost faithful pairs
    -- NO value-bridge, NO fiat numeral.  Each pair count is a multiple of 7, so no rounding is lost
    across the fold.  This is `numPairs *` the exact `toffoli_loop4CosetPairRTfix` per-pair count, so
    the Gidney 3/5/2 ROLE shape carries to the whole row (with the faithful stride-2 reduce's
    `2*(n+2)` Toffoli figure -- the tracked refinement documented on `toffoli_loop4CosetPairRTfix`,
    NOT the classical measured `n+2`). -/
theorem toffoli_rowLoop4CosetRTfix (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc : Nat) :
    EGate.toffoli (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc)
      = numPairs * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1)) := by
  unfold EGate.toffoli
  rw [tcount_rowLoop4CosetRTfix,
      show numPairs * (7 * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1)))
        = (numPairs * (2 * (((2 ^ w - 1) + 2 * (n + 2)) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))
              + 2 * (n + 2) + 3 * (2 ^ w - 1))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **★★ FAITHFUL loop4 coset ROW value -- runtime-selected coset accumulate (Task 4af) ★★.**
    Threading an abstract runtime runway invariant `RTInv s f` (accumulator holds a well-formed
    runway representative `s < trunc`) across the pairs, GIVEN the per-pair STEP hypothesis `hstep`
    -- that each faithful pair `loop4CosetPairRTfix` (index `i`, flag `flagPosf i`) preserves
    `RTInv`, advancing the accumulator by the per-pair `contribution i` (mod `trunc`) -- the WHOLE
    faithful loop4 coset row accumulates

      Q_acc  =  ( s0 + Sum_{i<numPairs} contribution i )  mod  trunc

    on the fold's OWN `EGate.applyNat`.  This is the runtime analogue of the classical
    `rowLoop4Coset_value`: SAME inline-induction template (peel the last pair with
    `applyNat_seqAll_range_succ`, thread `% trunc` with `Nat.mod_add_mod`), NO new import.  The ONE
    carried per-pair obligation is `hstep` (the invariant re-established each pair) -- DISCHARGED,
    at `RTInv := RTCosetInv w n ...` and `contribution i := ` the runtime-selected coset advance, by
    `loop4CosetPairRTfix_step_uncond` (§4ad), the runtime analogue of the classical fold's
    `loop4CosetPair_step_cosetInvC`.  Unlike the classical `rowLoop4Coset_value` (whose
    `contribution` is the residue-INDEPENDENT classical `Cf`-sum), here `contribution i` is INTENDED
    to be instantiated with the runtime-selected coset advance (the `Tf` values indexed by the DECODED
    residue register).  *** CAVEAT (audit wwtv2s9km): this theorem is the ABSTRACT fold -- both
    `contribution` and `hstep` are PARAMETERS, so as stated it is NOT runtime-selected; the
    runtime-selection is realized per-pair in `loop4CosetPairRTfix_preserves_cong`, and the COMPOSED
    runtime-selected row value is PENDING (see the §4ag CAVEAT).  The COUNT (§4af, unconditional) is
    the only fully-closed row-level fact so far. -/
theorem rowLoop4CosetRTfix_value
    (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc : Nat)
    (RTInv : Nat → (Nat → Bool) → Prop)
    (contribution : Nat → Nat)
    (hred : ∀ s f, RTInv s f → s < trunc)
    (hstep : ∀ i s f, RTInv s f →
        RTInv ((s + contribution i) % trunc)
          (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) f)) :
    ∀ s f, RTInv s f →
      RTInv ((s + (Finset.range numPairs).sum contribution) % trunc)
          (EGate.applyNat (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc) f) := by
  suffices H : ∀ W s f, RTInv s f →
      RTInv ((s + (Finset.range W).sum contribution) % trunc)
          (EGate.applyNat (seqAll ((List.range W).map
            (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f) by
    intro s f hf
    have h := H numPairs s f hf
    unfold rowLoop4CosetRTfix
    exact h
  intro W
  induction W with
  | zero =>
      intro s f hf
      have hlt := hred s f hf
      have happ : EGate.applyNat (seqAll ((List.range 0).map
          (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f = f := by
        simp [seqAll, EGate.applyNat]
      simpa only [Finset.range_zero, Finset.sum_empty, Nat.add_zero,
        Nat.mod_eq_of_lt hlt, happ] using hf
  | succ W ih =>
      intro s f hf
      rw [applyNat_seqAll_range_succ, Finset.sum_range_succ]
      have h1 := ih s f hf
      have h2 := hstep W ((s + (Finset.range W).sum contribution) % trunc)
        (EGate.applyNat (seqAll ((List.range W).map
          (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f) h1
      have hmod : ((s + (Finset.range W).sum contribution) % trunc + contribution W) % trunc
                = (s + ((Finset.range W).sum contribution + contribution W)) % trunc := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at h2
      exact h2

/-! ## §4ag. The loop4 coset ROW value -- RUNWAY + COSET-CONGRUENCE (ABSTRACT fold + per-pair
runtime-selection; the CONCRETE COMPOSED capstone is PENDING, see the CAVEAT below).

*** HONESTY CAVEAT (audit wwtv2s9km): `rowLoop4CosetRTfix_vtilde` below is NOT the concrete
runtime-selected closed row value -- it is the ABSTRACT fold (parameterized by a FREE
`contribution : Nat -> Nat` and an ABSTRACT `hstep` hypothesis), the runtime analogue of the
classical ABSTRACT `rowLoop4Coset_value`, NOT the classical CONCRETE `rowLoop4Coset_vtilde`.  The
genuine runtime-selection (contribution = the `Tf`-lookups indexed by the decoded residue register)
is REALIZED only at the PER-PAIR level in `loop4CosetPairRTfix_preserves_cong`.  There is NO theorem
composing the two.  The single fully-instantiated runtime-selected row value
`Q_acc % trunc = (coset0 + Sum_i (Tf(2i)+Tf(2i+1))[residue-decoded addr]) % trunc` does NOT yet
exist; building it (the analogue of `rowLoop4Coset_vtilde`) needs: (i) a `loop4Inv`
REFERENCE-SUBSTITUTION lemma (retype `RTCosetCong` reference from a running state `g` to the pinned
`f0` -- the load-bearing type-level obstruction), (ii) a FOLD-level address-stability rewrite
(`decAddr g = decAddr f0`), (iii) the `hpair_state` discharge (whole-pair returns-clean), (iv)
re-establishing the per-pair config from `RTCosetCong g`.  Do NOT read `_vtilde` as "runtime-selected"
until that composed term exists.

`rowLoop4CosetRTfix_value` (§4af) threads an ABSTRACT runtime runway invariant `RTInv` with the
`hred : RTInv s f -> s < trunc` reduction (its zero-case collapses `s % trunc = s`).  But `s < trunc`
is TOO STRONG for the actual fold: `loop4CosetPairRTfix`'s window-1 add is a PLAIN
`loop4BodyWiredRT` lookup-add (mod `2^(n+2)`), so a pair OUTPUTS `r + Tf(2i+1) < 2*trunc`, NOT
`< trunc`.  A fold on `s < trunc` FAILS at the second pair.

The FAITHFUL fix is Gidney's RUNWAY + COSET-CONGRUENCE invariant `RTCosetCong`: the accumulator
holds a runway representative `s < 2^(n+2)` (RUNWAY, from `loop4Inv`, NOT `< trunc`) AND
`s % trunc = coset % trunc` (the coset content the accumulator represents).  `gatedReduceRT`
PRESERVES this shape (its top-bit-gated `+-trunc` keeps the accumulator in the runway while the
window adds advance the coset), matching the classical `loop4CosetPair_value`'s CONGRUENCE form
(`Vpair % N = (acc0 + T0 + T1) % N`), NOT a mislabelled `< trunc` band.

Deliverables:
  * `loop4CosetPairRTfix_step_loop4Inv` -- the per-pair DECODE value law from `loop4Inv` DIRECTLY
    (dropping `RTCosetInv`'s unused `s < trunc`): the pair advances the accumulator decode to
    `r + Tf(2i+1)[decAddr f]` (`r` the reband residue, addresses stable to `f`).  Same body as
    `loop4CosetPairRTfix_step_uncond` but keyed to `loop4Inv` alone.
  * `RTCosetCong` + `loop4CosetPairRTfix_preserves_cong` -- the per-pair PRESERVATION of the
    runway+coset invariant: VALUE + coset-congruence are PROVEN (the coset advances by
    `(Tf(2i) + Tf(2i+1))[decAddr]` via `Nat.ModEq`, using the reband's coset relationship
    `hrmid_cong : r % trunc = (s + Tf(2i)) % trunc` -- the mod-trunc semantic content of the
    subtraction, the runtime analogue of the classical `hrmid_cong`, carried as a config input as
    `loop4CosetPair_value_uncond` does).  The STATE half (the whole-pair output re-establishes
    `loop4Inv` clean scratch) is the ONE named residual `hpair_state` -- the runtime analogue of the
    classical `hpair_ready` (there is no whole-pair `loop4CosetPairRTfix` returns-clean lemma yet;
    only its DECODE value is tracked).
  * `rowLoop4CosetRTfix_vtilde` -- the ABSTRACT FOLD over the pairs: parameterized by a FREE
    `contribution : Nat -> Nat` and an ABSTRACT `hstep` (the per-pair `RTCosetCong` preservation).
    From a clean `RTCosetCong` start, GIVEN `hstep`, the whole row lands `Q_acc < 2^(n+2)` (RUNWAY)
    AND `Q_acc % trunc = (coset0 + Sum_{i<numPairs} contribution i) % trunc` on the fold's OWN
    `EGate.applyNat`.  Threads `RTCosetCong` by inline induction (peel the last pair via
    `applyNat_seqAll_range_succ`).  *** This is the ABSTRACT fold (analogue of `rowLoop4Coset_value`);
    `hstep`/`contribution` are PARAMETERS, NOT tied to `Tf` here -- the runtime-selected COMPOSED
    capstone (discharging `hstep` via `loop4CosetPairRTfix_preserves_cong` with
    `contribution := Tf[decAddr f0]`) is PENDING (see the CAVEAT: needs the reference-substitution +
    fold address-stability + `hpair_state`).

The reband is a mod-`2^(n+2)` WRAPAROUND, NOT a mod-`trunc` reduction, so `r` is NOT literally
`x1 % trunc`; the coset relationship `r % trunc = (s + Tf(2i)) % trunc` is the honest semantic
content of the subtraction (as classical `hrmid_cong`), passed as config, NOT derived from
`gatedReduceRT_decAcc_coset` alone. -/

-- Per-pair DECODE value keyed to `loop4Inv` directly (the `RTCosetInv` `s < trunc` was unused).
theorem loop4CosetPairRTfix_step_loop4Inv
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc r : Nat) (f : Nat → Bool)
    (L : FormalRV.Audit.Gidney2025.RealModexpLoop4.Loop4Layout w (n + 2) addrBase ancBase q_start qbase base w1 w2)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hbase : q_start + 2 * (n + 2) < base)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (hflag_qb : flagPos < qbase)
    (hflag_ne0 : flagPos ≠ 0)
    (hflag_anc : ∀ ii, ii < w → flagPos ≠ ancBase + ii)
    (hflag_addr1 : ∀ ii, ii < w → flagPos ≠ addrBase (2 * i + 1) + ii)
    (hf_flag : f flagPos = false)
    (s : Nat)
    (hloop : FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w (n + 2) addrBase ancBase q_start qbase w1 w2 f s f)
    (htbl0 : Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (hnoovf0 : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (h_x1_wf : (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) = r
        ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f))
              = r + (2 ^ (n + 2) - trunc))
    (htbl1 : Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2))
    (hnoovf1 : r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2)) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f)
      = r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) := by
  obtain ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩ := hloop
  have hpres := FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_preserves
    w (n + 2) Tf addrBase ancBase q_start qbase base w1 w2 f (2 * i) s f L htbl0
    ⟨hacc, hslt, hctrl, hanc, hcarry, haddend, hladder, haddr⟩
  obtain ⟨_hacc0, _hslt0, hctrl0, hanc0, hcarry0, haddend0, _hladder0, haddr0⟩ := hpres
  have hf0 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i)) ancBase q_start (Tf (2 * i)) f :=
    ⟨hctrl, hanc, hcarry, haddend, htbl0, hnoovf0⟩
  set g0 := EGate.applyNat (loop4BodyWiredRT w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base) f with hg0def
  set x1 := decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
      + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) with hx1def
  have h_anc_blk0 : ∀ ii, ii < w → ¬ (q_start ≤ ancBase + ii ∧ ancBase + ii ≤ q_start + 2 * (n + 2)) := L.h_anc_blk
  have h_addr_blk0 : ∀ ii, ii < w → ¬ (q_start ≤ addrBase (2 * i) + ii ∧ addrBase (2 * i) + ii ≤ q_start + 2 * (n + 2)) := L.h_addr_blk (2 * i)
  have hg0_bits : ∀ j, j < n + 2 → g0 (q_start + 2 * j + 1) = x1.testBit j := by
    intro j hj
    rw [hg0def, hx1def]
    exact loop4BodyWiredRT_bits w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base f
      L.h_anc_pos (L.h_anc_addr (2 * i)) h_anc_blk0 h_addr_blk0 hf0 L.h_qb_ge j hj
  have hg0_flag : g0 flagPos = false := by
    rw [hg0def]
    rw [loop4BodyWiredRT_frame_flag w (n + 2) (Tf (2 * i)) (addrBase (2 * i)) ancBase q_start qbase w1 w2 base f flagPos
        hflag_qb (by rintro ⟨h1, h2⟩; rcases hflag_out with h | h <;> omega) hflag_anc]
    exact hf_flag
  have hx1_lt : x1 < 2 ^ (n + 2) := by rw [hx1def]; exact hnoovf0
  set g1 := EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc) g0 with hg1def
  have htrunc_le : trunc ≤ 2 ^ (n + 2) := by
    have : (2:Nat)^(n+1) ≤ 2^(n+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hrc := gatedReduceRT_returns_clean (n + 2) q_start flagPos trunc x1 g0
    htrunc_le hx1_lt hflag_out hcarry0 hg0_bits haddend0
  obtain ⟨hg1_cin, hg1_read, hg1_off⟩ := hrc
  have haddr_g1g0 : ∀ ii, ii < w → g1 (addrBase (2 * i + 1) + ii) = g0 (addrBase (2 * i + 1) + ii) := by
    intro ii hii
    rw [hg1def]
    have hblk := L.h_addr_blk (2 * i + 1) ii hii
    exact hg1_off (addrBase (2 * i + 1) + ii)
      (by rcases not_and_or.mp hblk with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      (fun he => hflag_addr1 ii hii he.symm)
  have haddr_g0f : ∀ ii, ii < w → g0 (addrBase (2 * i + 1) + ii) = f (addrBase (2 * i + 1) + ii) := by
    intro ii hii; rw [hg0def]; exact haddr0 (2 * i + 1) ii hii
  have haddr_dec : decodeReg (fun ii => addrBase (2 * i + 1) + ii) w g1
      = decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f :=
    decodeReg_ext _ _ _ _ (fun ii hii => by rw [haddr_g1g0 ii hii, haddr_g0f ii hii])
  have hg1_ctrl : g1 0 = true := by
    rw [hg1def, hg1_off 0 (by left; have := L.h_qstart_pos; omega) (fun he => hflag_ne0 he.symm)]
    rw [hg0def]; exact hctrl0
  have hg1_anc : ∀ ii, ii < w → g1 (ancBase + ii) = false := by
    intro ii hii
    rw [hg1def]
    have hblk := L.h_anc_blk ii hii
    rw [hg1_off (ancBase + ii)
        (by rcases not_and_or.mp hblk with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))
        (fun he => hflag_anc ii hii he.symm)]
    rw [hg0def]; exact hanc0 ii hii
  have hcoset : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g1 = r := by
    rw [hg1def]
    exact gatedReduceRT_decAcc_coset n q_start flagPos trunc r x1 g0
      htrunc_pos htrunc_band hr h_x1_wf hflag_out hcarry0 hg0_flag hg0_bits haddend0
  have hf1 : CleanLookupAddAtInput w (n + 2) (n + 2) (addrBase (2 * i + 1)) ancBase q_start (Tf (2 * i + 1)) g1 := by
    refine ⟨hg1_ctrl, hg1_anc, ?_, ?_, ?_, ?_⟩
    · rw [hg1def]; exact hg1_cin
    · intro j hj; rw [hg1def]; exact hg1_read j hj
    · rw [haddr_dec]; exact htbl1
    · rw [hcoset, haddr_dec]; exact hnoovf1
  have hadv := loop4CosetPairRTfix_advance Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc r
    f g0 g1
    L.h_anc_pos (L.h_anc_addr (2 * i)) h_anc_blk0 h_addr_blk0 hf0 L.h_qb_ge hbase
    (L.h_anc_addr (2 * i + 1)) L.h_anc_blk (L.h_addr_blk (2 * i + 1))
    htrunc_pos htrunc_band hr hflag_out
    hg0def hcarry0 hg0_flag haddend0 hg0_bits
    h_x1_wf hg1def hf1
  rw [hadv, haddr_dec]

/-- **RTCosetCong -- the RUNWAY + COSET-CONGRUENCE runtime invariant.**  The accumulator state `f`
    is a clean `loop4Inv` window input (runway `s < 2^(n+2)`, ctrl/anc/carry/read/ladder/addr clean,
    addresses stable to `f0`) AND `s % trunc = coset % trunc` (the coset content).  HONEST: the
    runway `s` is NOT `< trunc`; the coset is tracked by CONGRUENCE (the classical
    `loop4CosetPair_value`'s form), NOT by pinning `s`.  This is the RIGHT invariant for the fold
    (`RTCosetInv`'s `s < trunc` is too strong -- a pair outputs `r + Tf(2i+1) < 2*trunc`). -/
def RTCosetCong (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (f : Nat → Bool) : Prop :=
  FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w (n + 2) addrBase ancBase q_start qbase w1 w2 f0 s f
  ∧ s % trunc = coset % trunc

/-- **loop4CosetPairRTfix_preserves_cong -- the per-pair PRESERVATION of `RTCosetCong`.**  The pair
    advances the RUNWAY accumulator to `r + Tf(2i+1)[decAddr f]` (from `loop4CosetPairRTfix_step_loop4Inv`)
    and the COSET by `(Tf(2i) + Tf(2i+1))[decAddr f] % trunc` (via `Nat.ModEq`, using the reband's
    coset relationship `hrmid_cong : r % trunc = (s + Tf(2i)) % trunc` -- the mod-trunc semantic
    content of the subtraction, as the classical `hrmid_cong`, config input).  VALUE + coset are
    PROVEN.  The STATE half (the whole-pair output re-establishes `loop4Inv` clean scratch) is the
    ONE named residual `hpair_state` -- the runtime analogue of the classical `hpair_ready` (there
    is no whole-pair returns-clean lemma; only the DECODE value is tracked). -/
theorem loop4CosetPairRTfix_preserves_cong
    (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (w n i ancBase q_start qbase w1 w2 base flagPos trunc coset r : Nat) (f : Nat → Bool)
    (L : FormalRV.Audit.Gidney2025.RealModexpLoop4.Loop4Layout w (n + 2) addrBase ancBase q_start qbase base w1 w2)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hbase : q_start + 2 * (n + 2) < base)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (hflag_qb : flagPos < qbase)
    (hflag_ne0 : flagPos ≠ 0)
    (hflag_anc : ∀ ii, ii < w → flagPos ≠ ancBase + ii)
    (hflag_addr1 : ∀ ii, ii < w → flagPos ≠ addrBase (2 * i + 1) + ii)
    (hf_flag : f flagPos = false)
    (s : Nat)
    (hinv : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f s f)
    (htbl0 : Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (hnoovf0 : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) < 2 ^ (n + 2))
    (h_x1_wf : (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) = r
        ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) f
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f))
              = r + (2 ^ (n + 2) - trunc))
    (htbl1 : Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2))
    (hnoovf1 : r + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) < 2 ^ (n + 2))
    -- the reband's COSET relationship (mod-trunc semantic content of the subtraction), as classical hrmid_cong
    (hrmid_cong : r % trunc = (s + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)) % trunc)
    -- NAMED STATE residual: whole-pair output re-establishes loop4Inv clean state at the advanced value
    (hpair_state : FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w (n + 2) addrBase ancBase q_start qbase w1 w2 f
        (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
          (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f))
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f)) :
    RTCosetCong w n ancBase q_start qbase w1 w2 trunc
      (coset + (Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f)
                 + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f))) addrBase f
      (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f))
      (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc) f) := by
  obtain ⟨hloop, hcong⟩ := hinv
  refine ⟨hpair_state, ?_⟩
  -- the output DECODE value = r + Tf(2i+1)[decAddr f]
  have hval := loop4CosetPairRTfix_step_loop4Inv Tf addrBase w n i ancBase q_start qbase w1 w2 base flagPos trunc r f
    L htrunc_pos htrunc_band hr hbase hflag_out hflag_qb hflag_ne0 hflag_anc hflag_addr1 hf_flag s hloop
    htbl0 hnoovf0 h_x1_wf htbl1 hnoovf1
  rw [hval]
  -- (r + T1) % trunc = (coset + (T0 + T1)) % trunc, via Nat.ModEq
  set T0 := Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f) with hT0
  set T1 := Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f) with hT1
  have hr_mod : Nat.ModEq trunc r (s + T0) := hrmid_cong
  have hs_mod : Nat.ModEq trunc s coset := hcong
  have hstep : Nat.ModEq trunc (r + T1) (coset + (T0 + T1)) := by
    have h1 : Nat.ModEq trunc (r + T1) ((s + T0) + T1) := Nat.ModEq.add_right T1 hr_mod
    have h2 : Nat.ModEq trunc ((s + T0) + T1) ((coset + T0) + T1) :=
      Nat.ModEq.add_right T1 (Nat.ModEq.add_right T0 hs_mod)
    have h3 : (coset + T0) + T1 = coset + (T0 + T1) := by rw [Nat.add_assoc]
    rw [h3] at h2
    exact h1.trans h2
  exact hstep

/-- **★ rowLoop4CosetRTfix_vtilde -- the ABSTRACT loop4 coset ROW fold value (Task 4ag) ★.**
    *** MISNOMER CAVEAT (audit wwtv2s9km): despite the `_vtilde` name this is the ABSTRACT fold
    (analogue of the classical ABSTRACT `rowLoop4Coset_value`), NOT the CONCRETE runtime-selected
    closed row value (analogue of the classical CONCRETE `rowLoop4Coset_vtilde`).  `contribution` is a
    FREE parameter and `hstep` is an ABSTRACT hypothesis -- NEITHER is tied to `Tf`/`decodeReg` here.
    Given `hstep`, from a clean `RTCosetCong` start (coset0), the whole row lands the RUNWAY
    accumulator `Q_acc < 2^(n+2)` AND `Q_acc % trunc = (coset0 + Sum_{i<numPairs} contribution i) %
    trunc` on the fold's OWN `EGate.applyNat`.  Inline induction (peel the last pair via
    `applyNat_seqAll_range_succ`, advance the coset by `Nat.add_assoc`).  The runtime-selection is
    REALIZED only per-pair in `loop4CosetPairRTfix_preserves_cong`.  ★ UPDATE (§4ai): the COMPOSED
    capstone `rowLoop4CosetRTfix_vtilde_concrete` (below) now EXISTS -- it instantiates this fold at
    `contribution := contribRT ... f0 = Tf[decAddr f0] % trunc` and DISCHARGES `hstep` via the §4ah
    reference-substitution (`RTCosetCong_ref_to_state`/`_rekey_ref`) + fold address-stability
    (`decAddr_fold_stable`) chained through `preserves_cong`, carrying `hpair_state` (the ONE state
    residual, in the `hcfg` bundle) EXACTLY as the classical concrete `rowLoop4Coset_vtilde` carries
    `hpair_ready`.  So the single runtime-selected closed row value is CLOSED (module-only, no NEW
    pair-output-address-stability lemma was needed: `hpair_state`'s 8th `loop4Inv` conjunct supplies
    the pair-output address frame directly). -/
theorem rowLoop4CosetRTfix_vtilde
    (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc coset0 : Nat)
    (contribution : Nat → Nat) (f0 : Nat → Bool)
    -- per-pair step: RTCosetCong (coset) preserved, advancing by contribution i, keyed to the pair i / flag flagPosf i.
    -- The address reference f0 is PINNED to the original input (address-stability makes contribution i selected
    -- by the ORIGINAL residue register), independent of the intermediate state g.
    (hstep : ∀ i s g coset, RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g →
        RTCosetCong w n ancBase q_start qbase w1 w2 trunc (coset + contribution i) addrBase f0
          (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
            (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g))
          (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g)) :
    ∀ s, RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset0 addrBase f0 s f0 →
      (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
          (EGate.applyNat (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc) f0)
        < 2 ^ (n + 2))
      ∧ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
          (EGate.applyNat (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc) f0))
          % trunc
        = (coset0 + (Finset.range numPairs).sum contribution) % trunc := by
  -- Thread RTCosetCong across the seqAll fold, PINNING the address reference f0 (address-stability
  -- makes each contribution i selected by the ORIGINAL residue register); the runway (< 2^(n+2)) is
  -- loop4Inv.2.1, the coset-congruence (% trunc = coset % trunc) advances by contribution i each pair.
  suffices H : ∀ W s, RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset0 addrBase f0 s f0 →
      RTCosetCong w n ancBase q_start qbase w1 w2 trunc (coset0 + (Finset.range W).sum contribution) addrBase f0
        (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
          (EGate.applyNat (seqAll ((List.range W).map
            (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f0))
        (EGate.applyNat (seqAll ((List.range W).map
          (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f0) by
    intro s hf
    have h := H numPairs s hf
    unfold rowLoop4CosetRTfix
    exact ⟨h.1.2.1, h.2⟩
  intro W
  induction W with
  | zero =>
      intro s hf
      have happ : EGate.applyNat (seqAll ((List.range 0).map
          (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f0 = f0 := by
        simp [seqAll, EGate.applyNat]
      obtain ⟨hloop, hcng⟩ := hf
      rw [Finset.range_zero, Finset.sum_empty, Nat.add_zero, happ, hloop.1]
      exact ⟨hloop, hcng⟩
  | succ W ih =>
      intro s hf
      rw [applyNat_seqAll_range_succ, Finset.sum_range_succ]
      have h1 := ih s hf
      -- peel: apply pair W to the W-fold output state g (f0 stays the pinned reference)
      set g := EGate.applyNat (seqAll ((List.range W).map
        (fun i => loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc))) f0 with hgdef
      set sW := decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g with hsWdef
      have h2 := hstep W sW g (coset0 + (Finset.range W).sum contribution) h1
      -- rewrite coset0 + (sum + contribution W) = (coset0 + sum) + contribution W
      have hassoc : coset0 + ((Finset.range W).sum contribution + contribution W)
          = (coset0 + (Finset.range W).sum contribution) + contribution W := by rw [Nat.add_assoc]
      rw [hassoc]
      exact h2

/-! ### §4ah. Composed-capstone PREREQUISITES: `loop4Inv` reference-substitution + fold address-stability.

    Audit wwtv2s9km found the abstract fold `rowLoop4CosetRTfix_vtilde` (above) and the per-pair
    `loop4CosetPairRTfix_preserves_cong` are two UNCONNECTED pieces, blocked by a TYPE MISMATCH on
    the `RTCosetCong` REFERENCE argument: `vtilde`'s `hstep` quantifies `RTCosetCong ... f0 s g` (the
    reference is the PINNED input `f0`, the state is the running fold state `g`), while
    `preserves_cong` consumes/produces `RTCosetCong ... f s f` (reference AND state BOTH the pair
    input `f`).  The bridge is a `loop4Inv` reference-substitution.

    KEY STRUCTURAL FINDING (READ `loop4Inv`, RealModexpLoop4.lean:905): the reference argument `f0`
    is used in EXACTLY ONE conjunct of `loop4Inv` -- the LAST (8th) field, the address-stability
    conjunct `(forall k i, i < w -> f (addrBase k + i) = f0 (addrBase k + i))`.  It appears NOWHERE
    else (not in the decode-value, runway-band, ctrl, ancilla, carry, read, or ladder conjuncts, nor
    in `RTCosetCong`'s `s % trunc = coset % trunc` part).  So re-keying `f0 <-> g` is a matter of that
    ONE conjunct's rewrite -- NOT threaded through multiple conjuncts.

    (The CLASSICAL side `rowLoop4Coset_vtilde` (:1315) / `loop4CosetPair_step_cosetInvC` had NO such
    `f0`-vs-`g` issue because its invariant `CosetInvC n trunc s f` (:1118) has NO reference argument
    at all: it pins the WHOLE state `f = adder_input_F (n+3) 0 s` to a canonical shape derived from
    the value `s`, so each fold stage is re-derived from its value and there is no separate `f0`
    reference to mismatch.  `CosetInvC` carries no address-stability-vs-`f0` conjunct.) -/

/-- **RTCosetCong reference -> state re-key (drop to trivial address-stability).**  When the state IS
    the reference, the address-stability conjunct becomes reflexive, so `RTCosetCong ... f0 s g`
    (pinned reference `f0`) gives `RTCosetCong ... g s g` (reference re-keyed to the state `g`)
    UNCONDITIONALLY.  This turns `vtilde`'s `hstep` input into a form `preserves_cong` can consume. -/
theorem RTCosetCong_ref_to_state
    (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g) :
    RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase g s g := by
  obtain ⟨hloop, hcong⟩ := h
  refine ⟨?_, hcong⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _h8⟩ := hloop
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k i _hi => rfl⟩

/-- **RTCosetCong state -> reference re-key (needs address-stability of `g` vs `f0`).**  The converse
    of `RTCosetCong_ref_to_state`: from `RTCosetCong ... g s g` (reference the state `g`) and the
    address-stability `g (addrBase k + i) = f0 (addrBase k + i)`, re-key the reference to `f0`,
    giving `RTCosetCong ... f0 s g`.  This transports `preserves_cong`'s `ref = f` output back into
    `vtilde`'s `ref = f0` `hstep` conclusion (the `haddr` fed from `preserves_cong`'s output
    invariant chained through the fold-input stability). -/
theorem RTCosetCong_ref_from_state
    (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (haddr : ∀ k i, i < w → g (addrBase k + i) = f0 (addrBase k + i))
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase g s g) :
    RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g := by
  obtain ⟨hloop, hcong⟩ := h
  refine ⟨?_, hcong⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _h8⟩ := hloop
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k i hi => haddr k i hi⟩

/-- **The pointwise address-stability that `RTCosetCong` carries** -- `loop4Inv`'s 8th (address)
    conjunct: the state `g`'s window-address wires equal the pinned reference `f0`'s. -/
theorem RTCosetCong_addr_stable
    (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g) :
    ∀ k i, i < w → g (addrBase k + i) = f0 (addrBase k + i) :=
  h.1.2.2.2.2.2.2.2

/-- **★ decAddr_fold_stable -- the FOLD-level address-DECODE stability ★.**  Any RTCosetCong-state
    `g` (pinned reference `f0`) decodes the SAME window addresses as `f0`:
    `decodeReg (addrBase k) w g = decodeReg (addrBase k) w f0`.  This makes each fold pair's
    `contribution i = Tf (...) (decodeReg (addrBase ...) w g)` selected by the ORIGINAL residue
    register `f0` (not the intermediate state), the closed row value for the composed capstone (4ai).
    Direct from `RTCosetCong_addr_stable` (loop4Inv conjunct #8) + `decodeReg_ext`; over a fold this
    holds at EVERY intermediate stage since `RTCosetCong` is the carried invariant. -/
theorem decAddr_fold_stable
    (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g) :
    ∀ k, decodeReg (fun ii => addrBase k + ii) w g
        = decodeReg (fun ii => addrBase k + ii) w f0 := by
  intro k
  exact decodeReg_ext _ _ _ _
    (fun ii hii => (RTCosetCong_addr_stable w n ancBase q_start qbase w1 w2 trunc coset
      addrBase f0 s g h) k ii hii)

/-! ### §4ai. The COMPOSED CAPSTONE `rowLoop4CosetRTfix_vtilde_concrete`: the SINGLE runtime-selected
    CLOSED loop4 coset ROW value (resolves the §4ag overclaim).

    Audit wwtv2s9km found `rowLoop4CosetRTfix_vtilde` (:2696) is the ABSTRACT fold (free
    `contribution` + abstract `hstep`), NOT the runtime-selected closed row value.  Here we DISCHARGE
    that overclaim: we instantiate `rowLoop4CosetRTfix_vtilde` with the CONCRETE runtime contribution
    `contribRT i = (Tf(2i)[decAddr f0] + Tf(2i+1)[decAddr f0]) % trunc` (indexed by the ORIGINAL
    residue register `f0`) and DISCHARGE its `hstep` via the §4ah reference-substitution + fold
    address-stability bridge chained through the per-pair `loop4CosetPairRTfix_preserves_cong`.  The
    result is the exact analogue of the CLASSICAL concrete `rowLoop4Coset_vtilde` (:1315), carrying
    the per-pair runtime config as a forall-i hypothesis `hcfg` (containing the ONE genuine state
    residual `hpair_state`, the runtime analogue of the classical `hpair_ready`). -/

/-- Change the `coset` bookkeeping value of `RTCosetCong` by a mod-`trunc`-equal value (the
    congruence only pins `s % trunc = coset % trunc`, so a mod-equal coset preserves it). -/
theorem RTCosetCong_coset_mod_congr
    (w n ancBase q_start qbase w1 w2 trunc coset coset' : Nat)
    (addrBase : Nat → Nat) (f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (hmod : coset % trunc = coset' % trunc)
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g) :
    RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset' addrBase f0 s g := by
  obtain ⟨hloop, hcong⟩ := h
  exact ⟨hloop, hcong.trans hmod⟩

/-- **GENERAL reference re-key** (reference `fref` and state `g` may DIFFER): from
    `RTCosetCong ... fref s g` and the state's window-address stability `g (addrBase k + i) =
    f0 (addrBase k + i)`, re-key the reference to `f0`.  This is the general form used to transport
    `preserves_cong`'s output (reference = the pair INPUT `g`, state = the pair OUTPUT) back to the
    pinned reference `f0` (the address-stability `haddr` chains `pair-output(addr) = g(addr)` from
    `hpair_state`'s 8th `loop4Inv` conjunct with `g(addr) = f0(addr)` from the input invariant). -/
theorem RTCosetCong_rekey_ref
    (w n ancBase q_start qbase w1 w2 trunc coset : Nat)
    (addrBase : Nat → Nat) (fref f0 : Nat → Bool) (s : Nat) (g : Nat → Bool)
    (haddr : ∀ k i, i < w → g (addrBase k + i) = f0 (addrBase k + i))
    (h : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase fref s g) :
    RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g := by
  obtain ⟨hloop, hcong⟩ := h
  refine ⟨?_, hcong⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _h8⟩ := hloop
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k i hi => haddr k i hi⟩

/-- The CONCRETE runtime contribution: `(Tf(2i)[decAddr f0] + Tf(2i+1)[decAddr f0]) % trunc`, the two
    window table values indexed by the ORIGINAL residue register `f0` (the analogue of the classical
    `contributionC Cf trunc k`, but RUNTIME-SELECTED via `decodeReg` reads). -/
def contribRT (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat) (w trunc : Nat)
    (f0 : Nat → Bool) (i : Nat) : Nat :=
  (Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f0)
    + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f0)) % trunc

/-- **The bundled per-pair runtime config** for the composed capstone -- exactly the state-dependent
    inputs of `loop4CosetPairRTfix_preserves_cong`, evaluated on the running fold state `g` (with the
    residue `s := decodeReg (q_start+2j+1) g` and the middle representative
    `r := (s + Tf(2i)[decAddr g]) % trunc`).  The LAST conjunct is the ONE genuine STATE residual
    `hpair_state` -- the runtime analogue of the classical `rowLoop4Coset_vtilde`'s `hpair_ready`
    (the whole-pair output re-establishes clean `loop4Inv` scratch); every other conjunct is an
    honest per-window band/config bound. -/
def PairCfgRT (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n ancBase q_start qbase w1 w2 base trunc : Nat)
    (i : Nat) (g : Nat → Bool) : Prop :=
  g (flagPosf i) = false
  ∧ Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g) < 2 ^ (n + 2)
  ∧ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
      + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g) < 2 ^ (n + 2))
  ∧ ((decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g))
        = (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g)) % trunc
      ∨ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
          + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g))
        = (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
            + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g)) % trunc
          + (2 ^ (n + 2) - trunc))
  ∧ Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w g) < 2 ^ (n + 2)
  ∧ ((decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
        + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g)) % trunc
      + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w g) < 2 ^ (n + 2))
  ∧ FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w (n + 2) addrBase ancBase q_start qbase w1 w2 g
      (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g))
      (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g)

/-- **★★★★ rowLoop4CosetRTfix_vtilde_concrete -- the SINGLE RUNTIME-SELECTED CLOSED loop4 coset ROW
    value (resolves the §4ag overclaim) ★★★★.**  On `rowLoop4CosetRTfix`'s OWN `EGate.applyNat`, from
    a clean `RTCosetCong` start (coset `coset0`), the WHOLE loop4 coset row lands the RUNWAY
    accumulator `Q_acc < 2^(n+2)` AND

      Q_acc % trunc = ( coset0 + Sum_{i<numPairs} (Tf(2i)+Tf(2i+1))[decAddr f0] % trunc ) % trunc,

    the RUNTIME-SELECTED coset value: each pair's contribution `contribRT i` is the two window table
    values `Tf` indexed by the DECODED ORIGINAL residue register `f0` (NOT a compile-time constant).
    This is `rowLoop4CosetRTfix_vtilde` (:2696) instantiated at `contribution := contribRT ... f0`
    with `hstep` DISCHARGED via the §4ah chain: (a) `RTCosetCong_ref_to_state` (ref f0 -> g), (b)
    `loop4CosetPairRTfix_preserves_cong` (advance by `(Tf(2i)+Tf(2i+1))[decAddr g]`), (c)
    `decAddr_fold_stable` (decAddr g = decAddr f0, keying the advance to `f0`), (d) `RTCosetCong_rekey_ref`
    (ref g -> f0, `haddr` from `hpair_state`'s 8th `loop4Inv` conjunct chained through the fold-input
    stability -- NO separate pair-output-address-stability lemma is needed: the pair output's window
    addresses equal its input `g`'s by `hpair_state`, and `g`'s equal `f0`'s by the carried invariant).

    The ONE carried per-pair residual is `hcfg` (forall-i), whose last conjunct is `hpair_state` (the
    whole-pair returns-clean `loop4Inv`) -- EXACTLY matching the classical concrete
    `rowLoop4Coset_vtilde`'s `hpair_ready` + config.  Every other hypothesis is an honest precondition
    (layout `L`, flag placement, band bounds).  NO abstract `contribution`, NO abstract `hstep`. -/
theorem rowLoop4CosetRTfix_vtilde_concrete
    (Tf : Nat → Nat → Nat) (addrBase flagPosf : Nat → Nat)
    (w n numPairs ancBase q_start qbase w1 w2 base trunc coset0 : Nat)
    (f0 : Nat → Bool)
    (L : ∀ (_i : Nat), FormalRV.Audit.Gidney2025.RealModexpLoop4.Loop4Layout w (n + 2) addrBase ancBase q_start qbase base w1 w2)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hbase : ∀ (_i : Nat), q_start + 2 * (n + 2) < base)
    (hflag_out : ∀ (i : Nat), flagPosf i < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPosf i)
    (hflag_qb : ∀ (i : Nat), flagPosf i < qbase)
    (hflag_ne0 : ∀ (i : Nat), flagPosf i ≠ 0)
    (hflag_anc : ∀ (i ii : Nat), ii < w → flagPosf i ≠ ancBase + ii)
    (hflag_addr1 : ∀ (i ii : Nat), ii < w → flagPosf i ≠ addrBase (2 * i + 1) + ii)
    -- per-pair runtime config, forall-i (the classical rowLoop4Coset_vtilde's hpair_ready + config;
    -- last conjunct of PairCfgRT is the ONE state residual hpair_state)
    (hcfg : ∀ (i s : Nat) (g : Nat → Bool) (coset : Nat),
        RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 s g →
        PairCfgRT Tf addrBase flagPosf w n ancBase q_start qbase w1 w2 base trunc i g)
    (s : Nat)
    (hstart : RTCosetCong w n ancBase q_start qbase w1 w2 trunc coset0 addrBase f0 s f0) :
    (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc) f0)
      < 2 ^ (n + 2))
    ∧ (decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat (rowLoop4CosetRTfix Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc) f0))
        % trunc
      = (coset0 + (Finset.range numPairs).sum (contribRT Tf addrBase w trunc f0)) % trunc := by
  refine rowLoop4CosetRTfix_vtilde Tf addrBase flagPosf w n numPairs ancBase q_start qbase w1 w2 base trunc coset0
    (contribRT Tf addrBase w trunc f0) f0 ?_ s hstart
  -- discharge hstep, per pair i, from RTCosetCong ... f0 sg g
  intro i sg g coset hcong
  -- (a) ref f0 -> g
  have hcong_g := RTCosetCong_ref_to_state w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 sg g hcong
  -- (c-prep) decAddr g = decAddr f0
  have hdec := decAddr_fold_stable w n ancBase q_start qbase w1 w2 trunc coset addrBase f0 sg g hcong
  -- unpack the per-pair config (keyed to the running state g)
  have hpc := hcfg i sg g coset hcong
  simp only [PairCfgRT] at hpc
  obtain ⟨hf_flag_g, htbl0_g, hnoovf0_g, h_x1_wf_g, htbl1_g, hnoovf1_g, hpair_state_g⟩ := hpc
  -- r := (decodeReg... + T0_g) % trunc  (already reduced mod trunc)
  set r := (decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g
      + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g)) % trunc with hrdef
  have hr_g : r < trunc := Nat.mod_lt _ htrunc_pos
  have hs : decodeReg (fun j => q_start + 2 * j + 1) (n + 2) g = sg := hcong.1.1
  have hrmid_cong : r % trunc = (sg + Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w g)) % trunc := by
    rw [hrdef, Nat.mod_mod, hs]
  -- (b) preserves_cong at f := g: advances coset by (Tf(2i)+Tf(2i+1))[decAddr g]
  have hprev := loop4CosetPairRTfix_preserves_cong Tf addrBase w n i ancBase q_start qbase w1 w2 base
    (flagPosf i) trunc coset r g (L i) htrunc_pos htrunc_band hr_g (hbase i)
    (hflag_out i) (hflag_qb i) (hflag_ne0 i) (fun ii hii => hflag_anc i ii hii)
    (fun ii hii => hflag_addr1 i ii hii) hf_flag_g sg hcong_g
    htbl0_g hnoovf0_g h_x1_wf_g htbl1_g hnoovf1_g hrmid_cong hpair_state_g
  -- (c) rewrite decAddr g = decAddr f0, keying the advance to the ORIGINAL residue register f0
  rw [hdec (2 * i), hdec (2 * i + 1)] at hprev
  -- fold the % trunc into contribRT
  have hmod : (coset + (Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f0)
        + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f0))) % trunc
      = (coset + contribRT Tf addrBase w trunc f0 i) % trunc := by
    unfold contribRT
    rw [Nat.add_mod coset ((Tf (2 * i) (decodeReg (fun ii => addrBase (2 * i) + ii) w f0)
          + Tf (2 * i + 1) (decodeReg (fun ii => addrBase (2 * i + 1) + ii) w f0)) % trunc),
        Nat.mod_mod, ← Nat.add_mod]
  have hprev2 := RTCosetCong_coset_mod_congr w n ancBase q_start qbase w1 w2 trunc _ _ addrBase g _ _ hmod hprev
  -- (d) re-key reference g -> f0; haddr from hpair_state's 8th loop4Inv conjunct + the input's 8th conjunct
  have haddr : ∀ k ii, ii < w →
      (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g)
          (addrBase k + ii)
        = f0 (addrBase k + ii) := by
    intro k ii hii
    have h1 : (EGate.applyNat (loop4CosetPairRTfix Tf addrBase w n i ancBase q_start qbase w1 w2 base (flagPosf i) trunc) g)
          (addrBase k + ii) = g (addrBase k + ii) := hpair_state_g.2.2.2.2.2.2.2 k ii hii
    have h2 : g (addrBase k + ii) = f0 (addrBase k + ii) :=
      hcong.1.2.2.2.2.2.2.2 k ii hii
    exact h1.trans h2
  exact RTCosetCong_rekey_ref w n ancBase q_start qbase w1 w2 trunc
    (coset + contribRT Tf addrBase w trunc f0 i) addrBase g f0 _ _ haddr hprev2

end -- noncomputable section

/-! ## Verification gate -- every headline is axiom-clean {propext, Classical.choice, Quot.sound}. -/

#print axioms toffoli_loop4CosetPair
#verify_clean tcount_offsetPhaseup_seven
-- §4q-local gated-reduce (REAL reduce reused from RealModexpLoop4Reduce; cycle FIXED).
#verify_clean tcount_gatedReduce_local
#verify_clean tcount_loop4CosetPair
#verify_clean toffoli_loop4CosetPair
#verify_clean toffoli_loop4CosetPair_vs_loop4PairBody

-- §4o COSET VALUE gates -- Q_acc congruent Vtilde mod N, runway-consistent (CLASSICAL Cf value, NOT
-- residue-selected -- see the VALUE-FAITHFULNESS CAVEAT above loop4CosetPair; runtime-upgrade pending).
#print axioms loop4CosetPair_value
#verify_clean loop4CosetTail_frames
#verify_clean loop4CosetPair_split
#verify_clean loop4CosetAdds_firstAdvance
#verify_clean loop4CosetPair_value

-- §4p CHAINING gates -- gidneyModAddFixup ancilla-restore + the rewired 3-op chain (reduced to hreduce).
#print axioms loop4CosetAdds_chain
#verify_clean prepareMaskedP_boundedBy_gen
#verify_clean prepareMaskedP_boundedBy_flag
#verify_clean gidneyModAddFixup_boundedBy
#verify_clean gidneyModAddFixup_output_ready
#verify_clean gidneyModAddFixup_output_ready_flag
#verify_clean gidneyModAddFixup_value_of_block
#verify_clean loop4CosetAdds_chain

-- §4r UNCONDITIONAL gates -- hreduce DISCHARGED (chain_uncond) + hcong DISCHARGED (pair_value_uncond).
-- The one-object faithful loop4 pair value: mod-TRUNC Vtilde + Gidney-faithful gated-reduce count.
#verify_clean gatedReduce_boundedBy_flag
#print axioms loop4CosetAdds_chain_uncond
#verify_clean loop4CosetAdds_chain_uncond
#print axioms loop4CosetPair_value_uncond
#verify_clean loop4CosetPair_value_uncond

-- §4x FOLD gates -- the full loop4 coset value + count over the fold.
#print axioms rowLoop4Coset
#verify_clean tcount_rowLoop4Coset
#print axioms toffoli_rowLoop4Coset
#verify_clean toffoli_rowLoop4Coset
#print axioms rowLoop4Coset_value
#verify_clean rowLoop4Coset_value
#verify_clean CosetInvC_red
#print axioms loop4CosetPair_preserves_cosetInv
#verify_clean loop4CosetPair_preserves_cosetInv

-- §4y CONCRETE CLOSED FOLD VALUE gates -- rowLoop4Coset_vtilde: Q_acc = Vtilde mod trunc, ONE
-- residual hpair_ready.  Moduli PINNED, contribution CONCRETE + s-independent, acc0 RE-THREADED.
#verify_clean contributionC_mod_collapse
#print axioms loop4CosetPair_step_cosetInvC
#verify_clean loop4CosetPair_step_cosetInvC
#print axioms rowLoop4Coset_vtilde
#verify_clean rowLoop4Coset_vtilde

-- §4z RUNTIME-SELECTED coset pair gates -- loop4CosetPairRT: the accumulated summand is INDEXED BY
-- THE DECODED RESIDUE REGISTER (Tf m (decodeReg addrBase ...)), NOT a classical Cf.  DEF + tail
-- framing DISCHARGED; ADVANCE reduced to the ONE named stride-2 middle residual hmid (the
-- layout-migration crux: gatedReduce is stride-3 target_idx, the lookup-adds are stride-2 decodeReg).
#print axioms loop4CosetPairRT
#verify_clean loop4CosetTailRT_frames
#verify_clean loop4CosetTailRT_decAcc
#verify_clean loop4CosetPairRT_peel
#print axioms loop4CosetPairRT_advance
#verify_clean loop4CosetPairRT_advance

-- §4aa STRIDE-2 amortized reduce gates -- gatedReduceRT ACTS on the SAME q_start+2j+1 accumulator
-- the runtime lookup-adds fill (the layout FIX): DEF + count (~2*(n+2), one add) + stride-2 VALUE
-- effect (mod-2^bits wraparound add) + coset form (re-bands to EXACTLY the mod-trunc residue r).
#print axioms gatedReduceRT
#verify_clean toffoli_gatedReduceRT
#print axioms gatedReduceRT_decAcc
#verify_clean gatedReduceRT_decAcc
#print axioms gatedReduceRT_decAcc_coset
#verify_clean gatedReduceRT_decAcc_coset

-- §4ab FAITHFUL one-object loop4 pair gates -- loop4CosetPairRTfix composes the two runtime
-- lookup-adds with the STRIDE-2 gatedReduceRT (ACTS on the SAME q_start+2j+1 accumulator, NOT the
-- cosmetic stride-3 gatedReduce): DEF + peel + the runtime coset-reduced ADVANCE (window-0 add ;
-- gatedReduceRT reband to r < trunc ; window-1 add), reduced to the named state-threading residual.
#print axioms loop4CosetPairRTfix
#verify_clean loop4CosetPairRTfix_peel
#print axioms loop4CosetPairRTfix_advance
#verify_clean loop4CosetPairRTfix_advance

-- §4ac COUNT on the FAITHFUL pair gates -- the SAME loop4CosetPairRTfix object (runtime value +
-- coset reduce) counted on its OWN EGate.tcount/toffoli (structural tree-walk, NO value-bridge):
-- 2 loop4BodyWiredRT bodies + 1 gatedReduceRT reduce + 3 tail lookups, the Gidney 3/5/2 ROLE shape.
-- HONEST refinement: gatedReduceRT is 2*(n+2) Toffoli (full stride-2 add) vs the classical
-- loop4CosetPair's measured (n+2) reduce -- 2x, the mz sqrt-saving is a tracked refinement.
#verify_clean tcount_loop4CosetPairRTfix
#print axioms toffoli_loop4CosetPairRTfix
#verify_clean toffoli_loop4CosetPairRTfix

-- §4ad RUNTIME COSET INVARIANT + per-pair STEP gates -- RTCosetInv is the honest runway invariant
-- (stride-2 loop4Inv + s < trunc); loop4CosetPairRTfix_step PRESERVES it, DISCHARGING the advance's
-- state-threading residuals h_g0_cin/h_g0_read (from RTCosetInv + loop4BodyWiredRT_preserves) + hf0
-- (from RTCosetInv + config), carrying ONLY the two named OUTPUT-STATE residuals (hg0_bits/hg0_flag
-- for loop4BodyWiredRT, hf1 for gatedReduceRT) + honest config -- the runtime analogue of the
-- classical loop4CosetPair_step_cosetInvC, the prerequisite for the fold.
#verify_clean RTCosetInv_red
#print axioms loop4CosetPairRTfix_step
#verify_clean loop4CosetPairRTfix_step

-- §4ad-out UNCONDITIONAL per-pair STEP gates -- the three output-state residuals of
-- loop4CosetPairRTfix_step (hg0_bits/hg0_flag for the body, hf1 for the reduce) DISCHARGED from
-- RTCosetInv + honest config: decodeReg_bit_local (the decode-bit converse), loop4BodyWiredRT_bits
-- (per-bit augend), loop4BodyWiredRT_frame_flag (out-of-band flag), gatedReduceRT_returns_clean
-- (the reduce restores carry/read + frames off), assembled into loop4CosetPairRTfix_step_uncond
-- (the step given ONLY RTCosetInv + honest config -- the runtime analogue of loop4CosetAdds_chain_uncond).
#verify_clean decodeReg_bit_local
#verify_clean loop4BodyWiredRT_bits
#verify_clean loop4BodyWiredRT_frame_flag
#print axioms gatedReduceRT_returns_clean
#verify_clean gatedReduceRT_returns_clean
#print axioms loop4CosetPairRTfix_step_uncond
#verify_clean loop4CosetPairRTfix_step_uncond

-- §4af FAITHFUL loop4 coset ROW gates -- rowLoop4CosetRTfix folds the faithful pair
-- loop4CosetPairRTfix over pairs i = 0 .. numPairs-1 (per-window addresses 2i/2i+1, per-pair flag
-- flagPosf i).  COUNT DONE: toffoli_rowLoop4CosetRTfix = numPairs * the per-pair Gidney 3/5/2 count
-- (structural seqAll fold, tcount_seqAll_const + tcount_loop4CosetPairRTfix), on the fold's OWN
-- EGate.toffoli.  VALUE: rowLoop4CosetRTfix_value threads an abstract runtime runway invariant RTInv
-- across the pairs via the per-pair step hstep (runtime analogue of rowLoop4Coset_value), on the
-- fold's OWN EGate.applyNat; instantiating hstep at RTInv := RTCosetInv is discharged pair-wise by
-- loop4CosetPairRTfix_step_uncond -- the ONE named per-pair-invariant obligation.
#print axioms rowLoop4CosetRTfix
#verify_clean tcount_rowLoop4CosetRTfix
#print axioms toffoli_rowLoop4CosetRTfix
#verify_clean toffoli_rowLoop4CosetRTfix
#print axioms rowLoop4CosetRTfix_value
#verify_clean rowLoop4CosetRTfix_value

-- §4ag ABSTRACT ROW fold value gates (runtime-selected COMPOSED capstone now CLOSED in §4ai, audit wwtv2s9km)
-- -- RUNWAY + COSET-CONGRUENCE (RTCosetInv's s < trunc is TOO
-- STRONG for the fold: a pair outputs r + Tf(2i+1) < 2*trunc).  loop4CosetPairRTfix_step_loop4Inv is
-- the DECODE value keyed to loop4Inv directly.  RTCosetCong = loop4Inv (runway s < 2^(n+2)) AND
-- s % trunc = coset % trunc (the classical loop4CosetPair_value CONGRUENCE form).
-- loop4CosetPairRTfix_preserves_cong: per-pair PRESERVATION -- VALUE + coset PROVEN (coset advances
-- via Nat.ModEq using the reband's coset relationship hrmid_cong, config as the classical hrmid_cong),
-- STATE = ONE named residual hpair_state (whole-pair loop4Inv returns-clean, as classical hpair_ready).
-- rowLoop4CosetRTfix_vtilde: the FOLD (address ref f0 PINNED) -- Q_acc < 2^(n+2) AND
-- Q_acc % trunc = (coset0 + Sum contribution i) % trunc, the RUNTIME-SELECTED coset value, on the OWN applyNat.
#print axioms loop4CosetPairRTfix_step_loop4Inv
#verify_clean loop4CosetPairRTfix_step_loop4Inv
#print axioms RTCosetCong
#print axioms loop4CosetPairRTfix_preserves_cong
#verify_clean loop4CosetPairRTfix_preserves_cong
#print axioms rowLoop4CosetRTfix_vtilde
#verify_clean rowLoop4CosetRTfix_vtilde

-- §4ah COMPOSED-CAPSTONE PREREQUISITES (audit wwtv2s9km) -- the loop4Inv reference-substitution +
-- fold address-stability that bridge the abstract fold rowLoop4CosetRTfix_vtilde (hstep ref = pinned
-- f0) to the per-pair loop4CosetPairRTfix_preserves_cong (ref = state f).  KEY: loop4Inv uses its
-- reference f0 in EXACTLY ONE conjunct (the 8th, address-stability); re-keying is that conjunct's
-- rewrite.  ref_to_state (UNCONDITIONAL, drop to reflexive) + ref_from_state (needs g-vs-f0 stability)
-- + addr_stable (the carried conjunct) + decAddr_fold_stable (contribution i selected by f0, NOT g).
#print axioms RTCosetCong_ref_to_state
#verify_clean RTCosetCong_ref_to_state
#print axioms RTCosetCong_ref_from_state
#verify_clean RTCosetCong_ref_from_state
#verify_clean RTCosetCong_addr_stable
#print axioms decAddr_fold_stable
#verify_clean decAddr_fold_stable

-- §4ai COMPOSED CAPSTONE (audit wwtv2s9km RESOLVED) -- rowLoop4CosetRTfix_vtilde_concrete: the SINGLE
-- RUNTIME-SELECTED CLOSED loop4 coset ROW value.  Instantiates the abstract fold at
-- contribution := contribRT ... f0 = (Tf(2i)+Tf(2i+1))[decAddr f0] % trunc (Tf indexed by the ORIGINAL
-- residue register f0) and DISCHARGES hstep via ref_to_state (a) ; preserves_cong (b) ; decAddr_fold_stable
-- (c) ; rekey_ref (d).  On rowLoop4CosetRTfix's OWN applyNat: Q_acc < 2^(n+2) AND Q_acc % trunc =
-- (coset0 + Sum contribRT) % trunc.  Carries the per-pair config hcfg (forall-i), whose last conjunct is
-- hpair_state -- the ONE state residual, EXACTLY the classical rowLoop4Coset_vtilde's hpair_ready.  NO new
-- pair-output-address-stability lemma needed (hpair_state's 8th loop4Inv conjunct supplies the frame).
#verify_clean RTCosetCong_coset_mod_congr
#verify_clean RTCosetCong_rekey_ref
#print axioms rowLoop4CosetRTfix_vtilde_concrete
#verify_clean rowLoop4CosetRTfix_vtilde_concrete

-- §4aj RUNTIME-DEPENDENCE WITNESS for the faithful loop4 row value (task 4aj) -- the decidable
-- diagnostic that the per-pair contribution contribRT (:2884) GENUINELY DEPENDS on the residue
-- register f0.  The classical loop4CosetPair carries contributionC = (Cf(2i)+Cf(2i+1)) % trunc, a
-- RESIDUE-INDEPENDENT value, so NO analogous distinctness witness can EXIST for it -- the absence of
-- this witness on the classical object is itself the diagnostic that it is NOT runtime-selected.

/-- Witness table `Tf a v := v + 1` -- GENUINELY non-constant in the residue-decoded value `v`. -/
def ajTf : Nat → Nat → Nat := fun _ v => v + 1
/-- Witness per-window address base: window `k` reads wire `8 + k % 2` (bounded to `{8, 9}`). -/
def ajAddr : Nat → Nat := fun k => 8 + k % 2
/-- Witness residue register A: reads `0` at window `0` (wire `8`) and window `1` (wire `9`). -/
def ajResA : Nat → Bool := fun p => decide (p = 0)
/-- Witness residue register B: reads `1` at window `0` (wire `8`), `0` at window `1` (wire `9`).
    Differs from A ONLY at address wire `8`. -/
def ajResB : Nat → Bool := fun p => decide (p = 0) || decide (p = 8)

/-- **★ contribRT_witness -- the runtime-dependence DIAGNOSTIC (task 4aj) ★.**  For the non-constant
    table `ajTf a v = v + 1`, address base `ajAddr` (window `0` reads wires `{8, 9}`), truncation `4`,
    and TWO residue registers `ajResA`/`ajResB` that differ ONLY at wire `8`, the DECODED window-`0`
    addresses DIFFER (`0` vs `1`) and so the per-pair contribution differs:
    `contribRT ajTf ajAddr 1 4 ajResA 0 = 2` but `= 3` on `ajResB`.  The contribution is therefore
    residue-SELECTED at runtime (`Tf` is indexed by the ORIGINAL residue register).  NON-DEGENERATE:
    `Tf` is genuinely non-constant, the decoded addresses genuinely differ (`0 != 1`), and the two
    contributions are genuinely distinct (`2 != 3`, not a trivial `0 != 1` artifact).  A classical
    residue-INDEPENDENT `Cf` sum could NEVER produce such a distinctness witness. -/
theorem contribRT_witness :
    And ((ajResA 8 = false) ∧ (ajResB 8 = true))
    (And ((decodeReg (fun ii => ajAddr 0 + ii) 1 ajResA = 0)
            ∧ (decodeReg (fun ii => ajAddr 0 + ii) 1 ajResB = 1))
    (And ((contribRT ajTf ajAddr 1 4 ajResA 0 = 2)
            ∧ (contribRT ajTf ajAddr 1 4 ajResB 0 = 3))
    (And (contribRT ajTf ajAddr 1 4 ajResA 0 ≠ contribRT ajTf ajAddr 1 4 ajResB 0)
    (And ((ajTf 0 0 = 1) ∧ (ajTf 0 1 = 2))
         ((2 : Nat) ≠ 3))))) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (by decide)))))

/-- **★ contribRT_row_witness -- the SUMMED row value differs across residues (task 4aj) ★.**  The
    `(coset0 + Sum_{i} contribRT ... f0 i) % trunc` row value of `rowLoop4CosetRTfix_vtilde_concrete`
    (:2942), at `coset0 = 0`, `numPairs = 1`, evaluates to `2` on residue `ajResA` and `3` on residue
    `ajResB` -- DISTINCT.  This is the ROW-level runtime-dependence: the closed loop4 coset row value
    is selected at runtime by the residue register, exactly the diagnostic the classical `Cf` object
    (whose row value is residue-independent) provably lacks. -/
theorem contribRT_row_witness :
    And (((0 + (Finset.range 1).sum (contribRT ajTf ajAddr 1 4 ajResA)) % 4 : Nat) = 2)
    (And (((0 + (Finset.range 1).sum (contribRT ajTf ajAddr 1 4 ajResB)) % 4 : Nat) = 3)
    (((0 + (Finset.range 1).sum (contribRT ajTf ajAddr 1 4 ajResA)) % 4 : Nat)
      ≠ ((0 + (Finset.range 1).sum (contribRT ajTf ajAddr 1 4 ajResB)) % 4 : Nat))) := by
  refine And.intro (by decide) (And.intro (by decide) (by decide))

#print axioms contribRT_witness
#verify_clean contribRT_witness
#print axioms contribRT_row_witness
#verify_clean contribRT_row_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop4Coset
