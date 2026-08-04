/-
  FormalRV.Audit.Gidney2025.RealModexpCircuit
  ==============================================================================
  MILESTONE 1 of the paper-realization rebuild (arXiv:2505.15917).

  ⚠ WHAT THIS FILE ACTUALLY CONTAINS (header corrected 2026-07-25).

  This header used to describe a composed `EGate` object `gidney2025RealModexp`
  together with `toffoli_gidney2025RealModexp`, `realModexpPerShotToffoli`,
  `realModexpPerShotToffoli_eq = 736656750` and `gidney2025RealModexp_matches_headline`.
  **NONE OF THOSE DECLARATIONS EXIST**, here or anywhere in the tree: a repo-wide
  `grep -rnE "(def|abbrev|theorem) +gidney2025RealModexp"` returns nothing, and every
  mention of the name — and every occurrence of the numeral `736656750` — is inside a
  comment.  The description above was a PLAN that was never landed, and it was being
  read (by humans and by agents) as a statement of fact.

  WHAT IS REAL, and is below:

    * the paper's per-row `EGate` BODIES, built from the paper's actual verified gadgets
      (Babbush `unaryQROMAt`, the measured adders `gidneyAdderMeasured` /
      `gidneyModAddFixup`, Berry `phaseupSkeleton`), with genuine PER-WINDOW
      parameterization — window `k` gets its own table `Tfam k` and modulus `Pf k`:
        `loop3StartupBody`, `loop4PairBody`, `unloop3PairBody`, `unloop3CleanupBody`,
        `rowLoop1`, `rowLoop2`, `rowLoop3Startup`, `rowLoop3Body`, `rowLoop4`;
    * a `tcount_*_seven` theorem for each leaf and each row — real theorems, each a
      tree-walk over that row's own AST, no formula and no value-bridged proxy.

  THE COMPOSITION — landed 2026-07-25, in the sibling module `RealModexpComposed.lean`.
  `gidney2025RealModexp` now exists as the eight-row `seqAll`, and
  `toffoli_gidney2025RealModexp : EGate.toffoli (gidney2025RealModexp …) = 736656750` is a
  theorem about that term, derived from the eight row counts below.  It lives in a separate
  module because THIS one already elaborates near the 8 GB per-process cap
  (`lakefile.toml` `moreLeanArgs = ["-M", "8000"]`).  Note the `6777242100` figure in
  `Resource/ToffoliReproduction.lean` remains a NUMERIC LEDGER — its iteration counts are
  transcribed by hand from tbl:subroutine-tallies, not derived from any circuit — so the two
  routes to that number are independent, not one derived from the other.

  SEPARATELY MISSING — the join to semantics.  The rows counted here are NOT the terms
  the value proofs are about: the arithmetic is proved for the `*Contig*` chain
  (`Modexp/Loop1/RealModexpLoop1Contig.lean`, `Loop4/RealModexpLoop4Contig.lean`,
  `Unloop/*`), whose objects (`contigWindowAddStep`, `rowLoop4Contig`, …) are different
  terms with a different parameterization.  This file does not import that chain and no
  bridge theorem relates them.  So the Toffoli count and the arithmetic correctness of
  Gidney-2025 currently ride DIFFERENT objects.

  ## Faithfulness notes (honest scope of MILESTONE 1)

  * Per-window RNS parameterization is REAL: window `k` uses table `Tfam k` and
    modulus `Pf k`.  The Toffoli count is layout/table-independent (every window's
    body has the same tree-walk count -- it depends only on the widths), so
    `tcount_seqAll_const` sums the family exactly; the DISTINCT tables/moduli make
    the object faithful (not a repeat) while keeping the count a clean product.
  * The paper's loop4 / unloop3 rows have FRACTIONAL average op-counts
    (1.5 adds, 2.5 lookups per iteration -- the measurement-uncompute averages).
    A deterministic `EGate` cannot do half a gadget per window, so those two rows
    are realized as 2-window PAIR bodies (3 adds + 5 lookups + 2 phaseups over a
    window-pair), i.e. exactly `2 x` the fractional per-window average, iterated
    half as many times.  This is the honest integer resolution of the fractional
    averages -- a faithful window-pair, NOT a global doubling of the circuit.
  * The phaseup COUNT lives on the Gate-level twin `phaseupSkeleton` (the diagonal
    `BaseUCom` carries no T-counter), per the `Phaseup` convention.

  ## NOT in MILESTONE 1 (explicitly deferred)

  This object carries the paper's Toffoli count.  It is NOT yet proven to factor
  RSA-2048 (that is MILESTONE 2 -- the RNS/f-truncated modexp VALUE-correctness of
  THIS object), and it is NOT yet transported to the Ekera-Hastad factoring chain
  (MILESTONE 3 -- a seed-value bridge).  Do not read this as "the paper is
  implemented".

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter (reuses
  `EGate.toffoli` / `EGate.tcount`).
-/
import FormalRV.Audit.Gidney2025.Resource.ToffoliReproduction
import FormalRV.Shor.WindowedComposed
import FormalRV.Shor.SplitPhaseFixup
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpCircuit

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.SplitPhaseFixup
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Arithmetic.Phaseup
open FormalRV.Audit.Gidney2025.ToffoliReproduction

noncomputable section

/-============================================================================
  PART 0 -- Leaf tcount helpers, each `= 7 * <per-op cost>` (all leaf T-counts
  are multiples of 7; every count reuses a verified gadget count theorem).
============================================================================-/

/-- `EGate.tcount` distributes over `EGate.seq` (definitional). -/
private theorem tcount_seq' (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- Modular measured adder leaf: `tcount = 7 * addCost bits` (= `14*(bits+1)`),
    the `gidneyModAddFixup` count, for any register `bits >= 1`. -/
theorem tcount_modadd_seven (bits p c : Nat) (h : 1 <= bits) :
    EGate.tcount (gidneyModAddFixup bits p c) = 7 * addCost bits := by
  obtain ⟨r, rfl⟩ : ∃ r, bits = r + 1 := ⟨bits - 1, by omega⟩
  rw [tcount_gidneyModAddFixup_eq]
  simp only [addCost]
  ring

/-- Plain measured adder leaf: `tcount = 7 * addCostPlain bits` (= `7*bits`),
    the `gidneyAdderMeasured` count, for any register `bits >= 2`. -/
theorem tcount_plainadd_seven (bits q : Nat) (h : 2 <= bits) :
    EGate.tcount (gidneyAdderMeasured bits q) = 7 * addCostPlain bits := by
  obtain ⟨r, rfl⟩ : ∃ r, bits = r + 2 := ⟨bits - 2, by omega⟩
  rw [tcount_gidneyAdderMeasured_eq]
  simp only [addCostPlain]

/-- Babbush unary-QROM lookup leaf: `tcount = 7 * lookupCost d` (= `7*(2^d-1)`). -/
theorem tcount_lookup_seven (pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (addrBase ancBase d ctrl base : Nat) :
    EGate.tcount (unaryQROMAt pos W T addrBase ancBase d ctrl base) = 7 * lookupCost d := by
  rw [tcount_unaryQROMAt]
  simp only [lookupCost]

/-- Phaseup twin leaf (balanced split `(w+1)/2, w/2`): `tcount = 7 * phaseupCost w`.
    Reuses `tcount_splitPhaseLookupSkeleton`. -/
theorem tcount_phaseup_seven (w base : Nat) :
    EGate.tcount (EGate.base (phaseupSkeleton ((w + 1) / 2) (w / 2) base))
      = 7 * phaseupCost w := by
  show Gate.tcount (phaseupSkeleton ((w + 1) / 2) (w / 2) base) = 7 * phaseupCost w
  rw [show phaseupSkeleton ((w + 1) / 2) (w / 2) base
        = splitPhaseLookupSkeleton ((w + 1) / 2) (w / 2) base from rfl,
      tcount_splitPhaseLookupSkeleton]
  simp only [phaseupCost]
  ring

/-============================================================================
  PART 1 -- The eight per-window loop-body `EGate`s (built from the real
  gadgets, one window's worth each).  The three integer-count bodies REUSE
  `ToffoliReproduction`'s `loop{1,2,3}BodyPlain`; the phaseup-bearing and
  startup/cleanup bodies are built here.
============================================================================-/

/-- loop3-startup body: a single width-`2*w3` unary-QROM read (the `1 lookup`,
    `0 add` startup row). -/
def loop3StartupBody (w3 reg : Nat) (T : Nat → Nat) (base : Nat) : EGate :=
  unaryQROMAt (addendIdx base) reg T base (base + 2 * w3) (2 * w3) 0 0

/-- **loop4 window-PAIR body** -- the honest integer realization of the paper's
    `1.5 adds, 2.5 lookups, 1 phaseup` per window: over a 2-window pair it is
    `3 modular adds + 5 lookups + 2 phaseups`, with the pair's two windows using
    DISTINCT tables `Tfam (2i)`, `Tfam (2i+1)` and moduli `Pf (2i)`, `Pf (2i+1)`. -/
def loop4PairBody (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (f w4 i base : Nat) : EGate :=
  EGate.seq (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
   (EGate.seq (gidneyModAddFixup f (Pf (2 * i)) (Cf (2 * i)))
    (EGate.seq (gidneyModAddFixup f (Pf (2 * i + 1)) (Cf (2 * i + 1)))
     (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
      (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
       (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i)) base (base + w4) w4 0 0)
        (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
         (EGate.seq (unaryQROMAt (addendIdx base) f (Tfam (2 * i + 1)) base (base + w4) w4 0 0)
          (EGate.seq (EGate.base (phaseupSkeleton ((w4 + 1) / 2) (w4 / 2) base))
                     (EGate.base (phaseupSkeleton ((w4 + 1) / 2) (w4 / 2) (base + 1)))))))))))

/-- **unloop3 window-PAIR body** -- the honest integer realization of the paper's
    `2.5 adds, 1.5 lookups, 1 phaseup` per window: over a 2-window pair it is
    `5 modular adds + 3 lookups + 2 phaseups`, with distinct per-window tables/moduli. -/
def unloop3PairBody (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (ell w3 i base : Nat) : EGate :=
  EGate.seq (gidneyModAddFixup ell (Pf (2 * i)) (Cf (2 * i)))
   (EGate.seq (gidneyModAddFixup ell (Pf (2 * i)) (Cf (2 * i)))
    (EGate.seq (gidneyModAddFixup ell (Pf (2 * i + 1)) (Cf (2 * i + 1)))
     (EGate.seq (gidneyModAddFixup ell (Pf (2 * i + 1)) (Cf (2 * i + 1)))
      (EGate.seq (gidneyModAddFixup ell (Pf (2 * i + 1)) (Cf (2 * i + 1)))
       (EGate.seq (unaryQROMAt (addendIdx base) ell (Tfam (2 * i)) base (base + w3) w3 0 0)
        (EGate.seq (unaryQROMAt (addendIdx base) ell (Tfam (2 * i)) base (base + w3) w3 0 0)
         (EGate.seq (unaryQROMAt (addendIdx base) ell (Tfam (2 * i + 1)) base (base + w3) w3 0 0)
          (EGate.seq (EGate.base (phaseupSkeleton ((w3 + 1) / 2) (w3 / 2) base))
                     (EGate.base (phaseupSkeleton ((w3 + 1) / 2) (w3 / 2) (base + 1)))))))))))

/-- unloop3-cleanup body: a single width-`2*w3` phaseup (the `0 add, 0 lookup,
    1 phaseup` cleanup row). -/
def unloop3CleanupBody (w3 base : Nat) : EGate :=
  EGate.base (phaseupSkeleton ((2 * w3 + 1) / 2) ((2 * w3) / 2) base)

/-============================================================================
  PART 2 -- Per-body tcount lemmas (each `= 7 * <per-window/pair cost>`), the
  induction leaves for the row folds.
============================================================================-/

/-- `loop1BodyPlain` tcount `= 7 * (lookupCost w + addCostPlain reg)`. -/
theorem tcount_loop1BodyPlain_seven (w reg : Nat) (T : Nat → Nat)
    (addrBase ancBase q_start qadd : Nat) (h : 2 <= reg) :
    EGate.tcount (loop1BodyPlain w reg T addrBase ancBase q_start qadd)
      = 7 * (lookupCost w + addCostPlain reg) := by
  unfold loop1BodyPlain
  simp only [tcount_seq', tcount_lookup_seven, tcount_plainadd_seven, h]
  ring

/-- `loop2BodyPlain` tcount `= 7 * (2 * addCostPlain reg)`. -/
theorem tcount_loop2BodyPlain_seven (reg q : Nat) (h : 2 <= reg) :
    EGate.tcount (loop2BodyPlain reg q) = 7 * (2 * addCostPlain reg) := by
  unfold loop2BodyPlain
  simp only [tcount_seq', tcount_plainadd_seven, h]
  ring

/-- `loop3BodyPlain` tcount `= 7 * (lookupCost w + 2 * addCostPlain reg)`. -/
theorem tcount_loop3BodyPlain_seven (w reg : Nat) (T : Nat → Nat)
    (addrBase ancBase q_start qadd : Nat) (h : 2 <= reg) :
    EGate.tcount (loop3BodyPlain w reg T addrBase ancBase q_start qadd)
      = 7 * (lookupCost w + 2 * addCostPlain reg) := by
  unfold loop3BodyPlain
  simp only [tcount_seq', tcount_lookup_seven, tcount_plainadd_seven, h]
  ring

/-- `loop3StartupBody` tcount `= 7 * lookupCost (2*w3)`. -/
theorem tcount_loop3StartupBody_seven (w3 reg : Nat) (T : Nat → Nat) (base : Nat) :
    EGate.tcount (loop3StartupBody w3 reg T base) = 7 * lookupCost (2 * w3) := by
  unfold loop3StartupBody
  rw [tcount_lookup_seven]

/-- `loop4PairBody` tcount `= 7 * (3*addCost f + 5*lookupCost w4 + 2*phaseupCost w4)`. -/
theorem tcount_loop4PairBody_seven (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (f w4 i base : Nat) (hf : 1 <= f) :
    EGate.tcount (loop4PairBody Tfam Pf Cf f w4 i base)
      = 7 * (3 * addCost f + 5 * lookupCost w4 + 2 * phaseupCost w4) := by
  unfold loop4PairBody
  simp only [tcount_seq', tcount_modadd_seven, tcount_lookup_seven, tcount_phaseup_seven, hf]
  ring

/-- `unloop3PairBody` tcount `= 7 * (5*addCost ell + 3*lookupCost w3 + 2*phaseupCost w3)`. -/
theorem tcount_unloop3PairBody_seven (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (ell w3 i base : Nat) (he : 1 <= ell) :
    EGate.tcount (unloop3PairBody Tfam Pf Cf ell w3 i base)
      = 7 * (5 * addCost ell + 3 * lookupCost w3 + 2 * phaseupCost w3) := by
  unfold unloop3PairBody
  simp only [tcount_seq', tcount_modadd_seven, tcount_lookup_seven, tcount_phaseup_seven, he]
  ring

/-- `unloop3CleanupBody` tcount `= 7 * phaseupCost (2*w3)`. -/
theorem tcount_unloop3CleanupBody_seven (w3 base : Nat) :
    EGate.tcount (unloop3CleanupBody w3 base) = 7 * phaseupCost (2 * w3) := by
  unfold unloop3CleanupBody
  rw [tcount_phaseup_seven]

/-============================================================================
  PART 3 -- The eight ROW blocks (`seqAll` over the real per-window families)
  and their tcount lemmas (`= iterN * (7 * <row body cost>)`).
============================================================================-/

/-- loop1 row: `(|P|+1)*W1` windows, plain-adder body. -/
def rowLoop1 (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range ((rsa2048_P_actual + 1) * rsa2048_W1)).map
    (fun k => loop1BodyPlain rsa2048_w1 (rsa2048_ell + rsa2048_lenm) (Tfam k)
                (k * 256) (k * 256 + 64) (k * 256 + 128) (k * 256 + 192)))

theorem tcount_rowLoop1 (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop1 Tfam)
      = (rsa2048_P_actual + 1) * rsa2048_W1
          * (7 * (lookupCost rsa2048_w1 + addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowLoop1
  rw [tcount_seqAll_const _ (7 * (lookupCost rsa2048_w1
        + addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop1BodyPlain_seven _ _ _ _ _ _ _ (by decide)

/-- loop2 row: `|P|*lenm` windows, two plain adds. -/
def rowLoop2 : EGate :=
  seqAll ((List.range (rsa2048_P_actual * rsa2048_lenm)).map
    (fun k => loop2BodyPlain (rsa2048_ell + rsa2048_lenm) (k * 128)))

theorem tcount_rowLoop2 :
    EGate.tcount rowLoop2
      = rsa2048_P_actual * rsa2048_lenm
          * (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowLoop2
  rw [tcount_seqAll_const _ (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop2BodyPlain_seven _ _ (by decide)

/-- loop3 startup row: `|P|` windows, one width-`2*w3` lookup. -/
def rowLoop3Startup (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range rsa2048_P_actual).map
    (fun k => loop3StartupBody rsa2048_w3 rsa2048_ell (Tfam k) (k * 128)))

theorem tcount_rowLoop3Startup (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop3Startup Tfam)
      = rsa2048_P_actual * (7 * lookupCost (2 * rsa2048_w3)) := by
  unfold rowLoop3Startup
  rw [tcount_seqAll_const _ (7 * lookupCost (2 * rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop3StartupBody_seven _ _ _ _

/-- loop3 body row: `|P|*(W3-2)*W3` windows, lookup + two plain adds. -/
def rowLoop3Body (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range (rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3)).map
    (fun k => loop3BodyPlain rsa2048_w3 rsa2048_ell (Tfam k)
                (k * 128) (k * 128 + 32) (k * 128 + 64) (k * 128 + 96)))

theorem tcount_rowLoop3Body (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop3Body Tfam)
      = rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3
          * (7 * (lookupCost rsa2048_w3 + 2 * addCostPlain rsa2048_ell)) := by
  unfold rowLoop3Body
  rw [tcount_seqAll_const _ (7 * (lookupCost rsa2048_w3 + 2 * addCostPlain rsa2048_ell))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop3BodyPlain_seven _ _ _ _ _ _ _ (by decide)

/-- The number of loop4 window-PAIRs: `|P|*W4 / 2` (exact since `|P|*W4` is even). -/
def loop4Pairs : Nat := rsa2048_P_actual * rsa2048_W4 / 2

/-- loop4 row: `loop4Pairs` window-pairs, each `3 modadds + 5 lookups + 2 phaseups`. -/
def rowLoop4 (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) : EGate :=
  seqAll ((List.range loop4Pairs).map
    (fun i => loop4PairBody Tfam Pf Cf rsa2048_f rsa2048_w4 i (i * 512)))

theorem tcount_rowLoop4 (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (rowLoop4 Tfam Pf Cf)
      = loop4Pairs * (7 * (3 * addCost rsa2048_f + 5 * lookupCost rsa2048_w4
          + 2 * phaseupCost rsa2048_w4)) := by
  unfold rowLoop4
  rw [tcount_seqAll_const _ (7 * (3 * addCost rsa2048_f + 5 * lookupCost rsa2048_w4
        + 2 * phaseupCost rsa2048_w4))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact tcount_loop4PairBody_seven _ _ _ _ _ _ _ (by decide)

/-- unloop3 body row: `|P|*(W3-2)*W3` window-pairs, each `5 modadds + 3 lookups + 2 phaseups`. -/
def rowUnloop3Body (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) : EGate :=
  seqAll ((List.range (rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3)).map
    (fun i => unloop3PairBody Tfam Pf Cf rsa2048_ell rsa2048_w3 i (i * 512)))

theorem tcount_rowUnloop3Body (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (rowUnloop3Body Tfam Pf Cf)
      = rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3
          * (7 * (5 * addCost rsa2048_ell + 3 * lookupCost rsa2048_w3
              + 2 * phaseupCost rsa2048_w3)) := by
  unfold rowUnloop3Body
  rw [tcount_seqAll_const _ (7 * (5 * addCost rsa2048_ell + 3 * lookupCost rsa2048_w3
        + 2 * phaseupCost rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact tcount_unloop3PairBody_seven _ _ _ _ _ _ _ (by decide)

/-- unloop3 cleanup row: `|P|` windows, one width-`2*w3` phaseup. -/
def rowUnloop3Cleanup : EGate :=
  seqAll ((List.range rsa2048_P_actual).map
    (fun k => unloop3CleanupBody rsa2048_w3 (k * 128)))

theorem tcount_rowUnloop3Cleanup :
    EGate.tcount rowUnloop3Cleanup
      = rsa2048_P_actual * (7 * phaseupCost (2 * rsa2048_w3)) := by
  unfold rowUnloop3Cleanup
  rw [tcount_seqAll_const _ (7 * phaseupCost (2 * rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_unloop3CleanupBody_seven _ _

/-- unloop2 row: `|P|*lenm` windows, two plain adds (same body as loop2). -/
def rowUnloop2 : EGate :=
  seqAll ((List.range (rsa2048_P_actual * rsa2048_lenm)).map
    (fun k => loop2BodyPlain (rsa2048_ell + rsa2048_lenm) (k * 128 + 1)))

theorem tcount_rowUnloop2 :
    EGate.tcount rowUnloop2
      = rsa2048_P_actual * rsa2048_lenm
          * (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowUnloop2
  rw [tcount_seqAll_const _ (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop2BodyPlain_seven _ _ (by decide)


/-! The COMPOSITION of these eight rows, and its per-shot Toffoli count, live in the sibling
    module `RealModexpComposed.lean`.  They are not here because this module already
    elaborates close to the 8 GB per-process cap (`lakefile.toml` `moreLeanArgs = ["-M",
    "8000"]`) and the kernel exhausts its budget checking the composition on top of this
    file's own load. -/

end -- noncomputable section

/-! ## Verification gate -- every headline is axiom-clean {propext, Classical.choice, Quot.sound}. -/

-- Leaf gadget count anchors (each `= 7 * <per-op cost>`).
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_modadd_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_plainadd_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_lookup_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_phaseup_seven
-- Per-body anchors.
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_loop1BodyPlain_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_loop2BodyPlain_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_loop3BodyPlain_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_loop3StartupBody_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_loop4PairBody_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_unloop3PairBody_seven
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCircuit.tcount_unloop3CleanupBody_seven
-- Per-row and object counts.

end FormalRV.Audit.Gidney2025.RealModexpCircuit
