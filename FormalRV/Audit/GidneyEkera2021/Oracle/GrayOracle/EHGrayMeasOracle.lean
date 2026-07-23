/-
  FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle
  ════════════════════════════════════════════════════════════════════════════
  G5 PART D — the MEASUREMENT-UNCOMPUTE (single-read) EH two-base modexp oracle, and its EXACT
  Toffoli count = GE2021's marquee `2^w + 2n` per-lookup STRUCTURE (~2.55×10⁹ at RSA-2048).

  ── What this file builds ─────────────────────────────────────────────────────────────────────
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas` is the measured twin of the reversible Gray
  oracle `EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray`.  It is IDENTICAL layer for
  layer, with ONE change at the base lookup-add site: instead of the reversible
  `lookupAddAtOf_Gray = read ; add ; RE-READ` (two reversible Gray reads, Bennett uncompute), it uses

      `lookupAddAtOf_GrayMeas = babbushReadInPlace ; add ; mzList-release`

  — ONE Babbush merged-AND unary-iteration read (`babbushReadInPlace`, `2^w − 1` Toffoli, its AND
  ancillas measure-uncomputed) and a MEASUREMENT-based release of the word register in place of the
  second reversible read.  This is GE2021's own construction (main.tex:594,706,712): one read + a
  measurement-based uncompute, both dominated by the single `≈ 2^w` read.

  ── The COUNT (this file's deliverable) ───────────────────────────────────────────────────────
  Through the SHARED EGate count API (`EGate.tcount` / `EGate.toffoli`, MeasUncompute.lean:56,62)
  and the shared leaf lemmas (`tcount_babbushReadInPlace`, `tcount_cuccaro_n_bit_adder_full`,
  `tcount_mzList`, `tcount_copyWindowAt`, `tcount_accYSwap`) — NO paper-local counter, no ℚ formula —
  the same-object Toffoli count is

      toffoli(GrayMeas oracle) = (nY+nX) · 2·mulNumWin · ( (2^(wEmax+wMmax) − 1) + 2·bits ),

  the paper's per-lookup-add `2^(g_exp+g_mul) + 2n` STRUCTURE with a SINGLE read (the `2^w−1` Babbush
  term) + the `2·bits = 2n` Cuccaro addition.  This is a FACTOR-4 reduction on the read term vs the
  reversible Gray oracle's `4·(2^w−1) + 2·bits`: ONE Babbush read (`2^w−1`) replaces TWO reversible Gray
  reads (`2·(2^w−1)` each), i.e. half as many reads AND each half the cost.  At GE2021's RSA-2048 schedule
  (`wEmax=wMmax=5`, `ℓ=1003`, `m=1023`, `bits=2048`; GE2021Params.lean) it evaluates to

      2 547 931 060  ≈ 2.55×10⁹ Toffoli   (the paper's marquee ~2.58×10⁹, matched to leading order).

  ── HONESTY: does this EXACT count RIDE a semantic success theorem?  NO — count-only weld. ──────
  The reversible Gray oracle's success + `2^w` SCALING are ALREADY welded
  (`EHGrayCapstone.ehMul_from_zero_prepScratch_success_concrete_Gray`,
  `EHGrayOraclePaperWeld`).  This file adds the EXACT single-read CONSTANT, but on the MEASURED object
  the from-|0…0⟩ success bound is NOT (yet) transported, for reasons that are structural, not
  cosmetic (see the `§ PART B RESIDUAL` note at the bottom):

    (1) The success capstone lives entirely at the UNITARY (`uc_eval`, pure-state `prob_partial_meas`)
        level — the Gray oracle is a `Gate`.  This measured oracle is an `EGate` (a DENSITY channel,
        `c_eval`); transporting success needs a density-level lift of the WHOLE from-|0…0⟩ pipeline
        (init·oracle·bit-reverse·QFT·`prob_partial_meas`), which does not exist in the repo.

    (2) The count object's release is `mzList` (Z-basis measure-clear) which provably DECOHERES a
        superposition whose word is entangled with the QPE phase (`eGate_toCom_basis` lifts only
        BASIS states, not superpositions) — so THIS object cannot carry the bound.  The
        coherence-PRESERVING release is Gidney's X-basis-measure + phase fixup, whose channel-equality
        to a reversible re-read on arbitrary (incl. entangled) superpositions IS proven — the keystone
        `MeasuredCoherentUncompute.measUncompute_eq_reread_on_loaded` — but that fixup carries its own
        Toffoli cost, so it is a DIFFERENT object from the exact-count one built here.

  Therefore: the EXACT ~2.55×10⁹ single-read Toffoli count is proven on the literal measured oracle
  (this file), and the density success transfer is the ONE named residual.  We do NOT claim the exact
  constant rides a success theorem.  The reversible-Gray success + `2^w`-scaling weld stand regardless.

  Kernel-clean; every finished theorem `#verify_clean`.  No `sorry`, `native_decide`, or new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOracle
import FormalRV.Shor.MeasUncompute
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV
  numWindows widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHOracleTCount (tcount_copyWindowAt)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount)

/-! ## §0. The shared EGate fold-count helper (a public copy of the `Gate` fold-count pattern
`WindowedCircuit.tcount_foldl_seq_const`, lifted to `EGate.tcount`).  It is a generic
`EGate.tcount`-of-a-`List.foldl` lemma — NOT a paper-local counter. -/

/-- T-count of a left-fold of measured `EGate` steps, each of the SAME constant T-count `c`: `n·c`.
    The `EGate` analogue of `WindowedCircuit.tcount_foldl_seq_const`. -/
theorem tcount_egate_foldl_const (step : Nat → EGate) (c : Nat)
    (hc : ∀ j, EGate.tcount (step j) = c) :
    ∀ n, EGate.tcount
        ((List.range n).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I)) = n * c := by
  intro n
  induction n with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsplit : EGate.tcount
          (EGate.seq ((List.range k).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
            (step k))
          = EGate.tcount ((List.range k).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
            + EGate.tcount (step k) := rfl
      rw [hsplit, ih, hc k]; ring

/-! ## §1. The MEASURED single-read lookup-add — the one change vs the reversible Gray base. -/

/-- **Measured lookup-add**: ONE `babbushReadInPlace` (Babbush merged-AND unary-iteration read,
    `2^w − 1` Toffoli, AND-ancillas measure-uncomputed) into the addend, the adder, then a MEASUREMENT
    release (`mzList`) of the word — in place of the reversible Gray base's SECOND read.  Same
    `ulookup_*` layout (`babbushReadInPlace_selects` ≡ `grayLookupReadAt_selects`), so it is a genuine
    drop-in; the read term is `2^w − 1` — ONE Babbush read, a QUARTER of the Gray base's two-read
    `4·(2^w − 1)`. -/
def lookupAddAtOf_GrayMeas (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) : EGate :=
  EGate.seq (EGate.seq (babbushReadInPlace w (A.addendIdx q_start) W T)
                       (EGate.base (A.circuit bits q_start)))
            (mzList ((List.range W).map (A.addendIdx q_start)))

/-- The measured lookup-add T-count = ONE Babbush read (`7·(2^w − 1)`) + the adder + the T-free
    measurement release. -/
theorem tcount_lookupAddAtOf_GrayMeas (A : Adder) (w W : Nat) (T : Nat → Nat) (bits q_start : Nat) :
    EGate.tcount (lookupAddAtOf_GrayMeas A w W T bits q_start)
      = 7 * (2 ^ w - 1) + Gate.tcount (A.circuit bits q_start) := by
  rw [lookupAddAtOf_GrayMeas]
  simp only [EGate.tcount, tcount_babbushReadInPlace, tcount_mzList, Nat.add_zero]

/-! ## §2. Level 1 — the window STEP (measured lookup-add; the four copies wrapped as `EGate.base`). -/

/-- Measured window step: `EGate.base copyMul ; EGate.base copyExp ; measured lookup-add ;
    EGate.base copyExp ; EGate.base copyMul` — `EHGrayOracle.expWindowStepOfAtMul_Gray` with the
    measured base and the (Toffoli-free) copies embedded. -/
def expWindowStepOfAtMul_GrayMeas (A : Adder) (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) : EGate :=
  EGate.seq (EGate.seq (EGate.seq (EGate.seq
    (EGate.base (copyWindowAt wMj (yBase + jOff) 0 0))
    (EGate.base (copyWindowAt wk (eBase + eOff) 0 wMj)))
    (lookupAddAtOf_GrayMeas A (wEmax + wMmax) bits T bits q_start))
    (EGate.base (copyWindowAt wk (eBase + eOff) 0 wMj)))
    (EGate.base (copyWindowAt wMj (yBase + jOff) 0 0))

/-- Per mul-window STEP T-count (cuccaro): four T-free copies + one measured lookup-add. -/
theorem tcount_expWindowStepOfAtMul_GrayMeas (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) :
    EGate.tcount
        (expWindowStepOfAtMul_GrayMeas cuccaroAdder wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff)
      = 7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits := by
  rw [expWindowStepOfAtMul_GrayMeas]
  simp only [EGate.tcount, tcount_copyWindowAt, Nat.zero_add, Nat.add_zero]
  rw [tcount_lookupAddAtOf_GrayMeas,
      show cuccaroAdder.circuit bits q_start = cuccaro_n_bit_adder_full bits q_start from rfl,
      tcount_cuccaro_n_bit_adder_full]

/-! ## §3. Level 2 — the window PASS (fold of `numWin` measured steps). -/

/-- Measured window pass: fold of `numWin` measured window steps (seed `EGate.base Gate.I`). -/
noncomputable def expWindowPassOfAtMul_GrayMeas (A : Adder) (wEmax wMmax wk bits : Nat)
    (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff numWin : Nat) : EGate :=
  (List.range numWin).foldl
    (fun G j => EGate.seq G
      (expWindowStepOfAtMul_GrayMeas A wEmax wMmax wk ((mulWidths bits wMmax) j) (Tfam j) bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))) (EGate.base Gate.I)

theorem tcount_expWindowPassOfAtMul_GrayMeas (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase eBase eOff numWin : Nat) :
    EGate.tcount
        (expWindowPassOfAtMul_GrayMeas cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin)
      = numWin * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [expWindowPassOfAtMul_GrayMeas]
  exact tcount_egate_foldl_const
    (fun j => expWindowStepOfAtMul_GrayMeas cuccaroAdder wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j)
      bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))
    (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)
    (fun j => tcount_expWindowStepOfAtMul_GrayMeas wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j) bits
      q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j)) numWin

/-- The reduced forward measured pass has `mulNumWin bits wMmax` mul-windows. -/
noncomputable def ehWindowPassReducedAtMul_GrayMeas (A : Adder) (wEmax wMmax wk g_k N bits eOff : Nat) : EGate :=
  expWindowPassOfAtMul_GrayMeas A wEmax wMmax wk bits
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk)
    (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + A.span bits)
    (1 + 2 * (wEmax + wMmax) + A.span bits + bits) eOff (mulNumWin bits wMmax)

theorem tcount_ehWindowPassReducedAtMul_GrayMeas (wEmax wMmax wk g_k N bits eOff : Nat) :
    EGate.tcount (ehWindowPassReducedAtMul_GrayMeas cuccaroAdder wEmax wMmax wk g_k N bits eOff)
      = mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [ehWindowPassReducedAtMul_GrayMeas, tcount_expWindowPassOfAtMul_GrayMeas]

/-! ## §4. Level 3 — the in-place window (forward measured pass ; acc↔y swap ; inverse measured pass). -/

noncomputable def ehWindowInPlaceReducedAtMul_GrayMeas (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (ehWindowPassReducedAtMul_GrayMeas cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k))
      (EGate.base (accYSwap cuccaroAdder (wEmax + wMmax) bits)))
    (expWindowPassOfAtMul_GrayMeas cuccaroAdder wEmax wMmax (w k) bits
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
        (prefixW (mulWidths bits wMmax) j) (w k)) (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))

theorem tcount_ehWindowInPlaceReducedAtMul_GrayMeas (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) :
    EGate.tcount (ehWindowInPlaceReducedAtMul_GrayMeas wEmax wMmax bits g_k g_kinv N w k)
      = 2 * mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits) := by
  rw [ehWindowInPlaceReducedAtMul_GrayMeas]
  simp only [EGate.tcount, tcount_accYSwap, Nat.add_zero]
  rw [tcount_ehWindowPassReducedAtMul_GrayMeas, tcount_expWindowPassOfAtMul_GrayMeas]
  ring

/-! ## §5. Level 4 — the outer fold over exponent windows. -/

noncomputable def ehWindowInPlaceReducedFoldAtMul_GrayMeas (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) : EGate :=
  (List.range t).foldl
    (fun G k => EGate.seq G
      (ehWindowInPlaceReducedAtMul_GrayMeas wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k))
    (EGate.base Gate.I)

theorem tcount_ehWindowInPlaceReducedFoldAtMul_GrayMeas (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    EGate.tcount (ehWindowInPlaceReducedFoldAtMul_GrayMeas wEmax wMmax bits N t w gSchedule ginvSchedule)
      = t * (2 * mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)) := by
  rw [ehWindowInPlaceReducedFoldAtMul_GrayMeas]
  exact tcount_egate_foldl_const
    (fun k => ehWindowInPlaceReducedAtMul_GrayMeas wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k)
    (2 * mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits))
    (fun k => tcount_ehWindowInPlaceReducedAtMul_GrayMeas wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k) t

/-! ## §6. The MEASURED two-base EH modexp oracle + its exact same-object count. -/

/-- **★ The measurement-uncompute (single-read) two-base EH modexp oracle** — the measured twin of
    `EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray`, differing ONLY in the base lookup-add
    (single Babbush read + measurement release vs two reversible Gray reads). -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : EGate :=
  ehWindowInPlaceReducedFoldAtMul_GrayMeas wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★★★ THE SAME-OBJECT T-COUNT of the literal MEASURED oracle** via the shared `EGate.tcount` API:
    `(nY+nX)` exponent windows × 2 passes × `mulNumWin` mul-windows × (`7·(2^w − 1)` ONE-read T +
    `14·bits` Cuccaro-add T). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_tcount
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    EGate.tcount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits)) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas, tcount_ehWindowInPlaceReducedFoldAtMul_GrayMeas]

/-- **★ Toffoli count** = `tcount / 7`, exact since the whole T-count is `7·`.  The paper's per-lookup
    `2^(g_exp+g_mul) + 2n` STRUCTURE with a SINGLE read `(2^(wEmax+wMmax) − 1)` + `2·bits = 2n`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    EGate.toffoli
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * ((2 ^ (wEmax + wMmax) - 1) + 2 * bits)) := by
  unfold EGate.toffoli
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_tcount,
      show (nY + nX) * (2 * mulNumWin bits wMmax
              * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits))
          = 7 * ((nY + nX) * (2 * mulNumWin bits wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * bits))) from by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-! ## §7. The measured oracle does ONE read where the reversible Gray oracle does TWO
(a factor-4 reduction on the read term: `2^w − 1` vs `4·(2^w − 1)`). -/

/-- **★ The measured single-read oracle is strictly cheaper than the reversible Gray double-read
    oracle** at every schedule: same window count + same Cuccaro addition, but the read term is
    `(2^w − 1)` (one Babbush read) vs `4·(2^w − 1)` (two reversible Gray reads). -/
theorem eh_oracle_GrayMeas_toffoli_le_Gray
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    EGate.toffoli
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      ≤ toffoliCount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli,
      ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount]
  gcongr
  omega

/-! ## §8. CONCRETE — the exact Toffoli count at the N=143 smoke witness and the RSA-2048 schedule. -/

/-- Concrete measured T-count at the N=143 witness (same schedule as `EHGrayOracle`'s witness):
    `2·(2·28·(7·63 + 14·28)) = 93 296` T (vs the reversible Gray `241 472` T — one fewer read). -/
theorem eh_oracle_GrayMeas_tcount_witness :
    EGate.tcount (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 93296 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_tcount]
  unfold mulNumWin numWindows
  norm_num

/-- Concrete measured Toffoli count at the N=143 witness: `93 296 / 7 = 13 328` Toffoli
    (vs the reversible Gray `34 496` — the single-read saving). -/
theorem eh_oracle_GrayMeas_toffoli_witness :
    EGate.toffoli (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 13328 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli]
  unfold mulNumWin numWindows
  norm_num

/-- **★★★ THE MARQUEE NUMBER — the exact measured (single-read) Toffoli count at GE2021's RSA-2048
    canonical schedule** (`wEmax=wMmax=5`, `ℓ=1003`, `m=1023`, `bits=n=2048`; GE2021Params.lean):

        (numWindows 1003 5 + numWindows 2026 5) · 2·(numWindows 2048 5) · ((2^10 − 1) + 2·2048)
      = 607 · 820 · 5119
      = 2 547 931 060  ≈ 2.55×10⁹ Toffoli.

    The count is INDEPENDENT of the modulus `N` and the (inverse) generators, so it holds for every
    RSA-2048 instance.  This is GE2021's marquee ~2.58×10⁹ lookup-add Toffoli headline (main.tex:706),
    matched to leading order — the SINGLE-read measurement-uncompute constant, a FACTOR-4 reduction on
    the read term (ONE `2^w−1` Babbush read replacing the Gray oracle's two `2·(2^w−1)` reads).  (The
    paper's exact 2.58×10⁹ additionally folds ~cm coset-padding bits into `bits` and sub-leading
    QFT/mod-reduce terms; the dominant lookup-add count is this.  The reversible Gray oracle's own count
    is ~4.08×10⁹ — its read term `4·(2^w−1)` here exceeds the addition, so the single read is the win.) -/
theorem eh_oracle_GrayMeas_toffoli_rsa2048 (N g ginv y_inv y_inv_inv : Nat) :
    EGate.toffoli (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas 5 5 2048 N
        (widthsOf 1003 5) (widthsOf 2026 5) (numWindows 2026 5) (numWindows 1003 5)
        g ginv y_inv y_inv_inv) = 2547931060 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli]
  unfold mulNumWin numWindows
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_egate_foldl_const
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_lookupAddAtOf_GrayMeas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_expWindowStepOfAtMul_GrayMeas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_expWindowPassOfAtMul_GrayMeas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_ehWindowInPlaceReducedAtMul_GrayMeas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.tcount_ehWindowInPlaceReducedFoldAtMul_GrayMeas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_tcount
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_toffoli_le_Gray
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_tcount_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_toffoli_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_toffoli_rsa2048

/-! ## § PART B RESIDUAL — the ONE named coherence bridge, honestly.

  STEP-0 VERDICT (entangled prefix).  The keystone
  `MeasuredCoherentUncompute.measUncompute_eq_reread_on_loaded` is stated on an ARBITRARY superposition
  `∑_{i∈s} α_i |g_i⟩` over an arbitrary index set `ι` with ALL coherences `|g_i⟩⟨g_j|` preserved, so a
  QPE-phase-ENTANGLED address (`ι` ranging over (phase, address) pairs) is handled with no new lemma —
  entanglement per se is NOT the blocker, and the chaining engines `physUncompute_after_prefix` /
  `conj_after_prefix` compose it past a unitary prefix.  So the density transfer AT THE UNCOMPUTE ATOM
  is a bounded density-lift, NOT a new coherence bridge.

  WHY PART B IS NONETHELESS A GENUINE MULTI-ROUND BUILD (not faked here):
    • The from-|0…0⟩ success capstone is entirely at the UNITARY level (`uc_eval`, pure-state
      `prob_partial_meas`; see `EHGrayCapstone.ehMul_from_zero_prepScratch_success_concrete_Gray`).
      This measured oracle is an `EGate` DENSITY channel; transporting success requires lifting the
      WHOLE from-|0…0⟩ pipeline (init·oracle·bit-reverse·QFT·`prob_partial_meas`) to `c_eval`/ρ — a
      density pipeline that does not exist in the repo.
    • The EXACT-count object built here releases with `mzList` (Z-basis), which provably DECOHERES the
      QPE-entangled word (`eGate_toCom_basis` lifts BASIS states only, not superpositions).  The
      coherence-PRESERVING release is Gidney's X-measure + phase fixup (the keystone's
      `measWordUncompute`), a DIFFERENT object carrying its own Toffoli cost — so the exact-count
      object and the success-preserving object are not the same gate.  Uniting them needs the
      O(√(2^w)) split fixup (`SplitPhaseFixup`, `PhaseLookupFixup` §7 explicitly declines to claim its
      coherence at the √ cost) + the Babbush read's internal-ancilla-mz coherence-transparency
      (`MeasuredBabbushRead` is value-level only).

  LEVER: `MeasuredCoherentUncompute.measUncompute_eq_reread_on_loaded` (+ the chaining engines) is the
  coherence keystone; the residual is (i) the density-pipeline lift and (ii) the √-split
  coherence-preserving release at the Babbush layout.  Until both land, this file's ~2.55×10⁹ is the
  count-only weld: an EXACT single-read Toffoli count on the literal measured oracle, NOT a count that
  rides a semantic success theorem.  The reversible-Gray success + `2^w`-scaling weld stand regardless.
-/

end FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle
