/-
  FormalRV.Audit.Gidney2025.CleanCanonSeed
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: OUR-NATIVE canonical seed input
  for the CLEAN oracle `ourSelectEHModexpFullRevFoldOf`.

  ## WHY OUR-native (not EH's `selectTruncSeedInput`)

  `CleanReadout.lean`'s PIECE 2 reported PRECISELY that EH's `selectTruncSeedInput`
  is INCOMPATIBLE with OUR clean oracle: its `gidney25Input` register layout does NOT
  match OUR `FoldInv` layout (`dlogBase`/`qResBase`/`cuccaroAdder.addendIdx`/`inBlock
  (1+2*(w3+w3)) (2*bits3+1)`/`expMulInputOf cuccaroAdder ...`).  So we build an
  OUR-NATIVE seed that IS a `FoldInv`-clean base state -- literally carrying a
  canonical `FoldInv ... 0 base0` witness on the INTERNAL modexp registers -- with
  the branch exponent `e` OR'd into the exponent register `[eBase, eBase+ellm)` and
  the Q_result seed `s` written into the (HIGH) accumulator band `[accBase,
  accBase+(nn+1))`.

  ## THE KEY LAYOUT INSIGHT

  `FoldInv` (`RealModexpOverPrimesFoldValue.FoldInv`) constrains ONLY the internal
  modexp registers: `ContigWindowInv` at `dlogBase`/`addBase`/`ancBase`/`addrBase`/
  `yBase`, the Q_result band `[accBase, accBase+(nn+1)) = accResult`, the Q_residue
  high band `qResBase`, the loop4 scratch (`ancBase4`/`addBase4`/`addrBase4`/
  `flagPos4`), and the loop3 block (`expMulInputOf`, `cuccaroAdder.addendIdx`,
  `inBlock (1+2*(w3+w3)) ...`).  It does NOT touch the exponent register `[eBase,
  eBase+ellm)` (the selectGate control) NOR the scratch band `[scratch, scratch+ellm)`.

  So OUR seed = (a carried canonical `FoldInv`-witness `base0` on the internal
  registers) with:
    * the exponent `e` written into `[eBase, eBase+ellm)`  (the selectGate control),
    * the seed `s` written into `[accBase, accBase+(nn+1))` (the Q_result band),
  where BOTH written bands are DISJOINT from every OTHER `FoldInv`-constrained wire
  and from each other.  `FoldInv ... s (ourCanonSeed e s)` is then established by
  re-establishing `decodeReg accBase (nn+1) = s` (from the seed write) and FRAMING
  every other `FoldInv` conjunct through the two write bands' disjointness from the
  internal registers (an `omega`-class layout grind).  This is the exact `FoldInv`
  BASE case the fold reads at prime 0.

  ## What this file delivers

    (1) `ourCanonSeed eBase ellm accBase nn base0 e s` -- the OUR-native seed, an
        explicit overwrite of the carried canonical base `base0`.
    (2) `foldInv_ourCanonSeed` -- `FoldInv ... s (ourCanonSeed ... e s)` from the
        carried `FoldInv ... 0 base0` witness + the (parametric) layout disjointness
        of the two write bands from the internal registers, with `decodeReg accBase =
        s` re-established from the seed write.
    (3) `ourCanonSeed_scratch` -- the scratch band `[scratch, scratch+ellm)` is clean
        (both write bands avoid it and `base0` is clean there).
    (4) `ourCanonSeed_dec` -- the exponent register decodes to `e`
        (`decodeExp eBase ellm = e`, from the exponent write, via `decodeExp_of_expBits`).
    (5) `ourCanonSeed_agree` -- off the Q_result band the seed depends only on `e`
        (the seed write is confined to `[accBase, accBase+(nn+1))`).
    (6) `ourCanonSeed_input_normSq_one` -- the two-register uniform input Parseval = 1
        (injectivity of `funbool_to_nat . ourCanonSeed` across `(x,y,s)` via the
        exponent-register + Q_result-band decode, then `basis_sum_normSq_weighted` +
        `ehUniformAmp_normalized`).  Mirror of leaf D `ourInput_normSq_one`.
    (7) `ourCanonSeed_hQpsi` -- the bit-level Q_result read-off `hQpsi` for the CLEAN
        oracle on `ourCanonSeed`, via `CleanReadout.hQpsi_from_oracle_readout` fed
        the seed's `FoldInv` (from (2)) + `hstepClean` + the index bridge at `e := x +
        d*y` (so `ourReadout(x+d*y) = ourBAct` with `accResult = 0`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  General `w4`,
  general `P`.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Capstone.CleanReadout
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Shor.CFS.EHWeldedGoodPair
import FormalRV.Shor.CFS.CoherentMaskedMeasure

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanCanonSeed

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (funbool_to_nat f_to_vec funbool_to_nat_lt)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (rowLoop1Contig)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (rowLoop2Contig)
open FormalRV.CFS
open FormalRV.CFS (ehUniformAmp decodeExp expBit)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue (FoldInv)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold (cosetContrib)
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourBAct)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf)
open scoped BigOperators

/-============================================================================
  Sec.1 -- THE OUR-NATIVE CANONICAL SEED.

  `ourCanonSeed eBase ellm accBase nn base0 e s` overwrites the carried canonical
  `FoldInv`-witness `base0` (on the INTERNAL modexp registers) with:
    * the seed `s` on the Q_result band `[accBase, accBase+(nn+1))` (LSB-first),
    * the exponent `e` on the exponent register `[eBase, eBase+ellm)` (`expBit e`).
  Off both bands it IS `base0`.  The Q_result write takes priority (it is written
  LAST) so that `decodeReg accBase (nn+1) = s` regardless of `base0`'s values there.
============================================================================-/

/-- **OUR-native canonical seed.**  The carried canonical `FoldInv`-witness `base0`
    (internal modexp registers) overwritten with the exponent `e` at `[eBase,
    eBase+ellm)` (`expBit e`) and the Q_result seed `s` at `[accBase, accBase+(nn+1))`
    (`s.testBit`).  Off both bands it equals `base0`. -/
def ourCanonSeed (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (e s : Nat) :
    Nat → Bool :=
  fun p =>
    if accBase ≤ p ∧ p < accBase + (nn + 1) then s.testBit (p - accBase)
    else if eBase ≤ p ∧ p < eBase + ellm then expBit e (p - eBase)
    else base0 p

/-- On the Q_result band `[accBase, accBase+(nn+1))`, wire `accBase + i` (`i < nn+1`)
    reads `s.testBit i`. -/
theorem ourCanonSeed_onAcc (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (e s i : Nat)
    (hi : i < nn + 1) :
    ourCanonSeed eBase ellm accBase nn base0 e s (accBase + i) = s.testBit i := by
  unfold ourCanonSeed
  rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
  congr 1; omega

/-- On the exponent register `[eBase, eBase+ellm)` (assuming it is DISJOINT from the
    Q_result band), wire `eBase + k` (`k < ellm`) reads `expBit e k`. -/
theorem ourCanonSeed_onExp (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (e s k : Nat)
    (hk : k < ellm)
    (hdisj : ∀ i, i < ellm → ¬ (accBase ≤ eBase + i ∧ eBase + i < accBase + (nn + 1))) :
    ourCanonSeed eBase ellm accBase nn base0 e s (eBase + k) = expBit e k := by
  unfold ourCanonSeed
  rw [if_neg (hdisj k hk), if_pos ⟨Nat.le_add_right _ _, by omega⟩]
  congr 1; omega

/-- The Q_result band `[accBase, accBase+(nn+1))` decodes to `s` (when `s < 2^(nn+1)`). -/
theorem ourCanonSeed_decodeAcc (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (e s : Nat)
    (hsfit : s < 2 ^ (nn + 1)) :
    decodeReg (fun i => accBase + i) (nn + 1) (ourCanonSeed eBase ellm accBase nn base0 e s) = s := by
  rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit (fun i => accBase + i) (nn + 1) s _
      (fun i hi => ourCanonSeed_onAcc eBase ellm accBase nn base0 e s i hi)]
  exact Nat.mod_eq_of_lt hsfit

/-- Off BOTH the Q_result band and the exponent register, the seed IS `base0`. -/
theorem ourCanonSeed_off (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (e s p : Nat)
    (hacc : ¬ (accBase ≤ p ∧ p < accBase + (nn + 1)))
    (hexp : ¬ (eBase ≤ p ∧ p < eBase + ellm)) :
    ourCanonSeed eBase ellm accBase nn base0 e s p = base0 p := by
  unfold ourCanonSeed
  rw [if_neg hacc, if_neg hexp]

/-============================================================================
  Sec.2 -- ★ THE `FoldInv` BASE CASE ON `ourCanonSeed`.

  `FoldInv ... s (ourCanonSeed ... e s)` from the carried canonical witness
  `FoldInv ... 0 base0`.  `ourCanonSeed` differs from `base0` ONLY on the Q_result
  band `[accBase, accBase+(nn+1))` (holding `s` instead of `0 = base0`'s) and the
  exponent register `[eBase, eBase+ellm)` (holding `e`).  Under band disjointness:
    * the Q_result decode conjunct (RES) is RE-ESTABLISHED at `s` from the seed write
      (`decodeReg accBase (nn+1) (ourCanonSeed) = s`, `s < 2^(nn+1)`);
    * every OTHER conjunct (control / ancillas / addend / addr / `ContigWindowInv` /
      Q_residue / loop4 scratch / loop3 block) reads ONLY internal wires DISJOINT from
      both write bands, so `ourCanonSeed = base0` there and the conjunct TRANSPORTS.
  The two circuit-applied conjuncts (`ContigWindowInv`'s `decodeReg dlogBase` and the
  loop123-input `decodeReg dlogBase (applyNat (seq loop1 loop2))`) transport via the
  loop1/loop2 output agreement `hCircAgree` -- which the caller supplies as the frame
  of the two disjoint write bands through loop1/loop2 (the same disjoint-band circuit
  frame the parent files use, e.g. `rowLoop1Contig_frame_high`); it is a layout frame,
  NOT a new circuit fact.
============================================================================-/

/-- **[★ THE `FoldInv` BASE CASE].**  `FoldInv ... s (ourCanonSeed eBase ellm accBase
    nn base0 e s)` from the carried canonical base witness `FoldInv ... 0 base0`, under:
    * `hsW`   : `s < trunc` (the seed fits the accumulator);
    * `hsfit` : `s < 2^(nn+1)` (the seed fits the Q_result band);
    * the two write bands are DISJOINT from every internal `FoldInv`-read register
      (`hExpAcc`/`hAcc*`/`hExp*`), so `ourCanonSeed = base0` on them;
    * `hCircAgree` : the two circuit-applied decode conjuncts' loop1/loop2 outputs
      agree between `ourCanonSeed` and `base0` on the read band (the disjoint-band
      loop1/loop2 frame -- a layout frame, not a new circuit fact).

    RES is re-established at `s` from the seed write; every pure-read conjunct
    transports through the band disjointness. -/
theorem foldInv_ourCanonSeed
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 : Nat)
    (trunc S w3 eSch : Nat)
    (eBase ellm : Nat) (base0 : Nat → Bool) (e s : Nat)
    (hsW : s < trunc) (hsfit : s < 2 ^ (nn + 1))
    -- the carried canonical FoldInv witness on the INTERNAL registers (accResult = 0):
    (hbase0 : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 nn accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch 0 base0)
    -- band disjointness of the two write bands from every internal FoldInv register:
    (hAcc_ctrl : ¬ (accBase ≤ 0 ∧ (0:Nat) < accBase + (nn + 1)))
    (hExp_ctrl : ¬ (eBase ≤ 0 ∧ (0:Nat) < eBase + ellm))
    (hAcc_anc : ∀ i, i < w → ¬ (accBase ≤ ancBase + i ∧ ancBase + i < accBase + (nn + 1)))
    (hExp_anc : ∀ i, i < w → ¬ (eBase ≤ ancBase + i ∧ ancBase + i < eBase + ellm))
    (hAcc_add : ∀ i, i < bits → ¬ (accBase ≤ addBase + i ∧ addBase + i < accBase + (nn + 1)))
    (hExp_add : ∀ i, i < bits → ¬ (eBase ≤ addBase + i ∧ addBase + i < eBase + ellm))
    (hAcc_addC : ¬ (accBase ≤ addBase + bits ∧ addBase + bits < accBase + (nn + 1)))
    (hExp_addC : ¬ (eBase ≤ addBase + bits ∧ addBase + bits < eBase + ellm))
    (hAcc_addr : ∀ i, i < w → ¬ (accBase ≤ addrBase + i ∧ addrBase + i < accBase + (nn + 1)))
    (hExp_addr : ∀ i, i < w → ¬ (eBase ≤ addrBase + i ∧ addrBase + i < eBase + ellm))
    (hAcc_dlog : ∀ i, i < bits → ¬ (accBase ≤ dlogBase + i ∧ dlogBase + i < accBase + (nn + 1)))
    (hExp_dlog : ∀ i, i < bits → ¬ (eBase ≤ dlogBase + i ∧ dlogBase + i < eBase + ellm))
    (hAcc_y : ∀ j i, i < w → ¬ (accBase ≤ yBase + j * w + i ∧ yBase + j * w + i < accBase + (nn + 1)))
    (hExp_y : ∀ j i, i < w → ¬ (eBase ≤ yBase + j * w + i ∧ yBase + j * w + i < eBase + ellm))
    (hAcc_qRes : ∀ k, ¬ (accBase ≤ qResBase + k ∧ qResBase + k < accBase + (nn + 1)))
    (hExp_qRes : ∀ k, ¬ (eBase ≤ qResBase + k ∧ qResBase + k < eBase + ellm))
    (hAcc_anc4 : ∀ i, i < w4 → ¬ (accBase ≤ ancBase4 + i ∧ ancBase4 + i < accBase + (nn + 1)))
    (hExp_anc4 : ∀ i, i < w4 → ¬ (eBase ≤ ancBase4 + i ∧ ancBase4 + i < eBase + ellm))
    (hAcc_add4 : ∀ i, i < nn + 1 → ¬ (accBase ≤ addBase4 + i ∧ addBase4 + i < accBase + (nn + 1)))
    (hExp_add4 : ∀ i, i < nn + 1 → ¬ (eBase ≤ addBase4 + i ∧ addBase4 + i < eBase + ellm))
    (hAcc_add4C : ¬ (accBase ≤ addBase4 + (nn + 1) ∧ addBase4 + (nn + 1) < accBase + (nn + 1)))
    (hExp_add4C : ¬ (eBase ≤ addBase4 + (nn + 1) ∧ addBase4 + (nn + 1) < eBase + ellm))
    (hAcc_addr4 : ∀ i, i < w4 → ¬ (accBase ≤ addrBase4 + i ∧ addrBase4 + i < accBase + (nn + 1)))
    (hExp_addr4 : ∀ i, i < w4 → ¬ (eBase ≤ addrBase4 + i ∧ addrBase4 + i < eBase + ellm))
    (hAcc_flag4 : ¬ (accBase ≤ flagPos4 ∧ flagPos4 < accBase + (nn + 1)))
    (hExp_flag4 : ¬ (eBase ≤ flagPos4 ∧ flagPos4 < eBase + ellm))
    (hAcc_addend3 : ∀ l, l < bits3 →
        ¬ (accBase ≤ cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l
            ∧ cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l < accBase + (nn + 1)))
    (hExp_addend3 : ∀ l, l < bits3 →
        ¬ (eBase ≤ cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l
            ∧ cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l < eBase + ellm))
    (hAcc_cin3 : ¬ (accBase ≤ 1 + 2 * (w3 + w3) ∧ 1 + 2 * (w3 + w3) < accBase + (nn + 1)))
    (hExp_cin3 : ¬ (eBase ≤ 1 + 2 * (w3 + w3) ∧ 1 + 2 * (w3 + w3) < eBase + ellm))
    (hAcc_top3 : ¬ (accBase ≤ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3
        ∧ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < accBase + (nn + 1)))
    (hExp_top3 : ¬ (eBase ≤ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3
        ∧ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < eBase + ellm))
    (hAcc_bit3 : ∀ i, i < bits3 →
        ¬ (accBase ≤ 1 + 2 * (w3 + w3) + 2 * i + 1 ∧ 1 + 2 * (w3 + w3) + 2 * i + 1 < accBase + (nn + 1)))
    (hExp_bit3 : ∀ i, i < bits3 →
        ¬ (eBase ≤ 1 + 2 * (w3 + w3) + 2 * i + 1 ∧ 1 + 2 * (w3 + w3) + 2 * i + 1 < eBase + ellm))
    -- the loop3-block "expMulInputOf" conjunct's read wires (q < dlogBase, outside block) agree:
    (hExpMulAgree : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        ourCanonSeed eBase ellm accBase nn base0 e s q = base0 q)
    -- the loop123-input decode conjunct's loop1/loop2 output agrees (disjoint-band frame):
    (hLoop12Agree : decodeReg (fun i => dlogBase + i) nlow
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3)))
            (ourCanonSeed eBase ellm accBase nn base0 e s))
        = decodeReg (fun i => dlogBase + i) nlow
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) base0)) :
    FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 nn accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s
      (ourCanonSeed eBase ellm accBase nn base0 e s) := by
  -- unpack the carried base witness on base0.
  obtain ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩ := hbase0
  -- a uniform "agree at an off-both-bands wire" helper: ourCanonSeed q = base0 q.
  have agoff : ∀ q, ¬ (accBase ≤ q ∧ q < accBase + (nn + 1)) →
      ¬ (eBase ≤ q ∧ q < eBase + ellm) →
      ourCanonSeed eBase ellm accBase nn base0 e s q = base0 q :=
    fun q h1 h2 => ourCanonSeed_off eBase ellm accBase nn base0 e s q h1 h2
  refine ⟨hsW, ⟨accDlog, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (INV) ContigWindowInv at accDlog, transported wire-by-wire off both bands.
    obtain ⟨hIc0, hIanc, hIadd, hIcarry, hIaddr, hIdec, hIlt, hIy⟩ := hInvC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hIlt, ?_⟩
    · rw [agoff 0 hAcc_ctrl hExp_ctrl]; exact hIc0
    · intro i hi; rw [agoff _ (hAcc_anc i hi) (hExp_anc i hi)]; exact hIanc i hi
    · intro i hi; rw [agoff _ (hAcc_add i hi) (hExp_add i hi)]; exact hIadd i hi
    · rw [agoff _ hAcc_addC hExp_addC]; exact hIcarry
    · intro i hi; rw [agoff _ (hAcc_addr i hi) (hExp_addr i hi)]; exact hIaddr i hi
    · rw [← hIdec]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
      exact agoff _ (hAcc_dlog i hi) (hExp_dlog i hi)
    · intro j i hi; rw [agoff _ (hAcc_y j i hi) (hExp_y j i hi)]; exact hIy j i hi
  · -- (RES) the Q_result decode = s, from the seed write.
    rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit (fun i => accBase + i) (nn + 1) s _
        (fun i hi => ourCanonSeed_onAcc eBase ellm accBase nn base0 e s i hi)]
    exact Nat.mod_eq_of_lt hsfit
  · -- (CLEANHI-residue) Q_residue clean.
    intro k; rw [agoff _ (hAcc_qRes k) (hExp_qRes k)]; exact hf0_qclean k
  · -- (CLEANHI-loop4 anc)
    intro i hi; rw [agoff _ (hAcc_anc4 i hi) (hExp_anc4 i hi)]; exact hf0_anc i hi
  · -- (CLEANHI-loop4 addend)
    intro i hi; rw [agoff _ (hAcc_add4 i hi) (hExp_add4 i hi)]; exact hf0_addend i hi
  · -- (CLEANHI-loop4 carry)
    rw [agoff _ hAcc_add4C hExp_add4C]; exact hf0_carry
  · -- (CLEANHI-loop4 addr)
    intro i hi; rw [agoff _ (hAcc_addr4 i hi) (hExp_addr4 i hi)]; exact hf0_addr i hi
  · -- (CLEANHI-loop4 flag)
    rw [agoff _ hAcc_flag4 hExp_flag4]; exact hf0_flag
  · -- (CLEANHI-loop3 decode) the loop123-input decode = S, via hLoop12Agree.
    rw [hLoop12Agree]; exact hval
  · -- (CLEANHI-loop3 expMulInputOf) transported via hExpMulAgree.
    intro q hq1 hq2 hq3; rw [hExpMulAgree q hq1 hq2 hq3]; exact hF0 q hq1 hq2 hq3
  · -- (CLEANHI-loop3 addend3)
    intro l hl; rw [agoff _ (hAcc_addend3 l hl) (hExp_addend3 l hl)]; exact hD l hl
  · -- (CLEANHI-loop3 cin3)
    rw [agoff _ hAcc_cin3 hExp_cin3]; exact hC
  · -- (CLEANHI-loop3 top3)
    rw [agoff _ hAcc_top3 hExp_top3]; exact hG
  · -- (CLEANHI-loop3 bit3)
    intro i hi; rw [agoff _ (hAcc_bit3 i hi) (hExp_bit3 i hi)]; exact hV i hi

#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.foldInv_ourCanonSeed

#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.foldInv_ourCanonSeed

/-============================================================================
  Sec.3 -- THE SEED-STRUCTURE HYPS (`hseed_scratch` / `hseed_dec` / `hseed_agree`).

  Exactly the three seed-structure inputs of `ourEH_end_to_end_clean_via_pin`
  (which feed `ourCleanP_psiSeedSwap_offQBand`), for `seedIn := ourCanonSeed` at
  `e0Of e := e`.
============================================================================-/

/-- **[(scratch clean)] `ourCanonSeed_scratch`.**  The scratch band `[scratch,
    scratch+ellm)` of the seed is clean, provided it is DISJOINT from both write bands
    and `base0` is clean there.  This is the `hseed_scratch` input. -/
theorem ourCanonSeed_scratch (eBase ellm accBase nn scratch : Nat) (base0 : Nat → Bool)
    (hAcc : ∀ k, k < ellm → ¬ (accBase ≤ scratch + k ∧ scratch + k < accBase + (nn + 1)))
    (hExp : ∀ k, k < ellm → ¬ (eBase ≤ scratch + k ∧ scratch + k < eBase + ellm))
    (hbase0 : ∀ k, k < ellm → base0 (scratch + k) = false) :
    ∀ (e s k : Nat), k < ellm →
      ourCanonSeed eBase ellm accBase nn base0 e s (scratch + k) = false := by
  intro e s k hk
  rw [ourCanonSeed_off eBase ellm accBase nn base0 e s (scratch + k) (hAcc k hk) (hExp k hk)]
  exact hbase0 k hk

/-- **[(exponent decode)] `ourCanonSeed_dec`.**  The exponent register `[eBase,
    eBase+ellm)` decodes to `e` (with `e0Of e := e`), provided `e < 2^ellm` and the
    exponent band is disjoint from the Q_result band.  Via `decodeExp_of_expBits`.
    This is the `hseed_dec` input at `e0Of e := e`. -/
theorem ourCanonSeed_dec (eBase ellm accBase nn : Nat) (base0 : Nat → Bool)
    (hdisj : ∀ i, i < ellm → ¬ (accBase ≤ eBase + i ∧ eBase + i < accBase + (nn + 1))) :
    ∀ (e s : Nat), e < 2 ^ ellm →
      decodeExp eBase ellm (ourCanonSeed eBase ellm accBase nn base0 e s) = e := by
  intro e s he
  refine FormalRV.CFS.decodeExp_of_expBits eBase ellm e
    (ourCanonSeed eBase ellm accBase nn base0 e s) he (fun k hk => ?_)
  exact ourCanonSeed_onExp eBase ellm accBase nn base0 e s k hk hdisj

/-- **[(off-band seed agreement)] `ourCanonSeed_agree`.**  Off the Q_result band
    `[accBase, accBase+(nn+1))`, the seed depends only on `e`, NOT on `s`: two seeds
    `s`, `s'` give the SAME funbool at every wire off the band.  The seed write is
    confined to the band, and off it the seed = (exponent write) or `base0`, neither of
    which depends on `s`.  This is the `hseed_agree` input. -/
theorem ourCanonSeed_agree (eBase ellm accBase nn : Nat) (base0 : Nat → Bool) (W : Nat) :
    ∀ (e s s' : Nat), s < W → s' < W →
      ∀ p, ¬ (accBase ≤ p ∧ p < accBase + (nn + 1)) →
        ourCanonSeed eBase ellm accBase nn base0 e s' p
          = ourCanonSeed eBase ellm accBase nn base0 e s p := by
  intro e s s' hs hs' p hp
  unfold ourCanonSeed
  rw [if_neg hp, if_neg hp]

/-============================================================================
  Sec.4 -- THE INPUT-STATE PARSEVAL NORM `hnorm` (= 1).

  Mirror of leaf D `CleanConcreteSeed.ourInput_normSq_one`, but for `ourCanonSeed`:
  the injectivity of `funbool_to_nat . ourCanonSeed` across `(x,y,s)` (recovering the
  exponent `e = x+2^nx*y` via `decodeExp` at `[eBase, eBase+(nx+ny))` and the seed `s`
  via the Q_result decode at `[accBase, accBase+(nn+1))`) makes the basis indices
  DISTINCT, so `basis_sum_normSq_weighted` (Parseval) collapses the norm to
  `sum_{x,y} ||ehUniformAmp(x+2^nx y)||^2` (the s-sum collapsing the 1/W), then
  `ehUniformAmp_normalized` finishes it at 1.
============================================================================-/

/-- **[SEED INJECTIVITY].**  Equal basis indices `funbool_to_nat dim (ourCanonSeed
    (x+2^nx*y) s)` force `x=x' /\ y=y' /\ s=s'`, under the fits `e < 2^(nx+ny)`
    (exponent register), `s < 2^(nn+1)` (Q_result band), the two bands `< dim`, and
    the exponent band disjoint from the Q_result band.  Recovers the exponent via
    `decodeExp_congr` + `ourCanonSeed_dec`, the seed via `decodeReg_ext` +
    `ourCanonSeed_decodeAcc`. -/
theorem ourCanonSeed_funbool_inj (eBase ellm accBase nn dim nx ny : Nat) (base0 : Nat → Bool)
    (hellm : ellm = nx + ny) (hexp_dim : eBase + ellm ≤ dim) (hacc_dim : accBase + (nn + 1) ≤ dim)
    (hdisjExpAcc : ∀ i, i < ellm → ¬ (accBase ≤ eBase + i ∧ eBase + i < accBase + (nn + 1)))
    (x y s x' y' s' : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hx' : x' < 2 ^ nx) (hy' : y' < 2 ^ ny)
    (he : x + 2 ^ nx * y < 2 ^ ellm) (he' : x' + 2 ^ nx * y' < 2 ^ ellm)
    (hs : s < 2 ^ (nn + 1)) (hs' : s' < 2 ^ (nn + 1))
    (heq : funbool_to_nat dim (ourCanonSeed eBase ellm accBase nn base0 (x + 2 ^ nx * y) s)
      = funbool_to_nat dim (ourCanonSeed eBase ellm accBase nn base0 (x' + 2 ^ nx * y') s')) :
    x = x' ∧ y = y' ∧ s = s' := by
  have hagree := FormalRV.CFS.funbool_agree_of_funbool_to_nat_eq dim
    (ourCanonSeed eBase ellm accBase nn base0 (x + 2 ^ nx * y) s)
    (ourCanonSeed eBase ellm accBase nn base0 (x' + 2 ^ nx * y') s') heq
  -- recover the exponent e = x + 2^nx*y via decodeExp.
  have hee : x + 2 ^ nx * y = x' + 2 ^ nx * y' := by
    have hc := decodeExp_congr eBase
      (ourCanonSeed eBase ellm accBase nn base0 (x + 2 ^ nx * y) s)
      (ourCanonSeed eBase ellm accBase nn base0 (x' + 2 ^ nx * y') s') ellm
      (fun k hk => hagree (eBase + k) (by omega))
    rwa [ourCanonSeed_dec eBase ellm accBase nn base0 hdisjExpAcc (x + 2 ^ nx * y) s he,
        ourCanonSeed_dec eBase ellm accBase nn base0 hdisjExpAcc (x' + 2 ^ nx * y') s' he'] at hc
  -- recover the seed s via the Q_result decode.
  have hss : s = s' := by
    have hc : decodeReg (fun i => accBase + i) (nn + 1)
          (ourCanonSeed eBase ellm accBase nn base0 (x + 2 ^ nx * y) s)
        = decodeReg (fun i => accBase + i) (nn + 1)
          (ourCanonSeed eBase ellm accBase nn base0 (x' + 2 ^ nx * y') s') :=
      decodeReg_ext (fun i => accBase + i) (nn + 1) _ _
        (fun i hi => hagree (accBase + i) (by omega))
    rwa [ourCanonSeed_decodeAcc eBase ellm accBase nn base0 (x + 2 ^ nx * y) s hs,
        ourCanonSeed_decodeAcc eBase ellm accBase nn base0 (x' + 2 ^ nx * y') s' hs'] at hc
  -- split the exponent into (x,y) by base-2^nx uniqueness.
  have hxx : x = x' := by
    have h1 : (x + 2 ^ nx * y) % 2 ^ nx = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [hee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx'] at h1
    exact h1.symm
  refine ⟨hxx, ?_, hss⟩
  rw [hxx] at hee
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) (by omega)

set_option maxHeartbeats 1000000 in
/-- **[(input norm = 1)] `ourCanonSeed_input_normSq_one`.**  The uniform `(x,y,s)`
    input state built from `ourCanonSeed` with `ehUniformAmp ell m` (times the `1/sqrt W`
    mask) has squared norm `1` -- exactly the pipeline's via-pin `hnorm`.  Parseval on
    the DISTINCT seed indices (`basis_sum_normSq_weighted` via `ourCanonSeed_funbool_inj`)
    collapses to `sum_{x,y} ||ehUniformAmp(x+2^nx y)||^2`, then `ehUniformAmp_normalized`
    finishes.  `nx = ell + m`, `ny = ell`; requires `0 < W`, `W <= 2^(nn+1)`, and the
    two register bands `< dim` disjoint. -/
theorem ourCanonSeed_input_normSq_one (eBase ellm accBase nn dim ell m : Nat) (base0 : Nat → Bool)
    (W : Nat) (hW : 0 < W) (hWfit : W ≤ 2 ^ (nn + 1))
    (hellm : ellm = (ell + m) + ell)
    (hexp_dim : eBase + ellm ≤ dim) (hacc_dim : accBase + (nn + 1) ≤ dim)
    (hdisjExpAcc : ∀ i, i < ellm → ¬ (accBase ≤ eBase + i ∧ eBase + i < accBase + (nn + 1))) :
    ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ (ell + m)), ∑ y : Fin (2 ^ ell), ∑ s ∈ Finset.range W,
              (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim
                    (ourCanonSeed eBase ellm accBase nn base0
                      (x.val + 2 ^ (ell + m) * y.val) s)) i 0)
      = 1 := by
  -- flatten the triple sum to a single sum over the product index, then Parseval.
  set idxf : (Fin (2 ^ (ell + m)) × Fin (2 ^ ell) × Nat) → Nat :=
    fun a => funbool_to_nat dim
      (ourCanonSeed eBase ellm accBase nn base0 (a.1.val + 2 ^ (ell + m) * a.2.1.val) a.2.2) with hidxf
  set coeff : (Fin (2 ^ (ell + m)) × Fin (2 ^ ell) × Nat) → ℂ :=
    fun a => ehUniformAmp ell m (a.1.val + 2 ^ (ell + m) * a.2.1.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹ with hcoeff
  -- rewrite each f_to_vec into a basis_vector at the funbool index.
  have hflat : (∑ x : Fin (2 ^ (ell + m)), ∑ y : Fin (2 ^ ell), ∑ s ∈ Finset.range W,
        (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec dim
              (ourCanonSeed eBase ellm accBase nn base0 (x.val + 2 ^ (ell + m) * y.val) s))
      = ∑ a ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W), coeff a • basis_vector (2 ^ dim) (idxf a) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro s _
    rfl
  rw [hflat]
  -- injectivity of idxf on the product set.
  have hinj : ∀ a ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W),
      ∀ b ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W), idxf a = idxf b → a = b := by
    intro a ha b hb hab
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ha hb
    have hWpow : W ≤ 2 ^ (nn + 1) := hWfit
    obtain ⟨hxx, hyy, hss⟩ := ourCanonSeed_funbool_inj eBase ellm accBase nn dim (ell + m) ell base0
      (by omega) hexp_dim hacc_dim hdisjExpAcc
      a.1.val a.2.1.val a.2.2 b.1.val b.2.1.val b.2.2 a.1.isLt a.2.1.isLt b.1.isLt b.2.1.isLt
      (by rw [hellm] at *; exact FormalRV.CFS.encode_lt (ell + m) ell a.1.val a.2.1.val a.1.isLt a.2.1.isLt)
      (by rw [hellm] at *; exact FormalRV.CFS.encode_lt (ell + m) ell b.1.val b.2.1.val b.1.isLt b.2.1.isLt)
      (lt_of_lt_of_le ha hWpow) (lt_of_lt_of_le hb hWpow) hab
    exact Prod.ext (Fin.ext hxx) (Prod.ext (Fin.ext hyy) hss)
  -- Parseval.
  simp only [f_to_vec] at *
  rw [FormalRV.CFS.basis_sum_normSq_weighted dim (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W)
      coeff idxf (fun a _ => funbool_to_nat_lt dim _) hinj]
  -- collapse the s-sum (1/W) and finish with ehUniformAmp_normalized.
  simp only [Finset.sum_product, hcoeff]
  have hstep : ∀ (x : Fin (2 ^ (ell + m))) (y : Fin (2 ^ ell)),
      (∑ s ∈ Finset.range W, Complex.normSq
        (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹))
        = Complex.normSq (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val)) := by
    intro x y
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.normSq_mul,
        show Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) = 1 / W by
          rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]
    field_simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hstep x y))]
  exact FormalRV.CFS.ehUniformAmp_normalized ell m

/-============================================================================
  Sec.5 -- THE Q_result READ-OFF `hQpsi` ON `ourCanonSeed`.

  ★ THE INDEX BRIDGE CLOSED at `e := x + d*y`, `accResult := 0`.

  `CleanReadout.hQpsi_from_oracle_readout` delivers the `hQpsi` shape from the CLEAN
  oracle's own value read-off `ourSelectEHModexpFullRevFoldOf_seed_readout` + the seed's
  `FoldInv` `hf` + the register-vs-semantic INDEX BRIDGE
      hidx : ourReadout P .. yOf e = accResult + ourReadout P .. yOf (x + d*y).
  The prompt's KEY insight: the readout's `e` is a FREE parameter (tied only by
  `hyOf : yOf e = yv`), and `ourReadout .. e` depends on `e` ONLY through `yOf e`.  So we
  SET `e := x + d*y` and `accResult := 0`; then `hidx` becomes
      ourReadout P .. yOf (x+d*y) = 0 + ourReadout P .. yOf (x+d*y)
  which is `Nat.zero_add` -- TRIVIALLY TRUE, NO forced register-vs-semantic conflict.
  (The select-collapse still reads the REGISTER exponent `e0 := x+2^nx*y` off the seed
  via `ourCanonSeed_dec`; the readout `e := x+d*y` is genuinely a separate free index.)

  So `hQpsi` closes on `ourCanonSeed` with the seed's `FoldInv` supplied by
  `foldInv_ourCanonSeed` (Sec.2), the per-prime step `hstepClean` (from
  `CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step`), and the exponent-decode /
  select-collapse glue (from `ourCanonSeed_dec` + the reused plumbing) -- NO
  `ourReadout = truncCleanReadout` weld.
============================================================================-/

/-- **[★ `hQpsi` ON `ourCanonSeed`, index bridge CLOSED at `e := x + d*y`, `accResult := 0`].**
    For the CLEAN oracle on the seed `ourCanonSeed ... (x + 2^nx*y) s` (register exponent
    `x + 2^nx*y` decoded off the seed), the Q_result wire `accBase4 + i` reads bit `i` of
    `s + ourBAct P w4 numWin4 trunc 0 Tf yOf d x y` -- the via-pin `hQpsi` shape with
    `accResult := 0`.  The readout is taken at the SEMANTIC exponent `e := x + d*y`, so the
    index bridge is `ourReadout(x+d*y) = 0 + ourReadout(x+d*y)` (`Nat.zero_add`, trivial).

    Threads: the seed's `FoldInv` `hf` (from `foldInv_ourCanonSeed`), the per-prime step
    `hstepClean`, the exponent-register decode `hdec := ourCanonSeed_dec` at `e0 := x+2^nx*y`,
    the scratch-clean `hscr := ourCanonSeed_scratch`, `hyOf : yOf (x+d*y) = yv`, the no-wrap
    `hnw`, and the reused select-collapse WellTyped/Avoids glue.  General `w4`, general `P`. -/
theorem ourCanonSeed_hQpsi
    (eBase scratch ellm dim nx : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (yv S : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (base0 : Nat → Bool)
    (W s : Nat) (d x y i : Nat)
    (hs : s < W)
    (hyOf : yOf (x + d * y) = yv)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf (x + d * y) + W ≤ trunc)
    (hi : i < nn + 1)
    -- select-collapse glue (reused plumbing):
    (hbwt : Gate.WellTyped dim (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k) (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k) (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    -- the exponent register decodes to the REGISTER exponent x + 2^nx*y (e0):
    (he0 : x + 2 ^ nx * y < 2 ^ ellm)
    (hscr : ∀ k, k < ellm → ourCanonSeed eBase ellm accBase4 nn base0 (x + 2 ^ nx * y) s (scratch + k) = false)
    (hdec : decodeExp eBase ellm (ourCanonSeed eBase ellm accBase4 nn base0 (x + 2 ^ nx * y) s) = x + 2 ^ nx * y)
    -- the per-prime step (from CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step):
    (hstepClean : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
          ((acc + cosetContrib w4 yv numWin4 Tf trunc) % trunc)
          (Gate.applyNat (PerPrimeBodyFullRev.perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3) g0))
    -- the seed's FoldInv at accumulator s (from foldInv_ourCanonSeed):
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s
      (ourCanonSeed eBase ellm accBase4 nn base0 (x + 2 ^ nx * y) s)) :
    (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
      (ourCanonSeed eBase ellm accBase4 nn base0 (x + 2 ^ nx * y) s)) (accBase4 + i)
      = (s + ourBAct P w4 numWin4 trunc 0 Tf yOf d x y).testBit i := by
  -- the INDEX BRIDGE at e := x+d*y, accResult := 0 : trivial by Nat.zero_add.
  have hidx : ourReadout P w4 numWin4 trunc Tf yOf (x + d * y)
      = 0 + ourReadout P w4 numWin4 trunc Tf yOf (x + d * y) := (Nat.zero_add _).symm
  exact FormalRV.Audit.Gidney2025.CleanReadout.hQpsi_from_oracle_readout
    eBase scratch ellm dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 yv S eSch P yOf (x + d * y)
    (ourCanonSeed eBase ellm accBase4 nn base0 (x + 2 ^ nx * y) s)
    W s (x + 2 ^ nx * y) 0 d x y i
    hs hyOf hnw hbwt hbe hbs hdisj hdim hscr he0 hdec hstepClean hf hi hidx

/-============================================================================
  VERIFICATION GATES -- every headline axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_onAcc
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_onExp
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_decodeAcc
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_off
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.foldInv_ourCanonSeed
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_scratch
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_dec
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_agree
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_funbool_inj
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_input_normSq_one
#verify_clean FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_hQpsi

#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.foldInv_ourCanonSeed
#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_dec
#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_agree
#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_scratch
#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_input_normSq_one
#print axioms FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_hQpsi

end FormalRV.Audit.Gidney2025.CleanCanonSeed
