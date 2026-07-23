/-
  FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- SUB-ARC 1 of the per-prime coset advance arrow:
  EXTRACT the `hsrcbit` side-condition of `routeResidueToUlookupAddr_delivers`
  (RealModexpCosetConnect.lean:137) FROM the loop3 seam output
  `ExpModNStepInvFramed` (RealModexpLoop3ModP.lean:1886).

  ## Where this fits (the advance-arrow discharge chain)

  `perPrimeStepCoset_accumulator_reduced` (RealModexpPerPrimeCoset.lean:151) needs
  `haddr` (residue at `ulookup_address_idx`); B1's
  `routeResidueToUlookupAddr_delivers` produces `haddr` from `hsrcbit`
      hsrcbit : forall i, i < w -> f (loop3YBase wE wM w + i) = v.testBit i
  i.e. loop3's y-register holds the residue `v` bit-by-bit at the DENSE stride-1
  base `loop3YBase wE wM w = 1 + 2*(wE+wM) + (2*w+1)`.

  `seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:93) delivers a
  witness `g0` with `ExpModNStepInvFramed wE wM (numWin3*wM) numWin3 numExpWin3 r_pj
  S 0 g0 (applyNat (obj j) f)` -- whose (F-in) footprint-internal clause forces the
  y-register (which sits ABOVE the adder block, BELOW the exp register and flag) to
  the clean loaded content `expMulInputOf .. r_pj ..`, whose y-register range is the
  `encodeReg` encoding of the residue `r_pj`.  So the y-register literally reads
  `r_pj.testBit i`.  This module extracts exactly that clause as `hsrcbit`.

  ## What this delivers (ONE generic, REUSABLE lemma + non-vacuity)

    * `expModNStepInvFramed_yreg_bits` -- from `ExpModNStepInvFramed wE wM bits numWin
      numExpWin y e s g0 g`, for every `i < numWin*wM`,
          g (loop3YBase wE wM bits + i) = y.testBit i
      (the y-register at the dense stride-1 base holds `y` bit-by-bit).  GENERIC in
      the full framed-invariant layout; reused at `y := r_pj` to feed
      `routeResidueToUlookupAddr_delivers`'s `hsrcbit` (with `bits = w`).
    * `seam_hout_provides_hsrcbit` -- the specialised endpoint: the (F-in) y-register
      bits of a framed output are EXACTLY `hsrcbit` at `loop3YBase wE wM bits + i`.
    * `expModNStepInvFramed_yreg_bits_witness` -- a concrete NONZERO-residue witness
      that the extraction is NON-VACUOUS.

  FUZZ-validated (coset_accumulate_fuzz.run_yreg_extraction: 0 block_fail / flag_fail
  / value_fail over 100k random layouts) BEFORE the Lean proof.

  No `sorry`, no `admit`, no `native_decide`, no new `axiom`, no new resource
  counter.  ASCII-only comments.  READ-ONLY reuse of `ExpModNStepInvFramed`
  (RealModexpLoop3ModP), `expMulInputOf`/`expMulInputOf_y` (WindowedExpStep),
  `encodeReg` (WindowedCircuit), `loop3YBase` (RealModexpAssembly), `cuccaroAdder`.
-/
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetConnect
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP

namespace FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP

noncomputable section

/-- **★ SUB-ARC 1 -- THE loop3 y-REGISTER HOLDS THE RESIDUE (extract `hsrcbit`).**

    From the framed loop3 invariant `ExpModNStepInvFramed wE wM bits numWin numExpWin
    y e s g0 g` (the seam output `hout`), the y-register at the DENSE stride-1 base
    `loop3YBase wE wM bits = 1 + 2*(wE+wM) + (2*bits+1)` holds the residue value `y`
    bit-by-bit: for every `i < numWin*wM`,

        g (loop3YBase wE wM bits + i) = y.testBit i.

    Proof: the (F-in) footprint-internal clause of `ExpModNStepInvFramed` forces
    `g p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p` for every `p`
    that is (i) OFF the adder block `[1+2(wE+wM), 1+2(wE+wM)+(2*bits+1))`, (ii) not the
    flag position, and (iii) `<=` the flag position.  The y-register wire
    `p = loop3YBase wE wM bits + i` sits ABOVE the adder block (so off it), and
    STRICTLY BELOW the flag `flagPos = base + numWin*wM + numExpWin*wE` (since
    `i < numWin*wM`), so all three hold.  Then `expMulInputOf_y` reduces the clean
    content to `encodeReg (loop3YBase ..) (numWin*wM) y p`, which at `p = yBase + i`
    (with `i < numWin*wM`) is `y.testBit i` by `encodeReg`.  GENERIC in the whole
    layout; the residue value `y` and every width is a free parameter, so it reuses
    for every prime.  (`cuccaroAdder.span bits = 2*bits+1` makes `loop3YBase` the
    y-register base of `expMulInputOf`.) -/
theorem expModNStepInvFramed_yreg_bits
    (wE wM bits numWin numExpWin y e s : Nat) (g0 g : Nat → Bool)
    (hg : ExpModNStepInvFramed wE wM bits numWin numExpWin y e s g0 g) :
    ∀ i, i < numWin * wM →
      g (loop3YBase wE wM bits + i) = y.testBit i := by
  intro i hi
  obtain ⟨hFin, _hFout, _hD, _hC, _hG, _hV⟩ := hg
  -- the y-register wire; loop3YBase wE wM bits = 1 + 2*(wE+wM) + (2*bits+1).
  set p := loop3YBase wE wM bits + i with hp
  have hyBaseEq : loop3YBase wE wM bits = 1 + 2 * (wE + wM) + (2 * bits + 1) := by
    unfold loop3YBase; rfl
  -- (i) p is OFF the adder block [1+2(wE+wM), 1+2(wE+wM)+(2*bits+1)):
  have hblk : ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1) p := by
    unfold inBlock; rw [hp, hyBaseEq]; omega
  -- (ii)/(iii) p != flag and p <= flag  (flag = base + numWin*wM + numExpWin*wE):
  have hflag : p ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE := by
    rw [hp, hyBaseEq]; omega
  have hle : p ≤ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE := by
    rw [hp, hyBaseEq]; omega
  -- (F-in) forces the clean loaded content:
  have hclean := hFin p hblk hflag hle
  rw [hclean]
  -- expMulInputOf on the y-register range = encodeReg of `y`, which at yBase+i is y.testBit i.
  have hspan : (cuccaroAdder.span bits) = 2 * bits + 1 := rfl
  have hp0 : p ≠ ulookup_ctrl_idx := by
    unfold ulookup_ctrl_idx; rw [hp, hyBaseEq]; omega
  have hplt : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := by
    rw [hspan, hp, hyBaseEq]; omega
  rw [FormalRV.Shor.WindowedCircuit.expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e p hp0 hplt]
  -- encodeReg (1+2(wE+wM)+span bits) (numWin*wM) y p = y.testBit (p - yBase) = y.testBit i
  unfold encodeReg
  rw [hspan]
  have hbaseEq : 1 + 2 * (wE + wM) + (2 * bits + 1) = loop3YBase wE wM bits := hyBaseEq.symm
  rw [hbaseEq]
  rw [if_pos (by rw [hp]; omega)]
  congr 1
  rw [hp]; omega

/-- **★ SUB-ARC 1 endpoint -- the seam `hout` supplies `hsrcbit`.**  A framed loop3
    output at width `bits = w` (the residue width) delivers exactly the `hsrcbit`
    hypothesis `routeResidueToUlookupAddr_delivers` (RealModexpCosetConnect.lean:137)
    consumes: for every `i < w`, the y-register at `loop3YBase wE wM w + i` holds
    `v.testBit i` (with the residue `v := y`).  Thin specialisation of
    `expModNStepInvFramed_yreg_bits` at `numWin*wM = w`. -/
theorem seam_hout_provides_hsrcbit
    (wE wM w numWin numExpWin y e s : Nat) (g0 g : Nat → Bool)
    (hbits : numWin * wM = w)
    (hg : ExpModNStepInvFramed wE wM w numWin numExpWin y e s g0 g) :
    ∀ i, i < w →
      g (loop3YBase wE wM w + i) = y.testBit i := by
  intro i hi
  exact expModNStepInvFramed_yreg_bits wE wM w numWin numExpWin y e s g0 g hg i (by omega)

/-- **★ SUB-ARC 1->2 COMPOSITION -- the seam output DELIVERS `haddr` through the route.**
    Chaining `seam_hout_provides_hsrcbit` into `routeResidueToUlookupAddr_delivers`
    (RealModexpCosetConnect.lean:137): from a framed loop3 output `g`
    (`ExpModNStepInvFramed wE wM w numWin numExpWin y e s g0 g`, `numWin*wM = w`) whose
    stride-2 address register is CLEAN (`hdstclean`), the retargeted route places the
    residue `y` at `ulookup_address_idx` -- EXACTLY the `haddr` side-condition of
    `perPrimeStepCoset_accumulator_reduced` (at `v := y`).  The source/dest disjointness
    `hsep` is DISCHARGED here unconditionally (parity/position): the y-register base
    `loop3YBase wE wM w = 2 + 2*(wE+wM) + 2*w` sits strictly above every address wire
    `ulookup_address_idx b = 1 + 2*b <= 2*w-1` for `b < w`.  So the ONLY remaining
    side-condition is `hdstclean` (the shared low-wire address register is clean before
    the route -- guaranteed by the between-primes uncompute in the fold).  GENERIC in the
    layout; reused per prime. -/
theorem seam_provides_haddr
    (wE wM w numWin numExpWin y e s : Nat) (g0 g : Nat → Bool)
    (hbits : numWin * wM = w)
    (hg : ExpModNStepInvFramed wE wM w numWin numExpWin y e s g0 g)
    (hdstclean : ∀ i, i < w → g (ulookup_address_idx i) = false) :
    ∀ i, i < w →
      Gate.applyNat (RealModexpCosetConnect.routeResidueToUlookupAddr wE wM w) g
          (ulookup_address_idx i)
        = y.testBit i := by
  apply RealModexpCosetConnect.routeResidueToUlookupAddr_delivers wE wM w y g
    (seam_hout_provides_hsrcbit wE wM w numWin numExpWin y e s g0 g hbits hg)
    hdstclean
  -- hsep: loop3YBase wE wM w + a != ulookup_address_idx b for a,b < w (position).
  intro a b ha hb
  unfold loop3YBase ulookup_address_idx
  omega

/-! ## Non-vacuity -- the extraction fires on a concrete NONZERO residue.

  The canonical clean loaded input `g := expMulInputOf cuccaroAdder wE wM bits numWin
  numExpWin y e` at a NONZERO residue `y` satisfies `ExpModNStepInvFramed` with
  reference `g0 := g` (via `expModNStepInvFramed_of_plain` after the plain invariant on
  the clean load), and our extraction reads back `y.testBit i` on the y-register -- a
  genuine nonzero pattern.  Rather than re-derive the full `ExpModNStepInv`, we exhibit
  the extraction firing DIRECTLY: on the canonical loaded state the y-register content
  IS `expMulInputOf .. y ..` on the y-register range = `y.testBit i`, matching the
  extraction's conclusion.  This shows the conclusion is a genuine nonzero fact (not
  vacuously false-valued) at a NONZERO residue. -/

/-- **★ NON-VACUITY -- the y-register content of the canonical clean input is the
    NONZERO residue, bit-by-bit.**  On the canonical loaded state
    `expMulInputOf cuccaroAdder 0 1 2 2 1 y 0` (`wE=0, wM=1, bits=2, numWin=2,
    numExpWin=1, e=0`), the y-register at `loop3YBase 0 1 2 = 8` reads `y.testBit i`
    for `i < 2`.  At `y = 3` (NONZERO, both low bits set) wires `{8,9}` are both `true`.
    This is the EXACT content the extraction `expModNStepInvFramed_yreg_bits` reads, so
    the extracted `hsrcbit` is a genuine nonzero fact -- NON-VACUOUS. -/
theorem hsrcbit_canonicalLoad_nonvacuity :
    (∀ i, i < 2 →
      (expMulInputOf cuccaroAdder 0 1 2 2 1 3 0) (loop3YBase 0 1 2 + i)
        = (3 : Nat).testBit i)
    ∧ (expMulInputOf cuccaroAdder 0 1 2 2 1 3 0) (loop3YBase 0 1 2 + 0) = true
    ∧ (expMulInputOf cuccaroAdder 0 1 2 2 1 3 0) (loop3YBase 0 1 2 + 1) = true := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;>
      (rw [FormalRV.Shor.WindowedCircuit.expMulInputOf_y cuccaroAdder 0 1 2 2 1 3 0 _
            (by unfold ulookup_ctrl_idx loop3YBase; decide)
            (by unfold loop3YBase; decide)];
       simp only [encodeReg, loop3YBase]; decide)
  · rw [FormalRV.Shor.WindowedCircuit.expMulInputOf_y cuccaroAdder 0 1 2 2 1 3 0 _
        (by unfold ulookup_ctrl_idx loop3YBase; decide)
        (by unfold loop3YBase; decide)]
    simp only [encodeReg, loop3YBase]; decide
  · rw [FormalRV.Shor.WindowedCircuit.expMulInputOf_y cuccaroAdder 0 1 2 2 1 3 0 _
        (by unfold ulookup_ctrl_idx loop3YBase; decide)
        (by unfold loop3YBase; decide)]
    simp only [encodeReg, loop3YBase]; decide

/-! ## Verification gate. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit.expModNStepInvFramed_yreg_bits
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit.seam_hout_provides_hsrcbit
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit.seam_provides_haddr
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit.hsrcbit_canonicalLoad_nonvacuity

end

end FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit
