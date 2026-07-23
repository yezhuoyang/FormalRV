/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3QuantumModP
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917, technique B), loop3 -- the per-prime residue
  MILESTONE, PACKAGED as ONE named object: a MEASURED, IN-PLACE windowed modular
  EXPONENTIATION that computes `g_p^S mod p` from a QUANTUM exponent held in a
  SEPARATE register, on ONE gate, at Gidney's `2*w3` count.

  ## The merge that this file packages (both brackets already fused)

  The two proven brackets the milestone requires are:

    * BRACKET B (`RealModexpLoop3InPlaceQuantumExp`) -- the SEPARATE-REGISTER quantum
      exponent addressing (mul-window from the y-register into the LOW address bits,
      exp-window from a SEPARATE register `eBase` into the HIGH bits, via
      `copyWindowAt`), so the gate is exponent-parameter-FREE; but its middle brick
      was mod-`2^bits` (the coset, NOT `g_p^S mod p`);

    * BRACKET A (`RealModexpLoop3InPlaceStep`) -- the mod-`p` in-place swap-back with
      full state restoration (`measSelc ; accYSwap ; measSelc`), the inverse pass
      cancelling via the MULTIPLICATIVE inverse (`mod_inv_cancel_identity`); but its
      multiplier was a CLASSICAL table choice, no separate quantum exponent register.

  The MERGE -- replace Bracket B's mod-`2^bits` middle brick with the mod-`p`
  `measModNLookupAddStep`, keep Bracket B's separate-register concatenated addressing,
  thread Bracket A's multiplicative-inverse swap-back with the exponent-register frame
  carried through `accYSwap` -- is ALREADY CLOSED, kernel-clean, in the sibling file
  `RealModexpLoop3ModP`:

    * `measWindowedExpModP` (the FIXED measured in-place gate over `nE` exp-windows),
    * `measWindowedExpModP_value` (`y <- g_p^e * y mod p`, EXACT mod `p`, exp register
      preserved via the `ExpModNStepInv` frame carrying `e`, `hrun` discharged),
    * `toffoli_measWindowedExpModP_gidney2w3` (the count at Gidney's `2*w3`),
    * `wTfwd`/`wTinv` (the address-reading tables) + row specs.

  ## What THIS file delivers (the named loop3 headline)

  We instantiate that merged object at `y = 1` (so `g_p^S * 1 mod p = g_p^S mod p`),
  the Gidney lookup width `wE = wM = w3` (so the concatenated address is `2^(2*w3)`),
  and the exponent register holding `S`, and package the named milestone:

    * `rowLoop3QuantumModP` -- the ONE object (a `def` with NO exponent parameter);
    * `rowLoop3QuantumModP_value` -- `EGate.applyNat` lands the y-register at
      `g_p^S mod p`, the exponent register PRESERVED, UNCONDITIONALLY (the swap-back
      discharges `hrun`); the exponent enters ONLY through the input state's `eBase`;
    * `rowLoop3QuantumModP_yReg` -- the y-register decodes to `g_p^S mod p`;
    * `toffoli_rowLoop3QuantumModP` -- the count at Gidney's `2*w3`;
    * a FIXED-GATE non-degeneracy witness (same gate, two exponents in the register,
      two distinct correct mod-`p` outputs) proving genuine quantum selection.

  This is loop3's per-prime residue `g_p^S mod p` on ONE measured object from a
  QUANTUM exponent at Gidney's `2*w3`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3QuantumModP

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel expProdFold)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP

/-============================================================================
  PART 1 -- THE ONE OBJECT (exponent-parameter-FREE).

  `rowLoop3QuantumModP` is the merged in-place mod-`p` exponentiation
  `measWindowedExpModP` at the Gidney lookup width `wE = wM = w3` (concatenated
  address `2^(2*w3)`) and the address-reading forward/inverse tables `wTfwd`/`wTinv`.
  The `def` takes the base `g_p`, its inverse `g_pinv`, the prime `p`, and the layout
  widths -- but NO exponent value.  The exponent enters ONLY through the input
  state's separate register `eBase` (read at runtime by `copyWindowAt` inside each
  window step).  ONE gate serves EVERY exponent value.
============================================================================-/

/-- **THE loop3 quantum mod-`p` object.**  The FIXED measured in-place gate over
    `numExpWin` exponent windows, at Gidney's `2*w3` concatenated lookup width
    (`wE = wM = w3`), with the address-reading tables `wTfwd`/`wTinv` (the exp-window
    is read from the HIGH address bits, so the multiplier is RUNTIME-SELECTED by the
    exponent register).  Exponent-parameter-FREE: `g_p`, `g_pinv`, `p`, and the
    layout widths only -- the exponent is register content, not a `def` parameter. -/
def rowLoop3QuantumModP (w3 p g_p g_pinv bits numWin numExpWin : Nat) : EGate :=
  measWindowedExpModP w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    bits numWin numExpWin numExpWin

/-============================================================================
  PART 2 -- THE HEADLINE VALUE (g_p^S mod p, quantum exponent, ONE object).

  Instantiate the merged value law `measWindowedExpModP_value` at `y = 1` and the
  Gidney tables.  With `y = 1`, `g_p^S * 1 mod p = g_p^S mod p` (the exact per-prime
  residue), and the value law's row obligations `hrowF`/`hrowI` are discharged by the
  table row specs `wTfwd_row`/`wTinv_row`.  The exponent register is PRESERVED (the
  `ExpModNStepInv` output carries the SAME register value `S`), and `hrun` is a
  CONCLUSION (the running product threads in place through the swap-back), so the
  result is UNCONDITIONAL on any clean `ExpModNStepInv` input at accumulator 0.
============================================================================-/

/-- *** HEADLINE (VALUE, g_p^S mod p, QUANTUM exponent, ONE object).**  For a prime
    `p` (`1 < p`, `2*p <= 2^bits`), a base `g_p` with inverse `g_pinv`
    (`g_p * g_pinv % p = 1`), lossless windowing (`numWin*wM = bits`, every `z < p`
    fits `numWin` width-`w3` mul-windows), and ANY exponent `S < (2^w3)^numExpWin`
    HELD IN THE SEPARATE quantum exponent register, the FIXED measured gate
    `rowLoop3QuantumModP` maps the clean `ExpModNStepInv` state with y-register `1`
    to the `ExpModNStepInv` state with

        y  <-  g_p^S  mod p    (the EXACT per-prime residue, NOT mod 2^bits)

    accumulator scratch CLEARED and the EXPONENT REGISTER PRESERVED -- on the
    object's OWN `EGate.applyNat`.  The gate is INDEPENDENT of `S` (its `def` takes
    only `g_p`/`g_pinv`/`p`/widths); the exponent enters ONLY through the register
    content.  `hrun` (running product threaded in place) is a CONCLUSION.  This is
    loop3's per-prime residue from a QUANTUM exponent on ONE measured object. -/
theorem rowLoop3QuantumModP_value
    (w3 p g_p g_pinv bits numWin numExpWin S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (g : Nat → Bool)
    (hgi : ExpModNStepInv w3 w3 bits numWin numExpWin 1 S 0 g) :
    ExpModNStepInv w3 w3 bits numWin numExpWin (g_p ^ S % p) S 0
      (EGate.applyNat (rowLoop3QuantumModP w3 p g_p g_pinv bits numWin numExpWin) g) := by
  have hval := measWindowedExpModP_value w3 w3 p bits numWin numExpWin g_p g_pinv 1 S
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    hw3 hbits hp1 hp2 hg (by omega) hS hwin
    (wTfwd_lt p g_p w3 w3 (by omega)) (wTinv_lt p g_pinv w3 w3 (by omega))
    (wTfwd_row p g_p w3 w3 numExpWin numWin S)
    (wTinv_row p g_p g_pinv w3 w3 numExpWin numWin S)
    g hgi
  -- y = 1 collapses `g_p^S * 1 % p` to `g_p^S % p`.
  rwa [Nat.mul_one] at hval

/-- **Read the y-register off an `ExpModNStepInv` state.**  When the y-register value
    `yv < 2^(numWin*wM)`, the y-register (at base `1 + 2*(wE+wM) + span bits`, width
    `numWin*wM`) of an `ExpModNStepInv ... yv e ...` state decodes back to `yv` -- it
    sits off the adder block and off the flag, so the frame conjunct pins it to the
    `expMulInputOf` y-encoding.  (mod-`p` analogue of `expReady_decode_yReg`.) -/
theorem expModNStepInv_decode_yReg
    (wE wM bits numWin numExpWin yv e s : Nat) (g : Nat → Bool)
    (hg : ExpModNStepInv wE wM bits numWin numExpWin yv e s g)
    (hyv : yv < 2 ^ (numWin * wM)) :
    decodeReg (fun i => (1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i)
        (numWin * wM) g = yv := by
  obtain ⟨hF, _, _, _, _⟩ := hg
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  rw [decodeReg_eq_mod_of_testBit _ (numWin * wM) yv g (fun i hi => by
    have hoff : ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits + 1)
        ((1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i) := by
      rw [hspan]; unfold inBlock; omega
    have hne_flag : (1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i
        ≠ 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE := by
      rw [hspan]; omega
    rw [hF _ hoff hne_flag,
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin yv e _
          (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega),
        encodeReg_at _ _ _ i hi])]
  exact Nat.mod_eq_of_lt hyv

/-- **HEADLINE (Y-REGISTER VALUE, g_p^S mod p, QUANTUM exponent, ONE object).**  On
    the clean `ExpModNStepInv` input with y-register `1` and the SEPARATE exponent
    register holding `S`, the FIXED gate `rowLoop3QuantumModP` lands the y-register
    decoding EXACTLY to `g_p^S mod p` -- the per-prime residue read off the object's
    OWN `EGate.applyNat`. -/
theorem rowLoop3QuantumModP_yReg
    (w3 p g_p g_pinv bits numWin numExpWin S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin)
    (g : Nat → Bool)
    (hgi : ExpModNStepInv w3 w3 bits numWin numExpWin 1 S 0 g) :
    decodeReg (fun i => (1 + 2 * (w3 + w3) + cuccaroAdder.span bits) + i) (numWin * w3)
        (EGate.applyNat (rowLoop3QuantumModP w3 p g_p g_pinv bits numWin numExpWin) g)
      = g_p ^ S % p := by
  have hres := rowLoop3QuantumModP_value w3 p g_p g_pinv bits numWin numExpWin S
    hw3 hbits hp1 hp2 hg hS hwin g hgi
  refine expModNStepInv_decode_yReg w3 w3 bits numWin numExpWin (g_p ^ S % p) S 0 _ hres ?_
  -- g_p^S % p < p <= 2^bits = 2^(numWin*w3)
  have hlt : g_p ^ S % p < p := Nat.mod_lt _ (by omega)
  have hple : p ≤ 2 ^ bits := by omega
  rw [hbits]
  omega

/-- **HEADLINE (VALUE, on the clean encoded input).**  The FIXED gate
    `rowLoop3QuantumModP`, run on the LITERAL clean encoded input `expMulInputOf`
    (y-register `1`, basis exponent `S` in the SEPARATE register, everything else
    clean), lands the `ExpModNStepInv` state with y-value `g_p^S mod p` and the
    exponent register preserved -- the clean-init `hgi` discharged concretely by
    `expModNStepInv_init`.  The exponent register is genuinely SEPARATE and
    PRESERVED. -/
theorem rowLoop3QuantumModP_value_input
    (w3 p g_p g_pinv bits numWin numExpWin S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin) :
    ExpModNStepInv w3 w3 bits numWin numExpWin (g_p ^ S % p) S 0
      (EGate.applyNat (rowLoop3QuantumModP w3 p g_p g_pinv bits numWin numExpWin)
        (expMulInputOf cuccaroAdder w3 w3 bits numWin numExpWin 1 S)) :=
  rowLoop3QuantumModP_value w3 p g_p g_pinv bits numWin numExpWin S
    hw3 hbits hp1 hp2 hg hS hwin _
    (expModNStepInv_init w3 w3 bits numWin numExpWin 1 S)

/-============================================================================
  PART 3 -- THE COUNT (on the object's OWN `EGate.toffoli`, Gidney's `2*w3`).

  `rowLoop3QuantumModP` IS `measWindowedExpModP` at `wE = wM = w3`, so its count is
  the merged `toffoli_measWindowedExpModP_gidney2w3` -- Gidney's `2^(2*w3)`-addressed
  concatenated lookup (`4*(2*w3)*2^(2*w3) + 8*bits` per step) over `numWin` mul-windows
  per pass, two passes per round (the `accYSwap` is T-free), `numExpWin` rounds.
============================================================================-/

/-- **HEADLINE (COUNT, Gidney's `2*w3`).**  The FIXED loop3 quantum mod-`p` gate costs
    exactly

        numExpWin * (2 * (numWin * (4*(2*w3)*2^(2*w3) + 8*bits)))

    Toffoli -- `numExpWin` in-place rounds, each two measured passes (the `accYSwap` is
    T-free) of `numWin` measured steps, each step one concatenated LOAD read over the
    `2^(2*w3)`-wide address (`wE = wM = w3`) plus the Cuccaro add and the mod-`p`
    underflow-detect reduce.  On the object's OWN `EGate.toffoli`. -/
theorem toffoli_rowLoop3QuantumModP
    (w3 p g_p g_pinv bits numWin numExpWin : Nat) :
    EGate.toffoli (rowLoop3QuantumModP w3 p g_p g_pinv bits numWin numExpWin)
      = numExpWin * (2 * (numWin * (4 * (2 * w3) * 2 ^ (2 * w3) + 8 * bits))) := by
  unfold rowLoop3QuantumModP
  exact toffoli_measWindowedExpModP_gidney2w3 w3 p
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3) bits numWin numExpWin numExpWin

/-- **The y-register decode on the clean encoded input** (`g_p^S mod p`).  Corollary
    of `rowLoop3QuantumModP_yReg` at `expModNStepInv_init` -- the y-register of the
    output on the LITERAL clean encoded input decodes to the per-prime residue. -/
theorem rowLoop3QuantumModP_yReg_input
    (w3 p g_p g_pinv bits numWin numExpWin S : Nat)
    (hw3 : 0 < w3) (hbits : numWin * w3 = bits) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin) :
    decodeReg (fun i => (1 + 2 * (w3 + w3) + cuccaroAdder.span bits) + i) (numWin * w3)
        (EGate.applyNat (rowLoop3QuantumModP w3 p g_p g_pinv bits numWin numExpWin)
          (expMulInputOf cuccaroAdder w3 w3 bits numWin numExpWin 1 S))
      = g_p ^ S % p :=
  rowLoop3QuantumModP_yReg w3 p g_p g_pinv bits numWin numExpWin S
    hw3 hbits hp1 hp2 hg hS hwin _
    (expModNStepInv_init w3 w3 bits numWin numExpWin 1 S)

/-============================================================================
  PART 4 -- NON-VACUITY WITNESS (FIXED gate, genuine quantum selection).

  The SINGLE fixed gate `rowLoop3QuantumModP 1 5 2 3 4 4 2` (w3 = 1 so the address is
  `2^(2*1) = 4`-wide, prime `p = 5`, base `g_p = 2`, inverse `g_pinv = 3`
  (`2*3 = 6 = 1 mod 5`), bits = 4 (`2*p = 10 <= 16`), numWin = 4 (`4*1 = 4 = bits`),
  numExpWin = 2), applied to the clean encoded input with y-register `1`, lands the
  y-register decoding to `2^S mod 5` for the exponent value `S` HELD IN THE SEPARATE
  REGISTER: `S = 2 -> 4` but `S = 3 -> 3`.  DIFFERENT outputs from the SAME gate prove
  the exponent enters through the register, not the table.
============================================================================-/

/-- **NON-VACUITY (FIXED GATE serves DIFFERENT exponents, genuine quantum selection).**
    The SINGLE fixed gate `rowLoop3QuantumModP 1 5 2 3 4 4 2`, on the clean encoded
    input with y-register `1`, lands the y-register at `2^S mod 5` for the exponent
    value `S` held in the SEPARATE register: `S = 2 -> 4`, `S = 3 -> 3`.  SAME gate,
    DIFFERENT register-borne exponents, DIFFERENT (correct) EXACT mod-`p` results. -/
theorem rowLoop3QuantumModP_fixed_gate_witness :
    decodeReg (fun i => (1 + 2 * (1 + 1) + cuccaroAdder.span 4) + i) (4 * 1)
        (EGate.applyNat (rowLoop3QuantumModP 1 5 2 3 4 4 2)
          (expMulInputOf cuccaroAdder 1 1 4 4 2 1 2))
      = 4
    ∧ decodeReg (fun i => (1 + 2 * (1 + 1) + cuccaroAdder.span 4) + i) (4 * 1)
        (EGate.applyNat (rowLoop3QuantumModP 1 5 2 3 4 4 2)
          (expMulInputOf cuccaroAdder 1 1 4 4 2 1 3))
      = 3 := by
  refine ⟨?_, ?_⟩
  · rw [rowLoop3QuantumModP_yReg_input 1 5 2 3 4 4 2 2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide) (fun z hz => by omega)]
    decide
  · rw [rowLoop3QuantumModP_yReg_input 1 5 2 3 4 4 2 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide) (fun z hz => by omega)]
    decide

/-- **NON-DEGENERACY (mod-`p` reduce LIVE + distinct non-identity results).**  The two
    register-borne exponents give EXACT mod-`5` results `2^2 % 5 = 4` and `2^3 % 5 = 3`.
    KEY: `2^3 % 5 = 3`, but a mod-`2^bits` object would compute `2^3 % 2^4 = 8`, and
    `3 != 8` -- so the reduce is genuinely EXACT mod `p = 5`, NOT mod `2^bits`.  The two
    results are distinct (`4 != 3`) and neither is the identity `1`. -/
theorem rowLoop3QuantumModP_witness_nontrivial :
    (2 ^ 2 % 5 : Nat) = 4
    ∧ (2 ^ 3 % 5 : Nat) = 3
    ∧ (2 ^ 3 % 5 : Nat) ≠ 2 ^ 3 % 2 ^ 4
    ∧ (4 : Nat) ≠ 3
    ∧ (4 : Nat) ≠ 1 ∧ (3 : Nat) ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **NON-VACUITY (COUNT).**  The FIXED gate's Toffoli count pins to a concrete number
    at `w3 = 1, bits = 4, numWin = 4, numExpWin = 2`:
    `2 * (2 * (4 * (4*(2*1)*2^(2*1) + 8*4))) = 2 * (2 * (4 * (32 + 32))) = 2 * (2 * 256)
    = 1024`. -/
theorem toffoli_rowLoop3QuantumModP_witness :
    EGate.toffoli (rowLoop3QuantumModP 1 5 2 3 4 4 2) = 1024 := by
  rw [toffoli_rowLoop3QuantumModP]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean rowLoop3QuantumModP_value
#verify_clean expModNStepInv_decode_yReg
#verify_clean rowLoop3QuantumModP_yReg
#verify_clean rowLoop3QuantumModP_value_input
#verify_clean toffoli_rowLoop3QuantumModP
#verify_clean rowLoop3QuantumModP_yReg_input
#verify_clean rowLoop3QuantumModP_fixed_gate_witness
#verify_clean rowLoop3QuantumModP_witness_nontrivial
#verify_clean toffoli_rowLoop3QuantumModP_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3QuantumModP
