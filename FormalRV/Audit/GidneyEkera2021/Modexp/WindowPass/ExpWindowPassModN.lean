/-
  FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN — TARGET-A, the FIRST real optimized semantic bridge:
  ONE GE2021 combined-address exponent-window pass, EXACT mod-N, on an ACTUAL syntactic circuit,
  SELF-CONTAINED (no carried scratch-clean hypotheses).

  The optimized pass `WindowedCircuit.expWindowPassOf` (combined exponent-window ⊕ multiplicand-window
  lookup addressing — `g_exp = wE` high address bits, `g_mul = wM` low; multiplicand coverage
  `numWin * wM = bits`, NOT `numWin*(wE+wM)=bits`) computes the accumulator value
  `(g_k^(window wE e k) · y) % 2^bits` (coset / mod-2^bits).  We SEQUENCE it with the verified reducer
  `DivModNAt.divModNAt` to obtain the EXACT `% N` remainder in place.

  LAYOUT FIX (audit b7302dd): the divider's fresh scratch must be placed ABOVE the live exponent register
  `[eBase, eBase + numExpWin·wE)`.  Using the SAME `numWin` for `divModNAt`'s scratch base would put
  `scratchBase = eBase + numWin·wM`, which OVERLAPS the exponent register when `numExpWin·wE > numWin·wM`
  (true at GE2021 parameters).  So we add a SEPARATE scratch-placement parameter `numWinS` (distinct from the
  multiplicand-coverage `numWin`) and a layout hypothesis `hScratchAbove` pushing `scratchBase` above the
  exponent register.  The scratch-clean facts are then PROVED (not carried) from `expStepInv_fold`'s frame
  (`ExpStepInv` field F: off the adder block the state equals the input) + `expMulInputOf_e`/`encodeReg_high`
  (the input is `false` above the exponent register).

  HONEST SCOPE: this is ONE exact combined-address pass, SELF-CONTAINED, NOT yet the full optimized GE2021
  resource circuit (no fold over passes, no semi-classical-QFT schedule, no coset/runway).  It lives in
  Audit/ because it fundamentally composes the GE2021 reducer `divModNAt` (Audit); the heavy arithmetic is
  reused from Arithmetic/Windowed (`expWindowPassOf`, `expStepInv_fold`, `decodeReg_testBit`) and the Shor
  divider (`divModNAt`).  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedInPlace
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.DivModNAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
  (expWindowPassOf expMulInputOf decodeAccOf expTable expWindowPass_correct_cuccaro decodeReg_testBit
   expStepInv_fold ExpStepInv expMulInputOf_low expMulInputOf_e expMulInputOf_y expMulInputOf_ctrl
   encodeReg)
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Audit.GidneyEkera2021.DivModNAt (divModNAt divModNAt_decode scratchBase)
open FormalRV.Shor.GidneyInPlace.Capstone.E2RunwayDivider (flagW qBase)

/-- The combined-address exponent-window pass at the EH layout (`q_start = 1 + 2·(wE+wM)`; Cuccaro adder). -/
noncomputable def ehWindowPass (wE wM bits g_k numWin k : Nat) : Gate :=
  expWindowPassOf cuccaroAdder wE wM (expTable g_k wM) bits (1 + 2 * (wE + wM))
    (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin

/-- **The pass is `false` above the exponent register.**  By `expStepInv_fold`'s frame (off the adder
    block the state equals `expMulInputOf`) and `expMulInputOf_e` + `encodeReg_high` (the input is `false`
    above `[eBase, eBase + numExpWin·wE)`).  This is what discharges the divider's scratch-cleanliness. -/
theorem ehWindowPass_high_clean (wE wM bits g_k numWin numExpWin y e k p : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin)
    (hp : 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM + numExpWin * wE ≤ p) :
    Gate.applyNat (ehWindowPass wE wM bits g_k numWin k)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) p = false := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hclean : cuccaroAdder.ancClean
      (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) bits (1 + 2 * (wE + wM)) := by
    show expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e (1 + 2 * (wE + wM)) = false
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  obtain ⟨hF, _, _, _⟩ :=
    expStepInv_fold cuccaroAdder wE wM bits g_k numWin numExpWin y e k hwM hk hclean numWin (le_refl _)
  have hnotblk : ¬ inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits) p := by
    unfold inBlock; omega
  simp only [ehWindowPass]
  rw [hF p hnotblk,
      expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e p (by omega)]
  exact FormalRV.Shor.WindowedCircuit.encodeReg_high _ _ _ _ (by omega)

/-- **One combined-address exponent-window pass, then reduce mod N (SAFE layout).**  `numWin` is the
    multiplicand-window coverage; `numWinS` is the (free) scratch-placement parameter for `divModNAt`. -/
noncomputable def expWindowPassModNOfSafe (wE wM bits g_k numWin numWinS cm N k : Nat) : Gate :=
  Gate.seq (ehWindowPass wE wM bits g_k numWin k)
    (divModNAt wM bits numWinS cm N (1 + 2 * (wE + wM)))

/-- **★ ONE EXACT combined-address mod-N pass (TARGET-A, SELF-CONTAINED).**  On the clean windowed-multiply
    input, the composed circuit `expWindowPassModNOfSafe` leaves the accumulator band decoding to EXACTLY
    `(g_k^(window wE e k) · y) % N` — through the actual gate, with NO carried scratch-clean hypotheses
    (they are discharged from `ehWindowPass_high_clean` + `hScratchAbove`). -/
theorem expWindowPassModNOfSafe_decode
    (wE wM bits g_k numWin numWinS numExpWin cm N e k y : Nat)
    (hwM : 0 < wM) (hbits1 : 1 ≤ bits) (hk : k < numExpWin)
    (hcover : numWin * wM = bits)
    (hyN : y < N) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hcm : cm ≤ bits)
    (hbudget : 2 ^ cm * N ≤ 2 ^ bits)
    (hnowrap : g_k ^ window wE e k * y < N * 2 ^ cm)
    (hScratchAbove :
      1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM + numExpWin * wE
        ≤ scratchBase wM bits numWinS (1 + 2 * (wE + wM))) :
    decodeReg (fun i => 1 + 2 * (wE + wM) + 2 * i + 1) bits
        (Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      = (g_k ^ window wE e k * y) % N := by
  set q_start := 1 + 2 * (wE + wM) with hq
  set inp := expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e with hinp
  set s1 := Gate.applyNat (ehWindowPass wE wM bits g_k numWin k) inp with hs1
  set v := g_k ^ window wE e k * y with hvdef
  have hNle : N ≤ 2 ^ bits := by omega
  have hy : y < 2 ^ (wM * numWin) := by rw [Nat.mul_comm wM numWin, hcover]; omega
  have hcomm : N * 2 ^ cm = 2 ^ cm * N := Nat.mul_comm _ _
  have hvb : v < 2 ^ bits := by omega
  -- accumulator value after the pass = v
  have hpass : decodeAccOf cuccaroAdder s1 q_start bits = v % 2 ^ bits :=
    expWindowPass_correct_cuccaro wE wM bits g_k numWin numExpWin y e k hwM hk hy
  have hda : decodeAccOf cuccaroAdder s1 q_start bits
      = decodeReg (fun i => q_start + 2 * i + 1) bits s1 := rfl
  have hdec : decodeReg (fun i => q_start + 2 * i + 1) bits s1 = v := by
    rw [← hda, hpass, Nat.mod_eq_of_lt hvb]
  -- decomposition v = v%N + (v/N)·N, with v/N < 2^cm
  have hj : v / N < 2 ^ cm := by rw [Nat.div_lt_iff_lt_mul (by omega : 0 < N)]; omega
  have hz : v % N < N := Nat.mod_lt _ (by omega)
  have hvzj : v % N + v / N * N = v := by
    have h := Nat.mod_add_div v N
    have hc : N * (v / N) = v / N * N := Nat.mul_comm _ _
    omega
  -- h_data (per-bit) from the decoded accumulator value
  have h_data : ∀ i, i < bits → s1 (q_start + 2 * i + 1) = (v % N + v / N * N).testBit i := by
    intro i hi
    rw [hvzj, ← hdec]
    exact (decodeReg_testBit (fun i => q_start + 2 * i + 1) bits s1 i hi).symm
  have hS : q_start + 2 * bits + 1 ≤ scratchBase wM bits numWinS q_start := by
    unfold scratchBase; omega
  -- scratch-clean: PROVED via ehWindowPass_high_clean (the pass is false above the exponent register)
  have hScr : ∀ p, scratchBase wM bits numWinS q_start ≤ p → s1 p = false := by
    intro p hps
    exact ehWindowPass_high_clean wE wM bits g_k numWin numExpWin y e k p hwM hk (by omega)
  have h_cin : s1 (scratchBase wM bits numWinS q_start) = false := hScr _ (le_refl _)
  have h_read : ∀ i, i < bits →
      s1 (scratchBase wM bits numWinS q_start + (2 * i + 2)) = false :=
    fun i _ => hScr _ (by omega)
  have h_flag : s1 (scratchBase wM bits numWinS q_start + flagW bits) = false := hScr _ (by omega)
  have h_quot : ∀ q, q < cm →
      s1 (scratchBase wM bits numWinS q_start + (qBase bits + q)) = false :=
    fun q _ => hScr _ (by omega)
  have hdiv := divModNAt_decode wM bits numWinS cm N q_start (v % N) (v / N) s1
    hbits1 (by omega : 0 < N) hcm hbudget hz hj hS h_data h_cin h_read h_flag h_quot
  have hcirc : Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k) inp
      = Gate.applyNat (divModNAt wM bits numWinS cm N q_start) s1 := rfl
  rw [hcirc]
  exact hdiv.1

/-- **★★ FULL BASIS-BRANCH CHARACTERIZATION of the exponent-addressed mod-N pass.**  Beyond the
    accumulator decode (`expWindowPassModNOfSafe_decode`), the composed syntactic circuit
    `Gate.applyNat (expWindowPassModNOfSafe …)` on the clean windowed input `expMulInputOf … y e`:
    (1) accumulator band decodes to the branch target `(g_k^(window wE e k)·y) % N` DICTATED BY THE
    EXPONENT WINDOW read from the register as quantum address bits; (2) the whole low region below the
    adder block is UNTOUCHED (control qubit, lookup-address wires, AND ancillas); (3) the control qubit
    reads `true`; (4) the MULTIPLICAND register still encodes `y`; (5) the EXPONENT register still
    encodes `e` — the branch-selecting address bits are PRESERVED; (6)-(8) the divider's working scratch
    (carry-in, read band, flag) is CLEAN; (9) the quotient band holds the branch quotient
    `(g_k^(window wE e k)·y)/N` — honest BRANCH-DEPENDENT GARBAGE, not clean (uncomputing it is the
    Bennett/measured step of the full oracle, still open).

    ⚠ HONEST SCOPE: a basis-branch VALUE/FRAME theorem (decoded accumulator + selected wire facts), NOT
    a full bit-function equality for the whole output and NOT an `f_to_vec`/superposition equality.  The
    adder-band even wires are uncharacterized, and the branch-dependent quotient garbage (9) BLOCKS a
    direct coherent lift to superposed exponents (the quotient band entangles with the branch) — the
    quotient must first be uncomputed, or the coset/runway reduced-table dividerless path used instead
    (`ExpWindowPassReduced`).  This is the exact-%N basis-branch SANITY layer, NOT the main GE2021
    coset/runway proof path (paper l.540, l.1015). -/
theorem expWindowPassModNOfSafe_basis_branch
    (wE wM bits g_k numWin numWinS numExpWin cm N e k y : Nat)
    (hwM : 0 < wM) (hbits1 : 1 ≤ bits) (hk : k < numExpWin)
    (hcover : numWin * wM = bits)
    (hyN : y < N) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hcm : cm ≤ bits)
    (hbudget : 2 ^ cm * N ≤ 2 ^ bits)
    (hnowrap : g_k ^ window wE e k * y < N * 2 ^ cm)
    (hScratchAbove :
      1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM + numExpWin * wE
        ≤ scratchBase wM bits numWinS (1 + 2 * (wE + wM))) :
    decodeReg (fun i => 1 + 2 * (wE + wM) + 2 * i + 1) bits
        (Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      = (g_k ^ window wE e k * y) % N
    ∧ (∀ p, p < 1 + 2 * (wE + wM) →
        Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) p
          = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p)
    ∧ Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) ulookup_ctrl_idx = true
    ∧ (∀ i, i < numWin * wM →
        Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) = y.testBit i)
    ∧ (∀ i, i < numExpWin * wE →
        Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM + i) = e.testBit i)
    ∧ Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
        (scratchBase wM bits numWinS (1 + 2 * (wE + wM))) = false
    ∧ (∀ i, i < bits →
        Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
            (scratchBase wM bits numWinS (1 + 2 * (wE + wM)) + (2 * i + 2)) = false)
    ∧ Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
        (scratchBase wM bits numWinS (1 + 2 * (wE + wM)) + flagW bits) = false
    ∧ (∀ q, q < cm →
        Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)
            (scratchBase wM bits numWinS (1 + 2 * (wE + wM)) + (qBase bits + q))
          = ((g_k ^ window wE e k * y) / N).testBit q) := by
  set q_start := 1 + 2 * (wE + wM) with hq
  set inp := expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e with hinp
  set s1 := Gate.applyNat (ehWindowPass wE wM bits g_k numWin k) inp with hs1
  set v := g_k ^ window wE e k * y with hvdef
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hc0 : ulookup_ctrl_idx = 0 := rfl
  have hNle : N ≤ 2 ^ bits := by omega
  have hy : y < 2 ^ (wM * numWin) := by rw [Nat.mul_comm wM numWin, hcover]; omega
  have hcomm : N * 2 ^ cm = 2 ^ cm * N := Nat.mul_comm _ _
  have hvb : v < 2 ^ bits := by omega
  -- accumulator value after the pass = v
  have hpass : decodeAccOf cuccaroAdder s1 q_start bits = v % 2 ^ bits :=
    expWindowPass_correct_cuccaro wE wM bits g_k numWin numExpWin y e k hwM hk hy
  have hda : decodeAccOf cuccaroAdder s1 q_start bits
      = decodeReg (fun i => q_start + 2 * i + 1) bits s1 := rfl
  have hdec : decodeReg (fun i => q_start + 2 * i + 1) bits s1 = v := by
    rw [← hda, hpass, Nat.mod_eq_of_lt hvb]
  have hj : v / N < 2 ^ cm := by rw [Nat.div_lt_iff_lt_mul (by omega : 0 < N)]; omega
  have hz : v % N < N := Nat.mod_lt _ (by omega)
  have hvzj : v % N + v / N * N = v := by
    have h := Nat.mod_add_div v N
    have hc : N * (v / N) = v / N * N := Nat.mul_comm _ _
    omega
  have h_data : ∀ i, i < bits → s1 (q_start + 2 * i + 1) = (v % N + v / N * N).testBit i := by
    intro i hi
    rw [hvzj, ← hdec]
    exact (decodeReg_testBit (fun i => q_start + 2 * i + 1) bits s1 i hi).symm
  have hS : q_start + 2 * bits + 1 ≤ scratchBase wM bits numWinS q_start := by
    unfold scratchBase; omega
  have hScr : ∀ p, scratchBase wM bits numWinS q_start ≤ p → s1 p = false := by
    intro p hps
    exact ehWindowPass_high_clean wE wM bits g_k numWin numExpWin y e k p hwM hk (by omega)
  have h_cin : s1 (scratchBase wM bits numWinS q_start) = false := hScr _ (le_refl _)
  have h_read : ∀ i, i < bits →
      s1 (scratchBase wM bits numWinS q_start + (2 * i + 2)) = false :=
    fun i _ => hScr _ (by omega)
  have h_flag : s1 (scratchBase wM bits numWinS q_start + flagW bits) = false := hScr _ (by omega)
  have h_quot : ∀ q, q < cm →
      s1 (scratchBase wM bits numWinS q_start + (qBase bits + q)) = false :=
    fun q _ => hScr _ (by omega)
  -- the frame of the PASS: off the adder block the state equals the input
  have hclean : cuccaroAdder.ancClean inp bits q_start := by
    show inp q_start = false
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  obtain ⟨hF, _, _, _⟩ :=
    expStepInv_fold cuccaroAdder wE wM bits g_k numWin numExpWin y e k hwM hk hclean numWin (le_refl _)
  have hFrame : ∀ p, ¬ inBlock q_start (cuccaroAdder.span bits) p → s1 p = inp p := by
    intro p hp
    show Gate.applyNat (ehWindowPass wE wM bits g_k numWin k) inp p = inp p
    simp only [ehWindowPass]
    exact hF p hp
  -- the divider's full conclusion
  obtain ⟨hdec', hquot, hcin', hread', hflag', hframe, _⟩ :=
    divModNAt_decode wM bits numWinS cm N q_start (v % N) (v / N) s1
      hbits1 (by omega : 0 < N) hcm hbudget hz hj hS h_data h_cin h_read h_flag h_quot
  have hout : Gate.applyNat (expWindowPassModNOfSafe wE wM bits g_k numWin numWinS cm N k) inp
      = Gate.applyNat (divModNAt wM bits numWinS cm N q_start) s1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) accumulator decode
    rw [hout]
    exact hdec'
  · -- (2) low frame (below the adder block)
    intro p hp
    rw [hout, hframe p (Or.inl (by omega)),
        hFrame p (by unfold inBlock; omega)]
  · -- (3) control qubit reads true
    rw [hout, hframe _ (Or.inl (by rw [hc0]; omega)),
        hFrame _ (by unfold inBlock; rw [hc0]; omega)]
    exact expMulInputOf_ctrl cuccaroAdder wE wM bits numWin numExpWin y e
  · -- (4) multiplicand register preserved
    intro i hi
    rw [hout, hframe _ (Or.inr ⟨by omega, by omega⟩),
        hFrame _ (by unfold inBlock; omega), hinp,
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
          (by rw [hc0]; omega) (by omega)]
    unfold encodeReg
    rw [if_pos (by omega)]
    congr 1
    omega
  · -- (5) exponent register preserved
    intro i hi
    rw [hout, hframe _ (Or.inr ⟨by omega, by omega⟩),
        hFrame _ (by unfold inBlock; omega), hinp,
        expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e _ (by omega)]
    unfold encodeReg
    rw [if_pos (by omega)]
    congr 1
    omega
  · -- (6) carry-in clean
    rw [hout]
    exact hcin'
  · -- (7) read band clean
    intro i hi
    rw [hout]
    exact hread' i hi
  · -- (8) flag clean
    rw [hout]
    exact hflag'
  · -- (9) quotient band = branch quotient (honest garbage)
    intro q hq'
    rw [hout]
    exact hquot q hq'

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN.ehWindowPass_high_clean
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN.expWindowPassModNOfSafe_decode
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN.expWindowPassModNOfSafe_basis_branch

end FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN
