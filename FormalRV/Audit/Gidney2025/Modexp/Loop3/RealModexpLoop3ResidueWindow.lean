/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 1a.

  THE loop3-RESIDUE-OUTPUT-to-WINDOW-BIT BRIDGE (`hylow`), as a STANDALONE lemma.

  ## Source faithfulness (confirmed first-hand)

  In `_detailed_example_code.py:156-210` the `loop3` method (docstring:
  "Computes `pow(conf.generators[i], Q_exponent, conf.periods[i])`") allocates
  `Q_result = qpu.alloc_quint(length=modulus.bit_length()+1)` and RETURNS
  `Q_result` (L210 `return Q_result`) holding the residue value
      y = g_p^S mod p
  in a PLAIN-CONTIGUOUS little-endian register (a `quint` is contiguous, bit `k`
  at `base+k`).  Downstream, `loop4` (L212+) reads WINDOWS of that register:
  `Q_l0 = Q_residue[k*window4 :][: window4]`, i.e. window `j` = bits
  `[j*w4, j*w4+w4)` of the plain register.

  Our repo already PROVES loop3's output value:
      `RealModexpLoop3EBase.rowLoop3_reads_external_exponent` (Loop3EBase.lean:1071)
  from a clean `ExpModNStepInvE ... 1 S 0 g` input, the loop3 gate
  `rowLoop3QuantumModPE` lands `ExpModNStepInvE ... (g_p^S % p) S 0 (loop3 g)`.
  The (F0) footprint clause of `ExpModNStepInvE` (Loop3EBase.lean:105-108) pins
  the y-register content to `expMulInputOf .. y ..`, whose y-range is the
  `encodeReg` of `y`.  So loop3's y-register at the dense stride-1 base
  `loop3YBase w3 w3 bits = 1 + 2*(w3+w3) + (2*bits+1)` reads `y.testBit k` -- the
  plain-contiguous residue.  This is EXACTLY what the source states.

  ## What this file delivers (a pure BIT-form bridge; loop3 semantics untouched)

    * `expModNStepInvE_yreg_bits` -- the E-variant of the proven Framed extractor
      `RealModexpCosetHsrcbit.expModNStepInvFramed_yreg_bits`: from
      `ExpModNStepInvE w3 w3 bits numWin numExpWin eBase y e s g` with `EBaseOK`,
      for every `i < numWin*w3`,
          g (loop3YBase w3 w3 bits + i) = y.testBit i.
      (The y-register at the dense base holds `y` bit-by-bit.)  GENERIC.

    * `rowLoop3_hylow` -- the PAYOFF: chaining `rowLoop3_reads_external_exponent`
      into the extractor + the `window` decomposition identity, the loop3 OUTPUT
      y-register at `srcBase := loop3YBase w3 w3 bits3` reads the window bit
          (loop3 g)(srcBase + j*w4 + i) = (window w4 (g_p^S % p) j).testBit i
      for `i < w4`, `j < numWin4`.  This is the EXACT `hylow` hypothesis of
      `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val`
      (Body.lean:475-480, with `y := g_p^S % p`), so that carried hypothesis can
      later be DISCHARGED by this lemma.

  ## Side-conditions (HONEST, all satisfiable)

    * `EBaseOK w3 w3 bits3 numWin3 numExpWin3 eBase` -- the loop3 exponent-register
      placement condition (already required by `rowLoop3_reads_external_exponent`).
    * `numWin3 * w3 = bits3` -- loop3's y-register width IS the residue width
      (`rowLoop3_reads_external_exponent`'s own `hbits`).
    * `numWin4 * w4 ≤ numWin3 * w3` -- loop4's windowing covers at most loop3's
      residue register (so every window index `j*w4+i < numWin3*w3 = bits3` stays
      inside the y-register range).  With `w4 = w3`, `numWin4 = numWin3` this is
      equality; in general the residue register is at least as wide as the windows
      loop4 reads.
    * `srcBase = loop3YBase w3 w3 bits3` (i.e. `1 + 2*(w3+w3) + (2*bits3+1)`) --
      the residue register base loop4 reads from IS loop3's y-register base.

  The `window` here is `RealModexpLoop1ContigFold.window w e j = (e/2^(j*w)) % 2^w`
  (confirmed the exact resolution used by the target `hylow`), and the window-bit
  sub-proof REUSES the 3-line pattern from
  `RealModexpPerPrimeDisjoint.perPrimeMiddleReuse_disjoint`'s `hwbit`
  (Disjoint.lean:387-390).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  NOT wired into any aggregate root.  ASCII-only comments.  READ-ONLY reuse of
  `rowLoop3_reads_external_exponent` / `ExpModNStepInvE` / `EBaseOK`
  (RealModexpLoop3EBase), `expMulInputOf_y` / `encodeReg` (WindowedExpStep /
  WindowedCircuit), `loop3YBase` (RealModexpAssembly), `window`
  (RealModexpLoop1ContigFold), `inBlock` (Adder).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3EBase
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold (window)

noncomputable section

/-============================================================================
  PART 1 -- THE E-VARIANT y-REGISTER EXTRACTOR.

  The `ExpModNStepInvE` (F0) clause forces the y-register content to the clean
  loaded `expMulInputOf .. y ..`, whose y-range is the `encodeReg` of `y`.  This
  MIRRORS the proven Framed extractor
  `RealModexpCosetHsrcbit.expModNStepInvFramed_yreg_bits`; the only difference is
  the invariant's frame clause is gated by `p < eBase` (via `EBaseOK`) rather than
  `p <= flagPos`.
============================================================================-/

/-- **★ The loop3 y-REGISTER HOLDS THE VALUE `y` bit-by-bit (E-variant).**

    From `ExpModNStepInvE w3 w3 bits numWin numExpWin eBase y e s g` (with the
    exponent-register placement `EBaseOK`), the y-register at the DENSE stride-1
    base `loop3YBase w3 w3 bits = 1 + 2*(w3+w3) + (2*bits+1)` holds `y` bit-by-bit:
    for every `i < numWin*w3`,

        g (loop3YBase w3 w3 bits + i) = y.testBit i.

    Proof: the (F0) clause forces `g p = expMulInputOf cuccaroAdder w3 w3 bits
    numWin numExpWin y e p` for `p` (i) off the adder block, (ii) not the flag,
    (iii) `< eBase`.  The y-register wire `p = loop3YBase w3 w3 bits + i` (with
    `i < numWin*w3`) is off the block (above it), not the flag, and BELOW `eBase`
    (by `EBaseOK`, whose first conjunct puts the flag below `eBase`, and the
    y-register below the flag).  Then `expMulInputOf_y` reduces to `encodeReg`,
    which at `yBase + i` is `y.testBit i`.  GENERIC in the whole layout. -/
theorem expModNStepInvE_yreg_bits
    (w3 bits numWin numExpWin eBase y e s : Nat) (g : Nat → Bool)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (hg : ExpModNStepInvE w3 w3 bits numWin numExpWin eBase y e s g) :
    ∀ i, i < numWin * w3 →
      g (loop3YBase w3 w3 bits + i) = y.testBit i := by
  intro i hi
  obtain ⟨hFin, _hE, _hD, _hG, _hFlag, _hV⟩ := hg
  -- the y-register wire; loop3YBase w3 w3 bits = 1 + 2*(w3+w3) + (2*bits+1).
  set p := loop3YBase w3 w3 bits + i with hp
  have hyBaseEq : loop3YBase w3 w3 bits = 1 + 2 * (w3 + w3) + (2 * bits + 1) := by
    unfold loop3YBase; rfl
  -- EBaseOK: the whole footprint (through the flag) sits below eBase.
  obtain ⟨hEB1, _hEB2⟩ := hEB
  -- (i) p is OFF the adder block [1+2(w3+w3), 1+2(w3+w3)+(2*bits+1)):
  have hblk : ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits + 1) p := by
    unfold inBlock; rw [hp, hyBaseEq]; omega
  -- (ii) p != flag  (flag = 1+2(w3+w3)+(2*bits+1)+numWin*w3+numExpWin*w3):
  have hflag : p ≠ 1 + 2 * (w3 + w3) + (2 * bits + 1) + numWin * w3 + numExpWin * w3 := by
    rw [hp, hyBaseEq]; omega
  -- (iii) p < eBase  (EBaseOK.1: flag < eBase; y-register wire <= flag - 1 < eBase):
  have hlt : p < eBase := by
    rw [hp, hyBaseEq]; omega
  -- (F0) forces the clean loaded content:
  have hclean := hFin p hblk hflag hlt
  rw [hclean]
  -- expMulInputOf on the y-register range = encodeReg of `y`, which at yBase+i is y.testBit i.
  have hspan : (cuccaroAdder.span bits) = 2 * bits + 1 := rfl
  have hp0 : p ≠ ulookup_ctrl_idx := by
    unfold ulookup_ctrl_idx; rw [hp, hyBaseEq]; omega
  have hplt : p < 1 + 2 * (w3 + w3) + cuccaroAdder.span bits + numWin * w3 := by
    rw [hspan, hp, hyBaseEq]; omega
  rw [FormalRV.Shor.WindowedCircuit.expMulInputOf_y cuccaroAdder w3 w3 bits numWin numExpWin y e p hp0 hplt]
  -- encodeReg (1+2(w3+w3)+span bits) (numWin*w3) y p = y.testBit (p - yBase) = y.testBit i
  unfold encodeReg
  rw [hspan]
  have hbaseEq : 1 + 2 * (w3 + w3) + (2 * bits + 1) = loop3YBase w3 w3 bits := hyBaseEq.symm
  rw [hbaseEq]
  rw [if_pos (by rw [hp]; omega)]
  congr 1
  rw [hp]; omega

/-============================================================================
  PART 2 -- THE window IDENTITY (reused sub-proof).

  `(window w4 v j).testBit i = v.testBit (j*w4 + i)` for `i < w4`, EXACTLY the
  `hwbit` sub-proof of `RealModexpPerPrimeDisjoint.perPrimeMiddleReuse_disjoint`
  (Disjoint.lean:387-390).  `window w4 v j = (v / 2^(j*w4)) % 2^w4`.
============================================================================-/

/-- **The window-bit identity** (REUSED 3-line pattern).  For `i < w4`,
    `(window w4 v j).testBit i = v.testBit (j*w4 + i)`. -/
theorem window_testBit (w4 v j i : Nat) (hi : i < w4) :
    (window w4 v j).testBit i = v.testBit (j * w4 + i) := by
  unfold window
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [hi, decide_true, Bool.true_and, Nat.add_comm i (j * w4)]

/-============================================================================
  PART 3 -- THE PAYOFF: `hylow` FROM loop3's PROVEN OUTPUT.
============================================================================-/

/-- **★ THE loop3-RESIDUE-to-WINDOW-BIT BRIDGE (`hylow`).**

    Chaining loop3's proven OUTPUT value (`rowLoop3_reads_external_exponent`:
    from a clean input the loop3 gate lands `ExpModNStepInvE ... (g_p^S % p) S 0`)
    into the y-register extractor + the window identity, the loop3 OUTPUT
    y-register at `srcBase := loop3YBase w3 w3 bits3` reads window `j`, bit `i`:

        (loop3 g)(srcBase + j*w4 + i) = (window w4 (g_p^S % p) j).testBit i

    for `i < w4`, `j < numWin4`.  This is the EXACT `hylow` hypothesis of
    `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val`, so that carried
    hypothesis can later be DISCHARGED by this lemma (with `y := g_p^S % p`).

    Side-conditions (all satisfiable): the loop3 value hyps of
    `rowLoop3_reads_external_exponent`; `hcover : numWin4*w4 <= numWin3*w3` (loop4
    windows cover at most loop3's residue register); and `hsrc : srcBase =
    loop3YBase w3 w3 bits3` (loop4 reads from loop3's y-register base). -/
theorem rowLoop3_hylow
    (w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase S : Nat)
    (w4 numWin4 srcBase : Nat) (g : Nat → Bool)
    -- loop3 value hyps (verbatim from rowLoop3_reads_external_exponent):
    (hw3 : 0 < w3) (hbits : numWin3 * w3 = bits3) (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits3)
    (hgg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 eBase)
    (hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 eBase 1 S 0 g)
    -- window / base placement side-conditions:
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = loop3YBase w3 w3 bits3) :
    ∀ j i, i < w4 → j < numWin4 →
      (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase) g)
        (srcBase + j * w4 + i) = (window w4 (g_p ^ S % p) j).testBit i := by
  intro j i hi hj
  -- (1) loop3 OUTPUT value: ExpModNStepInvE at y = g_p^S % p on the loop3 output.
  have hout :
      ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 eBase (g_p ^ S % p) S 0
        (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase) g) :=
    rowLoop3_reads_external_exponent w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase S
      hw3 hbits hp1 hp2 hgg hS hwin hEB g hgi
  -- (2) the window wire index and its two forms.
  --   srcBase + j*w4 + i = loop3YBase w3 w3 bits3 + (j*w4 + i).
  have hidxlt : j * w4 + i < numWin3 * w3 := by
    -- j*w4 + i < (j+1)*w4 <= numWin4*w4 <= numWin3*w3
    have h1 : (j + 1) * w4 ≤ numWin4 * w4 := Nat.mul_le_mul_right w4 (by omega)
    have h2 : (j + 1) * w4 = j * w4 + w4 := by ring
    omega
  -- (3) extract the y-register bit at that index from the loop3 output.
  have hbit :
      (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase) g)
        (loop3YBase w3 w3 bits3 + (j * w4 + i)) = (g_p ^ S % p).testBit (j * w4 + i) :=
    expModNStepInvE_yreg_bits w3 bits3 numWin3 numExpWin3 eBase (g_p ^ S % p) S 0
      (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 eBase) g)
      hEB hout (j * w4 + i) hidxlt
  -- (4) rewrite srcBase and re-associate the index, then apply the window identity.
  rw [hsrc, show loop3YBase w3 w3 bits3 + j * w4 + i = loop3YBase w3 w3 bits3 + (j * w4 + i) by omega]
  rw [hbit, window_testBit w4 (g_p ^ S % p) j i hi]

/-============================================================================
  PART 4 -- NON-VACUITY.

  The `window`-bit identity fires on a concrete NONZERO value.  At `v = 8`,
  `w4 = 2`: window 0 of 8 = `(8 / 2^0) % 4 = 0`, window 1 = `(8 / 2^2) % 4 = 2`.
  So `window 2 8 0 = 0` (all bits false) and `window 2 8 1 = 2` (bit 1 set):
  `(window 2 8 1).testBit 1 = true = (8).testBit (1*2 + 1) = (8).testBit 3`.
  This is CHEAP (`decide`); loop3's own #eval is heavy so we exercise the window
  bridge alone.
============================================================================-/

/-- **★ NON-VACUITY** of the window bridge on `v = 8`, `w4 = 2`.  Window 0 is all
    clean, window 1 = 2 (bit 1 set), and the identity matches `(8).testBit 3`. -/
theorem window_testBit_nonvacuity :
    window 2 8 0 = 0
    ∧ window 2 8 1 = 2
    ∧ (window 2 8 1).testBit 1 = (8 : Nat).testBit (1 * 2 + 1)
    ∧ (window 2 8 1).testBit 1 = true := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact window_testBit 2 8 1 1 (by decide)

/-! ## Verification gate. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow.expModNStepInvE_yreg_bits
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow.window_testBit
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow.rowLoop3_hylow
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow.window_testBit_nonvacuity

end

end FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow
