/-
  FormalRV.Audit.GidneyEkera2021.ModExpAtStreamReduction — generalize the concrete measured/reversible
  reduction block `egRfree` from a single-base power stream `a^(2^i)` to an ARBITRARY per-iterate constant
  stream `C : ℕ → ℕ` (with per-index inverse `Cinv`), then instantiate with the EH constant stream.

  KEY REUSE (no 20-theorem re-parameterization): `ModExpAtUnmul.block_matches_residue_direct_unconditional`
  already proves the concrete block `egRfree … (unmulConcrete …) i` maps `encodeDataZeroAnc x` to
  `encodeDataZeroAnc ((a^(2^i) · x) % N)` for ANY base `a` and iterate `i`.  Taking iterate-index `0` with
  base `C i` gives multiplier `(C i)^(2^0) = C i` — an arbitrary per-iterate constant.  So the
  stream-parametric block and its residue theorem are DIRECT corollaries; QROM/Cuccaro/divModN/reversible
  uncompute proofs are reused untouched.

  HONEST SCOPE (do NOT overclaim): this proves the optimized measured/reversible ARITHMETIC block can
  realize each EH stream multiplier `C i · x`.  It does NOT establish the full GE2021 optimized
  exponent-window / semi-classical-QFT / coset-runway resource weld (main.tex §windowed arithmetic l.551,
  construction summary l.1007), and the bare `modExpAt` Toffoli count does NOT ride this object (the block
  carries extra reduction + reversible-uncompute + in-place-multiply terms).  No sorry/axioms/native.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtUnmul
import FormalRV.Shor.EHConstStream
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ModExpAtStreamReduction

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Audit.GidneyEkera2021.ModExpAtReductionDirect (egRfree)
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (unmulConcrete block_matches_residue_direct_unconditional)
open FormalRV.BQAlgo (encodeDataZeroAnc)
open FormalRV.Shor.EHConstStream
  (ehConstStream ehConstStreamInv ehConstStream_mul_inv_mod)

/-- **Stream-parametric reduction block.**  The concrete measured/reversible `egRfree` block with base
    `C i` at iterate-index `0`.  Its multiplier is `(C i)^(2^0) = C i`, so this realizes an ARBITRARY
    per-iterate constant `C i` — not only a single-base power `a^(2^i)`.  Definitionally a special case of
    the existing `egRfree` (the literal measured `multiplyAddAt` `G2` is present; uncompute is the concrete
    reversible `unmulConcrete`). -/
noncomputable def egRfreeStream (w bits numWin cm N : Nat) (C : Nat → Nat) (i : Nat) : EGate :=
  egRfree w bits numWin cm N (C i) (unmulConcrete w bits numWin (C i)) 0

/-- **★ Stream reduction residue (unconditional).**  The stream block maps
    `encodeDataZeroAnc x ↦ encodeDataZeroAnc ((C i · x) % N)`, given `x < N` and per-index invertibility
    `C i · Cinv i % N = 1`.  Instantiates `block_matches_residue_direct_unconditional` at iterate-index `0`
    with base `C i` (so `a^(2^i)` becomes `(C i)^(2^0) = C i`). -/
theorem egRfreeStream_matchesResidue_unconditional
    (w bits numWin cm N : Nat) (C Cinv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hcm : cm ≤ bits)
    (i x : Nat) (hx : x < N) (h_inv : C i * Cinv i % N = 1) :
    EGate.applyNat (egRfreeStream w bits numWin cm N C i)
        (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
      = encodeDataZeroAnc bits (2 * w + 2 * bits + 3) ((C i * x) % N) := by
  have h := block_matches_residue_direct_unconditional w bits numWin cm N (C i) (Cinv i)
    hw hbits hb1 hN1 hN2 hcm h_inv 0 x hx
  simpa [egRfreeStream, pow_zero, pow_one] using h

/-- **★ EH stream reduction residue.**  The stream reduction block instantiated with the EH constant
    stream realizes each EH per-control multiplier: it maps `encodeDataZeroAnc x ↦ encodeDataZeroAnc
    ((ehConstStream … i · x) % N)`.  Reuses `egRfreeStream_matchesResidue_unconditional` +
    `ehConstStream_mul_inv_mod` (per-index invertibility).

    SCOPE: shows the optimized measured/reversible arithmetic block CAN realize each EH stream multiplier.
    NOT a claim that the full optimized exponent-window / semi-classical-QFT / coset-runway resource weld
    is closed, nor that the paper `modExpAt` count rides this exact object. -/
theorem ehConstStream_egRfree_matchesResidue
    (w bits numWin cm N a b g ginv y_inv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hcm : cm ≤ bits)
    (i x : Nat) (hx : x < N)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    EGate.applyNat (egRfreeStream w bits numWin cm N (ehConstStream g y_inv N a b) i)
        (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
      = encodeDataZeroAnc bits (2 * w + 2 * bits + 3)
          ((ehConstStream g y_inv N a b i * x) % N) :=
  egRfreeStream_matchesResidue_unconditional w bits numWin cm N
    (ehConstStream g y_inv N a b) (ehConstStreamInv ginv y_inv_inv N a b)
    hw hbits hb1 hN1 hN2 hcm i x hx
    (ehConstStream_mul_inv_mod g ginv y_inv y_inv_inv N a b i hN1 hg hyi)

#verify_clean FormalRV.Audit.GidneyEkera2021.ModExpAtStreamReduction.egRfreeStream_matchesResidue_unconditional
#verify_clean FormalRV.Audit.GidneyEkera2021.ModExpAtStreamReduction.ehConstStream_egRfree_matchesResidue

end FormalRV.Audit.GidneyEkera2021.ModExpAtStreamReduction
