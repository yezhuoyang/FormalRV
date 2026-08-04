/-
  FormalRV.Shor.ProgramAdapters.GE2021.Phaseup.Table
  ─────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the phaseup's TABLE is the paper's EXOR/zeta transform — as a THEOREM,
  transplanted from the repo's existing ANF machinery.  Nothing else.

  ## What this replaces

  `GidneyPrograms.lean` checks the round trip with a `#guard`.  A `#guard` is the untrusted
  evaluator: it creates no declaration and cannot be `#verify_clean`-gated.  The mathematics it
  approximates was already proved, at `FormalRV/Arithmetic/PowerProductLookup/ANF.lean`:

  * `anf_eval` (:57) — the GF(2) zeta involution over `Finset (Fin w)`, fully general;
  * `anf_eval_bit_bool` (:109) — its Bool/output-wire form;
  * `anf_eval_decodeReg` (:157) — **the circuit form**, indexed by the repository's REAL address
    decoder `decodeReg`, so it speaks about the same `Nat` address the circuit decodes rather than
    an abstract `Finset`.

  All three are live and `#verify_clean`.  So no new mathematics is written here: §1 pins the
  shipped `Nat`-bitmask table as a gated theorem, and §2 records that the ∀-parameter form already
  exists and must not be restated.

  ## Why `tbarGE` is not simply defined by the ANF fold

  `tbarGE` lives in `GidneyPrograms.lean`, which is in the FROZEN program layer (`check_layering`
  R8: that layer may import only itself, `Core/*` and Mathlib).  `ANF.lean` is neither, and it
  carries Mathlib's `Finset`/`ZMod` machinery.  So the frozen layer keeps a self-contained
  COMPUTABLE definition and the PROOF lives here, one tier up — which is the same split the QROM
  column uses (∀-parameter theory + the shipped configuration pinned by `decide`).
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Arithmetic.PowerProductLookup.ANF
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021Phaseup

open FormalRV.Shor.Program.GidneyPrograms (tSrc tbarGE)
open FormalRV.Arithmetic.PowerProductLookup

set_option autoImplicit false

/-! ## §1. The shipped table, at the shipped parameters

The GE2021 lookup-add runs at `w = 3`, so `kL = w/2 = 1` and `kH = w - w/2 = 2`.  `tbarGE`'s row
layout is `row = j * 2^kL + l` and bit `h` of that row is the coefficient of monomial `(h, l)`. -/

/-- Submask test on `Nat` bitmasks, matching `tbarGE`'s own. -/
def subMask (s a : Nat) : Bool := s &&& a == s

/-- The phase the phaseup accumulates at address `(h, l)` for output bit `j`: one CZ per set
coefficient whose monomial is a submask of the address.  `H*_h` reads 1 exactly when `h ⊆ AH`, so
this is the sum the circuit actually applies. -/
def phaseAcc (kL kH j h l : Nat) : Bool :=
  (List.range (2 ^ kH)).foldl (fun acc h' =>
    (List.range (2 ^ kL)).foldl (fun a2 l' =>
      if subMask h' h && subMask l' l
         && (((tbarGE tSrc kL kH) (j * 2 ^ kL + l')) >>> h') % 2 == 1
      then !a2 else a2) acc) false

/-- **★ THE ROUND TRIP, AS A THEOREM.**  At every output bit and every address of the shipped
shape, the phase the phaseup accumulates is exactly the source table's bit — so `Tbar` really is
the EXOR transform of the table the QROM reads, and the phaseup applies the intended phase.

This is the `#guard` in `GidneyPrograms.lean` promoted to a gated declaration. -/
theorem tbar_roundTrip_shipped :
    ∀ j < 4, ∀ h < 4, ∀ l < 2,
      phaseAcc 1 2 j h l = (((tSrc ((h <<< 1) + l)) >>> j) % 2 == 1) := by decide

/-- **★ ANTI-VACUITY.**  An all-zero table would satisfy the round trip trivially, and a table equal
to its source would mean the transform did nothing.  Neither holds. -/
theorem tbar_nondegenerate :
    (∃ r < 8, tbarGE tSrc 1 2 r ≠ 0) ∧ (∃ r < 8, tbarGE tSrc 1 2 r ≠ tSrc r) := by decide

/-! ## §2. …and the ∀-parameter statement is ALREADY PROVED — do not restate it

`anf_eval_decodeReg` (`ANF.lean:157`) is the general form: XOR-folding the enabled monomials' ANF
coefficients over the ON address wires yields `(T (decodeReg addr w f)).testBit j`, at EVERY width,
layout, table and state.  It is live and `#verify_clean`.

§1 is that identity at the shipped bitmask encoding.  What is NOT written here is a copy of the
general theorem under a local name: a restatement whose proof term is the original adds a
declaration and no content, and it is the kind of duplication this refactor exists to remove.  The
remaining work to connect §1 to it generically is a bitmask-to-`Finset (Fin w)` transport
(`natAddr` / `wireSubsetAt` are the existing bridge), NOT any new mathematics about the transform.
-/

end FormalRV.Shor.ProgramAdapters.GE2021Phaseup

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Phaseup.tbar_roundTrip_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021Phaseup.tbar_nondegenerate
