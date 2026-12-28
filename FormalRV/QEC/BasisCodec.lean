import FormalRV.QEC.LDPCMatrix

/-!
# Compact bitset encoding of imported GF(2) vectors

This module gives the compact lossless encoding for GF(2) vectors imported from the external solver
pipeline (`scripts/validation/find_logicals.py`): `bitsToVec` decodes a bitset `Nat` into a
width-`w` `BoolVec` (bit `j` is entry `j`), `vecToBits` encodes one, and `bitsToVec_length` gives
the decoded width. The generated `*BasisImport.lean` files write each vector as a hex literal, about
4 bits per character instead of about 7 characters per bit for `[true, false, …]` literals.

Nothing about the encoding is trusted: where a generated file carries certificate theorems
(`LogicalBasis.valid` by kernel `decide`), they operate on the decoded vectors against the real
check matrices and the symplectic δ-pairing, so a decoding error cannot silently pass.
-/

namespace FormalRV.QEC

open FormalRV.Framework.LDPC

/-- Decode a bitset `Nat` into a width-`w` `BoolVec` (bit `j` = entry `j`). -/
def bitsToVec (w : Nat) (bits : Nat) : BoolVec :=
  (List.range w).map bits.testBit

/-- Encode a `BoolVec` as its bitset `Nat`. -/
def vecToBits (v : BoolVec) : Nat :=
  v.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0

@[simp] theorem bitsToVec_length (w bits : Nat) :
    (bitsToVec w bits).length = w := by
  simp [bitsToVec]

/-- The encoding round-trips on one concrete vector. The general round trip is not proved; the
certificates of the generated files are stated on the decoded vectors and do not need it. -/
example :
    bitsToVec 5 (vecToBits [true, false, true, true, false])
      = [true, false, true, true, false] := by decide

end FormalRV.QEC
