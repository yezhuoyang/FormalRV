/-
  FormalRV.QEC.Parametric.Wellformed
  ──────────────────────────────────
  **QUBIT-INDEX CORRECTNESS FOR THE LOWERING.**  Theorems only (house rule: spec ⟂ proof).

  The first thing that can be wrong about a lowering is not its physics but its ARITHMETIC: a joint
  support of the wrong width silently addresses the wrong physical qubits.  `vec_xor` truncates to
  the SHORTER argument (LDPCMatrix.lean:49-52), so a single patch whose logical operator is not
  exactly `code.n` bits wide would shrink the whole board's support and shift every subsequent
  patch's qubits — with no error anywhere.

  These theorems rule that out at GENERAL parameters: general patch count, general code, general
  Pauli product.  Nothing here is decided at a numeral.

  ⚠ SCOPE.  This file establishes that the support VECTOR is laid out correctly.  It does NOT
  establish that the surgery is a fault-tolerant lattice-surgery seam — the merge this lowering
  currently builds is `canonicalXSurgery`, whose ancilla is ONE qubit
  (XSurgeryBuilder.lean:41-51), an algebraic gauge-fixing stand-in rather than a ~d-qubit
  geometric seam.  Index correctness is necessary, not sufficient.
-/
import FormalRV.QEC.Parametric.Lower
import FormalRV.QEC.LatticeSurgery.SurgeryReadout
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric

open FormalRV.QEC
open FormalRV.QEC.LogicalLayout
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryReadout (vec_xor_length)

/-! ## §1. When is a board well shaped? -/

/-- **A board is WELL SHAPED** when every patch's logical operators are exactly as wide as the
patch.  This is the hypothesis that makes qubit indices line up; without it `vec_xor`'s truncation
silently corrupts the layout. -/
def BoardWF (blocks : List CodeBlock) : Prop :=
  ∀ (i : Nat) (h : i < blocks.length) (j : Fin blocks[i].k),
    (blocks[i].basis.lx j).length = blocks[i].code.n ∧
    (blocks[i].basis.lz j).length = blocks[i].code.n

/-! ## §2. Every block contributes exactly its own width. -/

/-- `zero_vec n` is `n` bits wide. -/
theorem zero_vec_len (n : Nat) : (zero_vec n).length = n := by
  simp [zero_vec]

/-- **The fold preserves width.**  Each `vec_xor` step keeps the accumulator at `blk.code.n`,
because both arguments are that wide — the truncation never fires. -/
theorem blockSupp_length (blocks : List CodeBlock) (P : PauliProduct)
    (i : Nat) (h : i < blocks.length) (hwf : BoardWF blocks) :
    (blockSupp blocks P i).length = blocks[i].code.n := by
  unfold blockSupp
  rw [List.getElem?_eq_getElem h]
  -- the accumulator starts at the right width and every step preserves it
  induction (slotsInBlock blocks P i) with
  | nil => simpa using zero_vec_len blocks[i].code.n
  | cons s rest ih =>
      simp only [List.foldr_cons]
      split
      · rename_i hk
        split
        · rw [vec_xor_length, ih, (hwf i h ⟨s.1, hk⟩).1]; omega
        · rw [vec_xor_length, ih, (hwf i h ⟨s.1, hk⟩).2]; omega
        · exact ih
      · exact ih

/-! ## §3. The board-wide support is exactly the composite's width.

This is the statement that the qubit indices are right: `boardSupp` produces a vector whose length
equals `(compositeOf blocks).n`, so patch `i`'s bits sit at the offset `compositeOf` gives them and
nothing is shifted. -/

/-- **★ THE INDEX-CORRECTNESS THEOREM.**  On a well-shaped board, the joint support of ANY Pauli
product is exactly as wide as the composite code — at every patch count and every code. -/
theorem boardSupp_length (blocks : List CodeBlock) (P : PauliProduct) (hwf : BoardWF blocks) :
    (boardSupp blocks P).length = (compositeOf blocks).n :=
  jointSupport_length blocks _ (fun i h => blockSupp_length blocks P i h hwf)

/-- Consequently the support is a well-formed target for the surgery: `mergeGadget` receives a
vector of exactly the merged code's data width. -/
theorem boardSupp_fits_merge (blocks : List CodeBlock) (P : PauliProduct) (d bound : Nat)
    (hwf : BoardWF blocks) :
    (boardSupp blocks P).length + (mergeGadget blocks (boardSupp blocks P) d bound).ancilla_n
      = (mergeGadget blocks (boardSupp blocks P) d bound).merged_n := by
  rw [boardSupp_length blocks P hwf]
  rfl

/-! ## §4. The demo board is well shaped — the hypothesis is INHABITED.

A `BoardWF`-shaped hypothesis that no board satisfies would make §3 vacuous.  This exhibits a
witness.  (`suppRow d s` is `(List.range (d*d)).map …`, RotatedSurface.lean:65-66, so the rotated
surface code's logical operators are exactly `d*d = code.n` bits wide.) -/

/-- A patch built from `rotatedSurface d` with `suppRow`-based logical operators is well shaped, at
EVERY distance `d` — not just at the demo's `d = 3`. -/
theorem rotatedPatch_wf (d : Nat) (name : String)
    (lxs lzs : Fin 1 → List Nat) :
    BoardWF [{ name := name, code := FormalRV.QEC.Codes.Surface.rotatedSurface d, k := 1,
               basis := ⟨fun j => FormalRV.QEC.Codes.Surface.suppRow d (lxs j),
                         fun j => FormalRV.QEC.Codes.Surface.suppRow d (lzs j)⟩ }] := by
  intro i h j
  have hi : i = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using h)
  subst hi
  constructor <;> simp [FormalRV.QEC.Codes.Surface.suppRow,
                        FormalRV.QEC.Codes.Surface.rotatedSurface]

/-! ## §5. THE GATE. -/

#verify_clean zero_vec_len
#verify_clean blockSupp_length
#verify_clean boardSupp_length
#verify_clean boardSupp_fits_merge
#verify_clean rotatedPatch_wf

end FormalRV.QEC.Parametric
