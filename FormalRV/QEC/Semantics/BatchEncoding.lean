/-
  FormalRV.QEC.Semantics.BatchEncoding
  ────────────────────────────────────
  **★★★ THE BRIDGE: A LOGICAL BATCH BECOMES A PHYSICAL OPERATOR SET.**

  `BatchWitness.witness_is_count_only` proves the gap this closes: a witness matched a library
  gadget by operator COUNT, so a library entry certified "a `t`-operator merge exists on this code",
  not "it measures THESE logicals".  The two sides speak different languages —

      `LTarget`             `(patch, logical, kind)`  — LOGICAL addresses
      `SympGadget.targets`  symplectic vectors        — PHYSICAL data qubits

  — and the translator is the encoding basis.  For `lpShorCode m` that is `lpShorBasis m`, whose
  rows are the physical supports of each logical `X̄ᵢ` / `Z̄ᵢ`.

  ## THE MAP

  Logical qubit `i` of the composite register is `perBlock · patch + logical`, so a ground factor
  `⟨p, l, k⟩` encodes to row `perBlock·p + l` of `B.X`, of `B.Z`, or (for `Y`) both.  A target is the
  GF(2) sum of its factors' encodings — the product of the Paulis they name.

  ## ★ WHAT THIS BUYS

  `encodedWitness` demands the library gadget's targets be *exactly* the encoded batch, so a witness
  now certifies that the gadget measures the operators the program named.  §4 exhibits the
  discrimination `witness_is_count_only` could not make: two same-width batches on different
  logicals, one witnessed and one not, against the same library.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BatchWitness
import FormalRV.QEC.Semantics.EncBasisDirectSum
import FormalRV.QEC.Semantics.SimSquareControls
import FormalRV.QEC.Semantics.LPGadgetSuite
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BE

open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.LPSuite (lpBatch2 lpBatch2_verifies)
open FormalRV.QEC.Semantics.BR (batchRank)

/-! ## §1. ★★ ENCODING A LOGICAL FACTOR TO A PHYSICAL PAULI. -/

/-- The composite logical index of `(patch, logical)` when each block carries `perBlock` logicals. -/
def logicalIndex (perBlock : Nat) (f : GFactor) : Nat := perBlock * f.patch + f.logical

/-- **★★ THE PHYSICAL PAULI A LOGICAL FACTOR NAMES**, as a symplectic vector on `n` data qubits.
`X̄` contributes an X-sector row, `Z̄` a Z-sector row, `Ȳ` both — which is why the target type had to
be symplectic before this bridge could exist at all. -/
def encodeFactor (n perBlock : Nat) (B : EncBasis) (f : GFactor) : SPauli :=
  let i := logicalIndex perBlock f
  match f.kind with
  | PKind.x => B.X.getD i (zero_vec n) ++ zero_vec n
  | PKind.z => zero_vec n ++ B.Z.getD i (zero_vec n)
  | PKind.y => B.X.getD i (zero_vec n) ++ B.Z.getD i (zero_vec n)

/-- A logical product encodes to the GF(2) sum of its factors — the product of the Paulis. -/
def encodeGTarget (n perBlock : Nat) (B : EncBasis) (t : GTarget) : SPauli :=
  t.foldl (fun acc f => vec_xor acc (encodeFactor n perBlock B f)) (zero_vec (2 * n))

/-- **★★★ THE BATCH, ENCODED.**  Env-relative, because `LFactor`'s indices are `IdxExpr`. -/
def encodeBatch (n perBlock : Nat) (B : EncBasis) (env : String → Nat)
    (ts : List LTarget) : BoolMat :=
  ts.map (fun t => encodeGTarget n perBlock B (groundTarget env t))

/-! ## §2. ★★★ THE STRENGTHENED WITNESS. -/

/-- **★★★ A BATCH IS ENCODED-WITNESSED** when the library holds a VERIFIED gadget whose targets are
exactly the encoded batch — not merely one of the same width.

This is what `BatchWitness.witnessedBatch` could not say. -/
def encodedWitness (n perBlock : Nat) (B : EncBasis) (lib : BW.GadgetLib) (env : String → Nat)
    (ts : List LTarget) : Bool :=
  decide (batchRank env ts = ts.length)
    && lib.any (fun g => g.verify && decide (g.targets = encodeBatch n perBlock B env ts))

/-- An encoded witness is a witness — so everything `BatchWitness` proves still applies. -/
theorem encoded_is_witnessed (n perBlock : Nat) (B : EncBasis) (lib : BW.GadgetLib)
    (env : String → Nat) (ts : List LTarget)
    (h : encodedWitness n perBlock B lib env ts = true) :
    BW.witnessedBatch lib env ts = true := by
  unfold encodedWitness at h
  unfold BW.witnessedBatch
  refine (Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp h).1, ?_⟩
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  rcases List.any_eq_true.mp h2 with ⟨g, hg, hgv⟩
  refine List.any_eq_true.mpr ⟨g, hg, ?_⟩
  have hv : g.verify = true := ((Bool.and_eq_true _ _).mp hgv).1
  have he : g.targets = encodeBatch n perBlock B env ts :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp hgv).2
  refine (Bool.and_eq_true _ _).mpr ⟨hv, decide_eq_true ?_⟩
  rw [he]
  show (encodeBatch n perBlock B env ts).length = ts.length
  simp [encodeBatch]

/-- **★★★ AND THE GADGET MEASURES THE OPERATORS THE PROGRAM NAMED.**  The conclusion the count-only
witness could not reach: the exhibited gadget's target list IS the encoded batch. -/
theorem encoded_gadget_measures_the_batch (n perBlock : Nat) (B : EncBasis) (lib : BW.GadgetLib)
    (env : String → Nat) (ts : List LTarget)
    (h : encodedWitness n perBlock B lib env ts = true) :
    ∃ g ∈ lib, g.verify = true ∧ g.targets = encodeBatch n perBlock B env ts := by
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  rcases List.any_eq_true.mp h2 with ⟨g, hg, hgv⟩
  exact ⟨g, hg, ((Bool.and_eq_true _ _).mp hgv).1,
         of_decide_eq_true ((Bool.and_eq_true _ _).mp hgv).2⟩

/-! ## §3. ★★ THE `lp15` INSTANCE. -/

/-- The register: `m` blocks of `lp15`, three logicals each. -/
def lpBasis (m : Nat) : EncBasis := DS.lpShorBasis m
def lpPerBlock : Nat := 3

def e0 : String → Nat := fun _ => 0

/-- `X̄₀` of block 0, as an `LTarget`. -/
def tX0 : LTarget := [⟨.lit 0, .lit 0, PKind.x⟩]
/-- `X̄₁` of block 0. -/
def tX1 : LTarget := [⟨.lit 0, .lit 1, PKind.x⟩]
/-- `Z̄₀` of block 0. -/
def tZ0 : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩]

/-- **★★ THE BRIDGE COMPUTES THE RIGHT PHYSICAL SUPPORTS.**  `X̄₀` of `lp15` is `X₂X₃`, and the
encoder produces exactly that symplectic vector — measured against `LPLogicalBasis`, not assumed. -/
theorem encode_X0_is_X2X3 :
    encodeBatch 15 lpPerBlock (lpBasis 1) e0 [tX0]
      = [ (ind 15 [2,3]) ++ zero_vec 15 ] := by decide

/-- ...and `X̄₁` is `X₀X₄`, on a disjoint support. -/
theorem encode_X1_is_X0X4 :
    encodeBatch 15 lpPerBlock (lpBasis 1) e0 [tX1]
      = [ (ind 15 [0,4]) ++ zero_vec 15 ] := by decide

/-- ...and `Z̄₀` lands in the Z sector, as `Z₂Z₆`. -/
theorem encode_Z0_is_Z2Z6 :
    encodeBatch 15 lpPerBlock (lpBasis 1) e0 [tZ0]
      = [ zero_vec 15 ++ (ind 15 [2,6]) ] := by decide

/-- **★★★ THE `t = 2` BATCH ENCODES TO `LPGadgetSuite.lpBatch2`'S TARGETS.**  So the gadget verified
in §3 of that module is exactly the gadget this program's batch needs — the two sides finally name
the same object. -/
theorem encode_batch2_matches_the_gadget :
    encodeBatch 15 lpPerBlock (lpBasis 1) e0 [tX0, tX1] = lpBatch2.targets := by decide

/-! ## §4. ★★★ THE DISCRIMINATION THE COUNT-ONLY WITNESS COULD NOT MAKE. -/

/-- A library holding only the verified `t = 2` gadget for `{X̄₀, X̄₁}`. -/
def lib2 : BW.GadgetLib := [lpBatch2]

theorem lib2_ok : BW.libOK lib2 = true := by
  show (lpBatch2.verify && true) = true
  rw [lpBatch2_verifies]
  rfl

/-- **★★★ THE RIGHT BATCH IS WITNESSED.** -/
theorem right_batch_is_witnessed :
    encodedWitness 15 lpPerBlock (lpBasis 1) lib2 e0 [tX0, tX1] = true := by decide

/-- **★★★ AND A DIFFERENT BATCH OF THE SAME WIDTH IS NOT.**  `{X̄₀, Z̄₀}` is two independent logical
operators — same count, same rank — and the library's gadget does not measure them.  The count-only
witness accepted this; the encoded one refuses it.

This is the theorem `BatchWitness.witness_is_count_only` said was missing. -/
theorem wrong_batch_is_refused :
    encodedWitness 15 lpPerBlock (lpBasis 1) lib2 e0 [tX0, tZ0] = false := by decide

/-- **★★ AND THE REFUSAL IS NOT A RANK FAILURE** — the wrong batch is perfectly independent, so it
passes the first conjunct and is refused purely for naming operators the gadget does not measure. -/
theorem wrong_batch_is_independent :
    batchRank e0 [tX0, tZ0] = 2 ∧ ([tX0, tZ0] : List LTarget).length = 2 := by
  refine ⟨by rfl, by decide⟩

/-- **★★ THE COUNT-ONLY WITNESS ACCEPTS WHAT THE ENCODED ONE REJECTS.**  Both statements about the
same batch and the same library — the exact gap this module closes. -/
theorem encoding_strictly_strengthens :
    BW.witnessedBatch lib2 e0 [tX0, tZ0] = true
    ∧ encodedWitness 15 lpPerBlock (lpBasis 1) lib2 e0 [tX0, tZ0] = false := by
  refine ⟨by decide, by decide⟩

/-! ## §5. THE GATE. -/

#verify_clean encoded_is_witnessed
#verify_clean encoded_gadget_measures_the_batch
#verify_clean encode_X0_is_X2X3
#verify_clean encode_X1_is_X0X4
#verify_clean encode_Z0_is_Z2Z6
#verify_clean encode_batch2_matches_the_gadget
#verify_clean lib2_ok
#verify_clean right_batch_is_witnessed
#verify_clean wrong_batch_is_refused
#verify_clean wrong_batch_is_independent
#verify_clean encoding_strictly_strengthens

end FormalRV.QEC.Semantics.BE
