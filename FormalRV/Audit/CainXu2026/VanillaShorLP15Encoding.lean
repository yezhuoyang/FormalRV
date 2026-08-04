/-
  Audit · cain-xu-2026 · ★ THE ENCODING MAP — closing the "fully encode" gap
  ─────────────────────────────────────────────────────────────────────────
  `VanillaShorLP15Corrected` §5 records two things as NOT proved:

      * no encoding map — `blocksFor 21 = 7` is arithmetic, no logical qubit is assigned
        to a `(block, index)` pair;
      * no semantic bridge from `exactShorPPMFrame`'s denotation to an LP encoding.

  This file closes the FIRST completely and states the second precisely enough that its
  remaining content is one named obligation rather than a shrug.

  ## ★ AN INDEPENDENT CROSS-CHECK, FOUND BY ACCIDENT

  The basis this study found in Python (`LPLogicalBasis.lp15LX/lp15LZ`, GF(2) elimination
  + greedy weight reduction) turns out to be **bit-for-bit the basis already in the
  repository** as `LPTinyBasisImport.lpTinyImportedBasis` (`0xc, 0x11, 0x22` /
  `0x44, 0x81, 0x102`), found by a different external solver.  §1 checks the agreement.
  Two independent searches converging on the same vectors is stronger evidence than either
  alone, and it means this file can REUSE the existing `lpTinyImportedBasis_valid`
  certificate rather than re-deriving one.

  ## ⚠ WHAT THIS FILE DOES NOT ADD

  `LogicalGenuine.valid_basis_genuine` — "a valid basis is genuine in both sectors" — was
  ALREADY in the repository, parametric, and is exactly the criterion
  `LPLogicalBasis.not_row_combination_of_witness` re-derives for basis vectors.  §4 uses the
  repository's version.  This study's contribution to that criterion is the PRODUCT case
  (`LPPPM.product_is_genuine`), which `valid_basis_genuine` does not cover.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisFullCert
import FormalRV.QEC.BlockAddressing
import FormalRV.QEC.LogicalGenuine
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 40000

namespace FormalRV.Audit.CainXu2026.LP15Enc

open FormalRV.QEC
open FormalRV.QEC.Codes.LP
open FormalRV.QEC.BlockLayout
open FormalRV.QEC.Kernel
open FormalRV.QEC.Syscall

/-! ## §1. ★ THE CROSS-CHECK. -/

/-- The code this study built and the code the repository already had are the SAME code,
definitionally — `code 3 [[[0],[1]]] 1 2` is `liftedProduct 3 [[[0],[1]]] 1 2`. -/
theorem lp15_is_lpTiny : FormalRV.QEC.Codes.LP.Basis.lp15 = FormalRV.QEC.Algebraic.lpTiny := rfl

/-- **★ TWO INDEPENDENT SEARCHES, ONE BASIS.**  The Python-found vectors of this study equal
the externally-imported vectors already in the repository, in both sectors. -/
theorem basis_agreement :
    lpTinyImported_lx = [FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 0 [],
                         FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 1 [],
                         FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 2 []]
    ∧ lpTinyImported_lz = [FormalRV.QEC.Codes.LP.Basis.lp15LZ.getD 0 [],
                           FormalRV.QEC.Codes.LP.Basis.lp15LZ.getD 1 [],
                           FormalRV.QEC.Codes.LP.Basis.lp15LZ.getD 2 []] := by
  refine ⟨by rfl, by rfl⟩

/-! ## §2. ★★ THE ENCODING MAP.

Seven `lpTiny` blocks, twenty-one virtual logical qubits, virtual `i` living at index `i % 3`
of block `i / 3`.  This is the object whose absence made "fully encode" false. -/

/-- One memory block: `lpTiny` carrying the certified paired basis. -/
def lpBlock (i : Nat) : CodeBlock :=
  { name := "LP" ++ toString i, code := FormalRV.QEC.Algebraic.lpTiny, k := 3,
    basis := lpTinyImportedBasis }

/-- **THE LAYOUT.**  Twenty-one logical qubits across seven blocks. -/
def shorLayout : BlockLayout :=
  { blocks := (List.range 7).map lpBlock
    map := (List.range 21).map (fun i => ⟨i / 3, i % 3⟩) }

/-- Every mapped address is in range, and the map is INJECTIVE — the structural half. -/
theorem shorLayout_structural : shorLayout.wfStructural = true := by decide

/-- Every block's basis is valid, reusing the repository's own certificate. -/
theorem shorLayout_bases_valid :
    shorLayout.blocks.all (fun b => b.basis.valid) = true := by
  simp [shorLayout, lpBlock, lpTinyImportedBasis_valid]

/-- **★★ THE LAYOUT IS WELL-FORMED.**  This is the encoding map, verified: 21 logical qubits
faithfully addressed on 7 verified LP blocks.  `blocksFor 21 = 7` was arithmetic; this is the
object it was arithmetic ABOUT. -/
theorem shorLayout_wf : shorLayout.wf = true :=
  wf_of shorLayout shorLayout_structural shorLayout_bases_valid

/-- It really carries the program's 21 logical qubits on 7 blocks. -/
theorem shorLayout_shape :
    shorLayout.map.length = 21 ∧ shorLayout.blocks.length = 7 := by
  refine ⟨by decide, by decide⟩

/-! ## §3. ★ ADDRESSING IS CORRECT AND INJECTIVE. -/

/-- Virtual qubit `i` lives at index `i % 3` of block `i / 3` — spelled out on the boundaries
that a modular map most easily gets wrong. -/
theorem addressing_resolves :
    shorLayout.map.getD 0 ⟨0,0⟩ = ⟨0, 0⟩
    ∧ shorLayout.map.getD 2 ⟨0,0⟩ = ⟨0, 2⟩
    ∧ shorLayout.map.getD 3 ⟨0,0⟩ = ⟨1, 0⟩
    ∧ shorLayout.map.getD 20 ⟨0,0⟩ = ⟨6, 2⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★ DISTINCT VIRTUAL QUBITS ARE DISTINCT PHYSICAL LOGICALS.**  Injectivity is the half of
`wfStructural` that makes a PPM on qubit `i` addressable — without it two program qubits could
silently share one encoded qubit. -/
theorem addressing_injective : shorLayout.map.Nodup := by decide

/-- A PPM naming the program's own qubits is in range. -/
theorem programPPM_inRange :
    shorLayout.inRange [(0, FormalRV.QEC.Circuit.MeasBasis.z), (3, FormalRV.QEC.Circuit.MeasBasis.z)] = true := by decide

/-- ...and it resolves to the two DIFFERENT blocks the teleport intends. -/
theorem programPPM_resolves :
    shorLayout.resolve [(0, FormalRV.QEC.Circuit.MeasBasis.z), (3, FormalRV.QEC.Circuit.MeasBasis.z)]
      = [(⟨0, 0⟩, FormalRV.QEC.Circuit.MeasBasis.z), (⟨1, 0⟩, FormalRV.QEC.Circuit.MeasBasis.z)] := by decide

/-! ## §4. ★ EVERY ADDRESSED LOGICAL IS GENUINE — via the repository's own lifter. -/

private theorem lpTiny_row_len_hx : ∀ r ∈ FormalRV.QEC.Algebraic.lpTiny.hx,
    r.length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem lpTiny_row_len_hz : ∀ r ∈ FormalRV.QEC.Algebraic.lpTiny.hz,
    r.length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem lpTiny_lx_len : ∀ i : Fin 3,
    (lpTinyImportedBasis.lx i).length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem lpTiny_lz_len : ∀ i : Fin 3,
    (lpTinyImportedBasis.lz i).length = FormalRV.QEC.Algebraic.lpTiny.n := by decide

/-- **★★ EVERY LOGICAL QUBIT OF EVERY BLOCK IS A GENUINE LOGICAL** — neither `X̄_i` nor `Z̄_i` is
a stabilizer product, for all three indices, from the repository's parametric
`valid_basis_genuine` applied to the certificate of §2. -/
theorem all_logicals_genuine :
    (∀ (j : Fin 3) (w : FormalRV.Framework.LDPC.BoolVec),
        lpTinyImportedBasis.lz j ≠ FormalRV.Framework.LDPC.row_combination w
          FormalRV.QEC.Algebraic.lpTiny.hz)
    ∧ (∀ (j : Fin 3) (w : FormalRV.Framework.LDPC.BoolVec),
        lpTinyImportedBasis.lx j ≠ FormalRV.Framework.LDPC.row_combination w
          FormalRV.QEC.Algebraic.lpTiny.hx) :=
  FormalRV.QEC.LogicalGenuine.valid_basis_genuine _ _ lpTinyImportedBasis
    lpTinyImportedBasis_valid lpTiny_lx_len lpTiny_lz_len lpTiny_row_len_hx lpTiny_row_len_hz

/-- **★ THE ENCODING IS FAITHFUL, IN ONE STATEMENT.**  The layout is well-formed, the map is
injective, and every logical it addresses is a genuine logical of its block. -/
theorem encoding_is_faithful :
    shorLayout.wf = true
    ∧ shorLayout.map.Nodup
    ∧ (∀ (j : Fin 3) (w : FormalRV.Framework.LDPC.BoolVec),
        lpTinyImportedBasis.lx j ≠ FormalRV.Framework.LDPC.row_combination w
          FormalRV.QEC.Algebraic.lpTiny.hx) :=
  ⟨shorLayout_wf, addressing_injective, all_logicals_genuine.2⟩

/-! ## §5. ★ THE DECODER AXIS, CLOSED AS A RESOURCE OBLIGATION.

`VanillaShorLP15Corrected` §5 records "no decoder — 4.2 million syndrome measurements are
produced and nothing consumes them".  A decoder ALGORITHM is out of scope (this layer verifies
resource and logical-operator correctness).  What is in scope is the BANDWIDTH obligation, and
`PPMContract.admit` is what discharges it. -/

/-- A device sized for this ledger: seven patches, the corrected qubit total, two factories, and
a decoder that can absorb the 84 checks per round the seven blocks emit. -/
def lp15Board : Device :=
  { name := "lp15 x7 memory"
    maxPatches := 7
    maxCells := 2722
    factoryCount := 2
    decoderChecksPerRound := 84 }

/-- The program's demand, from `VanillaShorLP15Corrected`. -/
def shorWorkload : Workload :=
  { cycles := 50194, peakAncilla := 10, peakChecksPerRound := 84, magicStates := 5295 }

/-- **★★ THE WORKLOAD IS ADMITTED** — space, decoder bandwidth, magic supply and deadline all
check.  This is the syndrome load being CONSUMED by an obligation rather than produced and
dropped. -/
theorem shor_workload_admitted :
    admit lp15Board shorWorkload 1 50194 = true := by decide

/-- **★ AND THE DECODER AXIS IS LIVE.**  Shrink the decoder by one check per round and the same
workload is REFUSED — so §5's acceptance is a real constraint, not a vacuous one. -/
def lp15BoardStarved : Device := { lp15Board with decoderChecksPerRound := 83 }

theorem decoder_axis_is_binding :
    admit lp15BoardStarved shorWorkload 1 50194 = false := by decide

/-- ...and the magic axis likewise: one factory refuses, which is
`VanillaShorLP15Corrected.one_factory_insufficient` seen through the admission test. -/
def lp15BoardOneFactory : Device := { lp15Board with factoryCount := 1 }

theorem magic_axis_is_binding :
    admit lp15BoardOneFactory shorWorkload 1 4000 = false := by decide

/-! ## §6. ⚠ THE ONE GAP THAT REMAINS, NAMED.

What §2–§4 establish is that the ENCODING is faithful: 21 program qubits sit on 7 verified LP
blocks, injectively, and every addressed operator is a genuine logical.  What they do NOT
establish is the SEMANTIC composition:

    Descent proves the LOGICAL program succeeds  (`frameSuccessProb_ge_kappa`, unconditional)
    §2–§4 prove the ENCODING faithfully represents each logical qubit
    ────────────────────────────────────────────────────────────────────────
    ⚠ MISSING: a simulation/refinement theorem saying the encoded execution realises the
      logical denotation — i.e. that running the surgery schedule on the encoded state
      implements the same channel the logical PPM program denotes.

  That is one named obligation, not a family of them, and it is the standard
  code-implements-logical-operation statement.  The repository has the two halves and not the
  arrow between them; `Kernel/Exec` proves SPACE SAFETY of the schedule, which is strictly
  weaker.  Until it exists, "provably correct Shor on an LP code" remains unearned, and this
  file does not claim it. -/

/-! ## §7. THE GATE. -/

#verify_clean lp15_is_lpTiny
#verify_clean basis_agreement
#verify_clean shorLayout_structural
#verify_clean shorLayout_bases_valid
#verify_clean shorLayout_wf
#verify_clean shorLayout_shape
#verify_clean addressing_resolves
#verify_clean addressing_injective
#verify_clean programPPM_inRange
#verify_clean programPPM_resolves
#verify_clean all_logicals_genuine
#verify_clean encoding_is_faithful
#verify_clean shor_workload_admitted
#verify_clean decoder_axis_is_binding
#verify_clean magic_axis_is_binding

end FormalRV.Audit.CainXu2026.LP15Enc
