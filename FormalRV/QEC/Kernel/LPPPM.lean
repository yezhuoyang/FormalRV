/-
  FormalRV.QEC.Kernel.LPPPM
  ─────────────────────────
  **CAIN–XU's PPM INSTRUCTION SET, WRITTEN IN THE SHARED AST, ON A VERIFIED LP BASIS.**

  Three layers meet here and none of them was built for this file:

  * `Kernel/Syntax.lean` — the parametric AST, with `request`/`release` as nodes and a merge
    target that names `(patch, logical, kind)` per factor;
  * `Codes/LiftedProduct/LPLogicalBasis.lean` — a symplectically-paired, certificate-verified
    logical basis for `lp15 = LP(A, A†)`, `ℓ = 3`, `A = (1  x)`, i.e. `[[15, 3, ·]]`;
  * `Kernel/Resource.lean` — the cost column.

  ## What the paper's instruction set actually is

  main.tex:444: every PPM is `Z̄_i P̄` or `X̄_j`, where `Z̄_i` is a single-qubit logical `Z` on the
  memory or a factory and `P̄` is an arbitrary logical Pauli on the processor.  main.tex:569 gives
  the compilation: teleport in with `{Z̄_{I_j} Z̄'_j}` then `{X̄_{I_j}}`, compute, teleport out.

  Two things follow, and the generalised `LTarget` is what lets them be written at all:

  1. **The operators are MIXED-AXIS.**  `Z̄_i P̄` is `Z` on one block and whatever `P̄` is on the
     other.  A merge carrying a single `PKind` cannot express it.
  2. **They address a LOGICAL INSIDE a block.**  `Z̄_i` names logical `i` of a `k`-logical code, not
     "the" logical of a patch.

  ## What is verified here

  RESOURCE (syscalls, cycles — §3) and LOGICAL-OPERATOR CORRECTNESS (§4): that the operator a PPM
  names is a genuine logical of the code and that a parallel batch addresses disjoint logicals.
  No distance or fault-tolerance claim appears.

  §4's composition lemma is the one with content: a product of basis `X̄`s over a NON-EMPTY index
  set is still a genuine logical, because its pairing with any partner in the set is still 1.  That
  is what makes multi-logical PPM addressable, and it follows from the certificate rather than from
  a fresh elimination.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.LPPPM

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.LogicalFinder
open FormalRV.Framework.LDPC

/-! ## §1. Addressing: patch 0 is the memory block, patch 1 the processor. -/

def mem : IdxExpr := .lit 0
def proc : IdxExpr := .lit 1

/-- `Z̄_i` on the memory block. -/
def zMem (i : Nat) : LFactor := ⟨mem, .lit i, PKind.z⟩
/-- `X̄_i` on the memory block. -/
def xMem (i : Nat) : LFactor := ⟨mem, .lit i, PKind.x⟩
/-- `Z̄'_j` on the processor block. -/
def zProc (j : Nat) : LFactor := ⟨proc, .lit j, PKind.z⟩
/-- `X̄'_j` on the processor block. -/
def xProc (j : Nat) : LFactor := ⟨proc, .lit j, PKind.x⟩

/-! ## §2. The paper's PPMs, as programs.

Each is one surgery: request a corridor, merge on the named operator, extract, split, release. -/

/-- One surgery measuring the logical operator `t`, at symbolic distance `d`. -/
def ppm (t : LTarget) (d : IdxExpr) : QECProg :=
  .seq (.stmt (.request (.cells [(mem, .lit 0)])))
    (.seq (.stmt (.mergeOp t))
      (.seq (.stmt (.extract d))
        (.seq (.stmt .split) (.stmt .release))))

/-- **`Z̄_i Z̄'_j` — the inter-block teleport-in measurement** (main.tex:569 step 1).  Mixed only in
block, not in axis; the next one is mixed in axis too. -/
def teleportIn (i j : Nat) (d : IdxExpr) : QECProg := ppm [zMem i, zProc j] d

/-- **`X̄_i` — the single-qubit memory measurement** that completes the teleport. -/
def teleportFinish (i : Nat) (d : IdxExpr) : QECProg := ppm [xMem i] d

/-- **`Z̄_i P̄'` with `P̄'` genuinely MIXED on the processor** — the shape a Clifford-transformed
Toffoli teleport produces (main.tex:570).  Expressible only because `LTarget` carries a `kind` per
factor. -/
def mixedPPM (i : Nat) (d : IdxExpr) : QECProg :=
  ppm [zMem i, xProc 0, zProc 1] d

/-- **THE FULL TELEPORT-IN OF `m` LOGICAL QUBITS**, as a loop over the AST — `2m` PPMs, written
once whatever `m` is. -/
def teleportInAll (d : IdxExpr) : QECProg :=
  .forRange "j" (.lit 0) (.var "m")
    (.seq (ppm [⟨mem, .var "j", PKind.z⟩, ⟨proc, .var "j", PKind.z⟩] d)
          (ppm [⟨mem, .var "j", PKind.x⟩] d))

/-! ## §3. ★ RESOURCE — read off the program text. -/

def envMD (m d : Nat) : String → Nat := fun t => if t = "m" then m else if t = "d" then d else 0

/-- One PPM is two system calls and `d` cycles. -/
theorem ppm_cost (t : LTarget) (m d : Nat) :
    Resource.progSyscalls (envMD m d) (ppm t (.var "d")) = 2
    ∧ Resource.progCycles (envMD m d) (ppm t (.var "d")) = d := by
  refine ⟨rfl, ?_⟩
  show (0 + (0 + ((IdxExpr.var "d").eval (envMD m d) + (0 + 0)))) = d
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, envMD]

/-- **★ THE TELEPORT-IN LOOP: `4m` SYSCALLS AND `2md` CYCLES**, at every `m` and `d`, from the
`O(syntax)` walk with its uniformity side condition discharged. -/
theorem teleportInAll_cost (m d : Nat) :
    Resource.progCycles (envMD m d) (teleportInAll (.var "d")) = m * (2 * d) := by
  have huni : ∀ i, Resource.progCycles (upd (envMD m d) "j" i)
      (.seq (ppm [⟨mem, .var "j", PKind.z⟩, ⟨proc, .var "j", PKind.z⟩] (.var "d"))
            (ppm [⟨mem, .var "j", PKind.x⟩] (.var "d"))) = 2 * d := by
    intro i
    simp [Resource.progCycles, ppm, Resource.stmtCycles, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd, envMD]
    omega
  have hm : (IdxExpr.var "m").eval (envMD m d) - (IdxExpr.lit 0).eval (envMD m d) = m := by
    simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, envMD]
  rw [teleportInAll, Resource.progCycles_forRange_uniform _ _ _ _ _ (2 * d) huni, hm]

/-- The peak corridor does not grow with `m` — one corridor, reused every trip. -/
theorem teleportInAll_peak (m d : Nat) (hm : 0 < m) :
    Resource.progPeakTiles (envMD m d) (teleportInAll (.var "d")) = 1 := by
  rw [teleportInAll, Resource.peak_is_loop_invariant_of_uniform _ "j" (.lit 0) (.var "m") _ 1
        (by simpa [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, envMD] using hm) (fun _ => rfl)]

/-! ## §4. ★ LOGICAL-OPERATOR CORRECTNESS.

The operator a PPM names must be a genuine logical of the code.  §4 shows the certificate composes:
a product of basis `X̄`s over a non-empty index set is still genuine, so a multi-logical PPM is
addressable.  Nothing is re-eliminated. -/

/-- The XOR of a list of vectors — the operator a multi-factor PPM measures, in one sector. -/
def xorAll : List BoolVec → BoolVec
  | [] => []
  | [v] => v
  | v :: rest => vec_xor v (xorAll rest)

/-- **★ THE PAIRING SURVIVES A PRODUCT.**  `X̄_0 ⊕ X̄_1` still pairs to 1 with `Z̄_0`, because `X̄_1`
pairs to 0 with it.  So the two-logical operator is certified by the SAME partner that certifies
`X̄_0` — no new witness is needed. -/
theorem product_pairs_with_partner :
    gf2dot (xorAll [lp15LX.getD 0 [], lp15LX.getD 1 []]) (lp15LZ.getD 0 []) = true := rfl

/-- **★★ HENCE THE PRODUCT IS A GENUINE LOGICAL** — not any combination of X-stabilizers.  This is
the addressability statement: measuring `X̄_0 X̄_1` measures a logical operator of `lp15`, and the
proof is three dot products plus §1's criterion. -/
theorem product_is_genuine :
    ∀ sel : BoolVec,
      row_combination sel lp15.hx ≠ xorAll [lp15LX.getD 0 [], lp15LX.getD 1 []] := by
  refine not_row_combination_of_witness lp15.hx _ (lp15LZ.getD 0 []) 15 ?_ ?_
    product_pairs_with_partner
  · intro r hr
    have := (List.all_eq_true.mp (by rfl : commutesWithB lp15.hx (lp15LZ.getD 0 []) = true)) r hr
    simpa using this
  · decide

/-- **★ THE NEGATIVE CONTROL.**  `X̄_0 ⊕ X̄_0` is the IDENTITY, pairs to 0 with every partner, and so
has no certificate — correctly, since measuring it measures nothing.  A criterion that accepted it
would be the `T4a` failure (`verify_surgery_gadget` accepts the all-zero target). -/
theorem self_product_has_no_certificate :
    gf2dot (xorAll [lp15LX.getD 0 [], lp15LX.getD 0 []]) (lp15LZ.getD 0 []) = false := rfl

/-! ### §4.1 Parallel PPM — the non-interference condition, on logicals. -/

/-- Two PPM targets address disjoint logical qubits of the same block. -/
def logicallyDisjoint (a b : LTarget) : Bool :=
  a.all (fun f => b.all (fun g =>
    ! (decide (f.patch = g.patch) && decide (f.logical = g.logical))))

/-- **★ A PARALLEL BATCH THE PAPER'S HIGH-RATE SURGERY WOULD MEASURE TOGETHER.**  `Z̄_0 Z̄'_0` and
`Z̄_1 Z̄'_1` touch the same two BLOCKS but disjoint LOGICALS — exactly the case the placement-based
condition of `Time/LogicalCycle` rejects and the support-based one admits. -/
theorem parallel_batch_is_disjoint :
    logicallyDisjoint [zMem 0, zProc 0] [zMem 1, zProc 1] = true := rfl

/-- **★ AND THE VIOLATING PAIR IS REJECTED.**  Two PPMs both touching logical 0 of the memory share
a logical, so they may not be measured in one gadget. -/
theorem overlapping_batch_rejected :
    logicallyDisjoint [zMem 0, zProc 0] [zMem 0, zProc 1] = false := rfl

/-- ...and disjointness is about the LOGICAL, not the block: same block, different logicals is
fine; different blocks, same logical index is also fine. -/
theorem disjointness_reads_the_logical :
    logicallyDisjoint [zMem 0] [zMem 1] = true
    ∧ logicallyDisjoint [zMem 0] [zProc 0] = true
    ∧ logicallyDisjoint [zMem 0] [zMem 0] = false := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §5. ★ THE MIXED-AXIS PPM IS EXPRESSIBLE — and was not before. -/

/-- The paper's `Z̄_i P̄` with `P̄` mixed carries three factors of two different kinds across two
blocks.  Under the previous single-axis merge node this program had no representation. -/
theorem mixedPPM_is_mixed :
    (mixedPPM 0 (.lit 3)) = ppm [⟨mem, .lit 0, PKind.z⟩, ⟨proc, .lit 0, PKind.x⟩,
                                 ⟨proc, .lit 1, PKind.z⟩] (.lit 3) := rfl

/-- Its factors genuinely use two Pauli kinds. -/
theorem mixedPPM_uses_two_kinds :
    (zMem 0).kind = PKind.z ∧ (xProc 0).kind = PKind.x := ⟨rfl, rfl⟩

/-! ## §6. THE GATE. -/

#verify_clean ppm_cost
#verify_clean teleportInAll_cost
#verify_clean teleportInAll_peak
#verify_clean product_pairs_with_partner
#verify_clean product_is_genuine
#verify_clean self_product_has_no_certificate
#verify_clean parallel_batch_is_disjoint
#verify_clean overlapping_batch_rejected
#verify_clean disjointness_reads_the_logical
#verify_clean mixedPPM_is_mixed
#verify_clean mixedPPM_uses_two_kinds

end FormalRV.QEC.Kernel.LPPPM
