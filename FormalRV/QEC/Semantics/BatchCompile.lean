/-
  FormalRV.QEC.Semantics.BatchCompile
  ───────────────────────────────────
  **★★★ THE COMPILER TREATS A PARALLEL LAYER DIFFERENTLY — AND ONLY WHEN IT MAY.**

  Every earlier module answered "is this batch legitimate?".  This one makes the answer change what
  the compiler emits:

      layer is encoded-witnessed  →  ONE seam   (`surgeryBatchBlock`),  cycles = d
      otherwise                   →  k seams    (`serialBlocks`),       cycles = k·d

  So the high-rate speedup is not a claim a program can make about itself.  It is a consequence of a
  VERIFIED GADGET being present in the library the compiler was given, and a program compiled
  against an empty library falls back to low-rate surgery automatically.

  ## ★ WHAT MAKES THIS DIFFERENT FROM `Adapt.compileFor`

  `Adapt` chose a code distance to fit a machine's deadline — a resource decision.  Here the choice
  is a CORRECTNESS one: the compiler may only emit `mergeBatch` when something has proved a gadget
  exists that measures exactly those logicals.  §3 proves every batch the compiler emits is
  witnessed, so the guarantees of `BatchWitness` and `BatchEncoding` apply to compiler output rather
  than to hand-written programs.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BatchEncoding
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BC

open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.BS
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.BE
open FormalRV.QEC.Semantics.Symp

/-! ## §1. ★★ THE LAYERED SOURCE. -/

/-- A source program whose statements are PPM LAYERS: a layer names several logical operators
intended to be measured together. -/
inductive BatchStmt where
  /-- One logical operator. -/
  | single (t : LTarget)
  /-- **A PARALLEL LAYER** — the intent that these be measured in one merge. -/
  | layer (ts : List LTarget)

abbrev BatchProg := List BatchStmt

/-- The compiler's fixed parameters: the code width, logicals per block, the encoding basis, and
the gadget library it may draw on. -/
structure CompilerEnv where
  dataN : Nat
  perBlock : Nat
  basis : EncBasis
  lib : BW.GadgetLib

/-! ## §2. ★★★ THE COMPILER. -/

/-- **★★★ ONE LAYER, TWO LOWERINGS.**  A witnessed layer becomes ONE seam; anything else is
serialised into low-rate gadgets.  The compiler never emits a `mergeBatch` it cannot justify. -/
def lowerLayer (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (ts : List LTarget) : QECProg :=
  if encodedWitness C.dataN C.perBlock C.basis C.lib env ts then
    surgeryBatchBlock L d ts
  else
    serialBlocks L d ts

def compileBatched (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr) :
    BatchProg → QECProg
  | [] => .skip
  | .single t :: p => .seq (surgeryOneBlock L d t) (compileBatched C env L d p)
  | .layer ts :: p => .seq (lowerLayer C env L d ts) (compileBatched C env L d p)

/-! ## §3. ★★★ THE COMPILER ONLY BATCHES WHAT IT MAY. -/

/-- **★★★ AN UNWITNESSED LAYER IS SERIALISED**, so the program still runs — it simply pays a
surgery window per operator, which is low-rate surgery and exactly what Cain–Xu's two headline
architectures do. -/
theorem unwitnessed_serialises (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (ts : List LTarget) (h : encodedWitness C.dataN C.perBlock C.basis C.lib env ts = false) :
    lowerLayer C env L d ts = serialBlocks L d ts := by
  unfold lowerLayer
  rw [h]
  rfl

/-- ...and a witnessed one is batched. -/
theorem witnessed_batches (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (ts : List LTarget) (h : encodedWitness C.dataN C.perBlock C.basis C.lib env ts = true) :
    lowerLayer C env L d ts = surgeryBatchBlock L d ts := by
  unfold lowerLayer
  rw [h]
  rfl

/-- **★★★ A LAYER IS BATCHED ONLY IF IT IS WITNESSED.**  Contrapositive of the guard, so every
`mergeBatch` the compiler emits carries an encoded witness — and hence, by
`BatchEncoding.encoded_gadget_measures_the_batch`, a VERIFIED gadget measuring exactly those
logicals. -/
theorem batched_implies_witnessed (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (ts : List LTarget) (hlen : ts ≠ [])
    (h : lowerLayer C env L d ts = surgeryBatchBlock L d ts) :
    encodedWitness C.dataN C.perBlock C.basis C.lib env ts = true := by
  cases hw : encodedWitness C.dataN C.perBlock C.basis C.lib env ts with
  | true => rfl
  | false =>
      exfalso
      rw [unwitnessed_serialises C env L d ts hw] at h
      have hm : progMaxBatch (serialBlocks L d ts) = progMaxBatch (surgeryBatchBlock L d ts) := by
        rw [h]
      rw [progMaxBatch_serial, progMaxBatch_batchBlock] at hm
      exact hlen (List.eq_nil_of_length_eq_zero hm.symm)

/-! ## §4. ★★★ THE LIBRARY CHANGES THE COMPILATION. -/

/-- The compiler configured with `lp15`'s encoding and the verified `t = 2` gadget. -/
def withGadget : CompilerEnv :=
  { dataN := 15, perBlock := lpPerBlock, basis := lpBasis 1, lib := lib2 }

/-- The same compiler with an EMPTY library — nothing has been verified for it. -/
def withoutGadget : CompilerEnv := { withGadget with lib := [] }

def srcLayer : BatchProg := [ .layer [tX0, tX1] ]

def demoL : Layout := { name := "demo", corridor := fun _ => .cells [(.lit 0, .lit 1)] }

/-- **★★★ SAME SOURCE, TWO LIBRARIES, DIFFERENT COST.**  With the verified gadget the layer costs
ONE surgery window; without it, two.  The speedup is a consequence of what has been PROVED to exist,
not of what the program asks for. -/
theorem library_changes_the_cost :
    progCycles e0 (compileBatched withGadget e0 demoL (.lit 25) srcLayer) = 25
    ∧ progCycles e0 (compileBatched withoutGadget e0 demoL (.lit 25) srcLayer) = 50 := by
  refine ⟨?_, ?_⟩
  · show progCycles e0 (.seq (lowerLayer withGadget e0 demoL (.lit 25) [tX0, tX1]) .skip) = 25
    rw [witnessed_batches withGadget e0 demoL (.lit 25) [tX0, tX1] (by decide)]
    show progCycles e0 (surgeryBatchBlock demoL (.lit 25) [tX0, tX1]) + 0 = 25
    rw [batch_cycles]
    rfl
  · show progCycles e0 (.seq (lowerLayer withoutGadget e0 demoL (.lit 25) [tX0, tX1]) .skip) = 50
    rw [unwitnessed_serialises withoutGadget e0 demoL (.lit 25) [tX0, tX1] (by decide)]
    show progCycles e0 (serialBlocks demoL (.lit 25) [tX0, tX1]) + 0 = 50
    rw [serial_cycles]
    rfl

/-- **★★★ AND THE SEAM COUNT DIFFERS** — one merge versus two.  This is the observable a resource
audit reads, so the audit's number now tracks whether a gadget was verified. -/
theorem library_changes_the_seams :
    progMerges e0 (compileBatched withGadget e0 demoL (.lit 25) srcLayer) = 1
    ∧ progMerges e0 (compileBatched withoutGadget e0 demoL (.lit 25) srcLayer) = 2 := by
  refine ⟨?_, ?_⟩
  · show progMerges e0 (.seq (lowerLayer withGadget e0 demoL (.lit 25) [tX0, tX1]) .skip) = 1
    rw [witnessed_batches withGadget e0 demoL (.lit 25) [tX0, tX1] (by decide)]
    show progMerges e0 (surgeryBatchBlock demoL (.lit 25) [tX0, tX1]) + 0 = 1
    rw [batch_seams]
  · show progMerges e0 (.seq (lowerLayer withoutGadget e0 demoL (.lit 25) [tX0, tX1]) .skip) = 2
    rw [unwitnessed_serialises withoutGadget e0 demoL (.lit 25) [tX0, tX1] (by decide)]
    show progMerges e0 (serialBlocks demoL (.lit 25) [tX0, tX1]) + 0 = 2
    show progMerges e0 (surgeryOneBlock demoL (.lit 25) tX0)
        + progMerges e0 (serialBlocks demoL (.lit 25) [tX1]) + 0 = 2
    show 0 + (1 + (0 + (0 + (0 + 0))))
        + (0 + (1 + (0 + (0 + (0 + 0)))) + 0) + 0 = 2
    omega

/-- **★★★ AND THE WRONG BATCH IS NOT BATCHED EVEN WITH THE LIBRARY PRESENT.**  `{X̄₀, Z̄₀}` has the
same width and the same rank as `{X̄₀, X̄₁}`, and the library holds a verified `t = 2` gadget — but
that gadget does not measure THESE operators, so the compiler serialises.

This is the encoding bridge doing work inside the compiler, not just inside a predicate. -/
theorem wrong_batch_is_not_batched :
    progMerges e0 (compileBatched withGadget e0 demoL (.lit 25) [ .layer [tX0, tZ0] ]) = 2 := by
  show progMerges e0 (.seq (lowerLayer withGadget e0 demoL (.lit 25) [tX0, tZ0]) .skip) = 2
  rw [unwitnessed_serialises withGadget e0 demoL (.lit 25) [tX0, tZ0] (by decide)]
  show progMerges e0 (serialBlocks demoL (.lit 25) [tX0, tZ0]) + 0 = 2
  show progMerges e0 (surgeryOneBlock demoL (.lit 25) tX0)
      + progMerges e0 (serialBlocks demoL (.lit 25) [tZ0]) + 0 = 2
  show 0 + (1 + (0 + (0 + (0 + 0))))
      + (0 + (1 + (0 + (0 + (0 + 0)))) + 0) + 0 = 2
  omega

/-! ## §5. ★★ THE COMPILED PROGRAM STILL RUNS. -/

/-- The syscall discipline's initial state: nothing held, no seam open. -/
def σ0 : Kernel.Syscall.SysState := ⟨false, false⟩

theorem oneBlock_scan (L : Layout) (d : IdxExpr) (t : LTarget) :
    Kernel.Syscall.syscallScan (surgeryOneBlock L d t) σ0 = some σ0 := rfl

theorem batchBlock_scan (L : Layout) (d : IdxExpr) (ts : List LTarget) :
    Kernel.Syscall.syscallScan (surgeryBatchBlock L d ts) σ0 = some σ0 := rfl

theorem serial_scan (L : Layout) (d : IdxExpr) : ∀ ts : List LTarget,
    Kernel.Syscall.syscallScan (serialBlocks L d ts) σ0 = some σ0
  | [] => rfl
  | t :: ts => by
      show (match Kernel.Syscall.syscallScan (surgeryOneBlock L d t) σ0 with
            | none => none
            | some τ => Kernel.Syscall.syscallScan (serialBlocks L d ts) τ) = some σ0
      rw [oneBlock_scan]
      exact serial_scan L d ts

/-- Either lowering returns the flags it was given. -/
theorem lowerLayer_scan (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (ts : List LTarget) : Kernel.Syscall.syscallScan (lowerLayer C env L d ts) σ0 = some σ0 := by
  cases hw : encodedWitness C.dataN C.perBlock C.basis C.lib env ts with
  | true => rw [witnessed_batches C env L d ts hw]; exact batchBlock_scan L d ts
  | false => rw [unwitnessed_serialises C env L d ts hw]; exact serial_scan L d ts

/-- **★★★ EVERY PROGRAM THE COMPILER EMITS IS SYSCALL-DISCIPLINED**, whichever branch each layer
took.  So the batching decision is invisible to the kernel's leak-freedom argument: a program
compiled against a rich library and the same program compiled against an empty one are both
accepted, and by `Syscall.syscallOK_sound` neither leaks a corridor. -/
theorem compiled_is_disciplined (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr) :
    ∀ p : BatchProg, Kernel.Syscall.syscallScan (compileBatched C env L d p) σ0 = some σ0
  | [] => rfl
  | .single t :: p => by
      show (match Kernel.Syscall.syscallScan (surgeryOneBlock L d t) σ0 with
            | none => none
            | some τ => Kernel.Syscall.syscallScan (compileBatched C env L d p) τ) = some σ0
      rw [oneBlock_scan]
      exact compiled_is_disciplined C env L d p
  | .layer ts :: p => by
      show (match Kernel.Syscall.syscallScan (lowerLayer C env L d ts) σ0 with
            | none => none
            | some τ => Kernel.Syscall.syscallScan (compileBatched C env L d p) τ) = some σ0
      rw [lowerLayer_scan]
      exact compiled_is_disciplined C env L d p

theorem compiled_syscallOK (C : CompilerEnv) (env : String → Nat) (L : Layout) (d : IdxExpr)
    (p : BatchProg) : Kernel.Syscall.syscallOK (compileBatched C env L d p) = true :=
  decide_eq_true (compiled_is_disciplined C env L d p)

/-- **★★ AND THE COST GAP IS THE WHOLE POINT** — the witnessed lowering is strictly cheaper once the
layer is at least two wide, which is the definition of a speedup. -/
theorem batching_is_strictly_cheaper (L : Layout) (env : String → Nat) (d : IdxExpr)
    (ts : List LTarget) (hk : 2 ≤ ts.length) (hd : 0 < d.eval env) :
    progCycles env (surgeryBatchBlock L d ts) < progCycles env (serialBlocks L d ts) :=
  speedup_is_strict L d env ts hk hd

/-! ## §6. THE GATE. -/

#verify_clean batched_implies_witnessed
#verify_clean unwitnessed_serialises
#verify_clean witnessed_batches
#verify_clean library_changes_the_cost
#verify_clean library_changes_the_seams
#verify_clean wrong_batch_is_not_batched
#verify_clean oneBlock_scan
#verify_clean batchBlock_scan
#verify_clean serial_scan
#verify_clean lowerLayer_scan
#verify_clean compiled_is_disciplined
#verify_clean compiled_syscallOK
#verify_clean batching_is_strictly_cheaper

end FormalRV.QEC.Semantics.BC
