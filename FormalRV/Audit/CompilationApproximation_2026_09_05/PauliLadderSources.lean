import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliSpecification
import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliSeqSpecification
import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLoopSpecification
import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCondSpecification
import FormalRV.Examples.Pauli.Proof
import FormalRV.Examples.PauliSeq.Proof
import FormalRV.Examples.PauliLoop.Proof
import FormalRV.Examples.PauliCond.Proof

/-! The four pure-frame source premises are inhabited by the existing `.prog` proofs. Each
actual source execution is pinned to the command those proofs are stated about, so the four
program endpoints hold without any semantic hypothesis. The compiler endpoints themselves are
unchanged; this file only supplies their source premise. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLadderSources

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.LegacyOperationResources

/-! ## `Pauli` -/

theorem pauli_block : PauliSpecification.original = FormalRV.Examples.Pauli.pauliReq := rfl

theorem pauli_source (dim n : Nat) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliSpecification.sourceGs 4 [] dim
      (PauliSpecification.parameters n) 0 PauliSpecification.source S) :
    S = Com.embedU (BaseUCom.X 0) := by
  unfold PendingCompiler.SourceAt at h
  change some (Com.embedU (BaseUCom.X (0 + 0))) = some S at h
  cases h
  rfl

theorem pauli_source_spec (fuel dim D n : Nat) (h0 : 0 < D) (hfit : D < dim) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliSpecification.sourceGs 4 [] dim
      (PauliSpecification.parameters n) 0 PauliSpecification.source S) :
    specTriple PauliSpecification.original PauliSpecification.original_defs fuel
      (Obligation.ctxOfEnv dim (PauliSpecification.parameters n)) dim S := by
  rw [pauli_source dim n S h, pauli_block]
  exact FormalRV.Examples.Pauli.pauli_correct _ fuel _ dim (by omega)

/-- `Pauli` without a semantic premise: the source row is the existing proof. -/
theorem pauli_program (fuel dim D n : Nat) (h0 : 0 < D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt PauliSpecification.sourceGs 4 [] dim
        (PauliSpecification.parameters n) 0 PauliSpecification.source S ∧
      ScopedInterpretation.denote Synthesis.truncate PauliSpecification.saved.file.gadgets 64 []
        dim (.lit D) (.lit D) (.lit D) (PauliSpecification.parameters n)
        PauliSpecification.saved.body = some actual ∧
      ResolvedFullSpec.approxSpecTriple PauliSpecification.saved.spec
        PauliSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSpecification.parameters n)) dim actual ∧
      specOutcomesOf PauliSpecification.saved.spec PauliSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSpecification.parameters n)) dim actual ∧
      CountsAt PauliSpecification.saved.resource PauliSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSpecification.parameters n))
        (PauliSpecification.generated dim D).target.out (PauliSpecification.parameters n) [] ∧
      ErrorAt PauliSpecification.saved.resource PauliSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSpecification.parameters n)) 0 ∧
      AccessCapacity.Admitted (PauliSpecification.generated dim D).target.out
        (PauliSpecification.parameters n) [] (fun _ ↦ 0) :=
  PauliSpecification.verified_program fuel dim D n h0 hfit
    (fun S h ↦ pauli_source_spec fuel dim D n h0 hfit S h)

/-! ## `PauliSeq` -/

theorem seq_block : PauliSeqSpecification.original = FormalRV.Examples.PauliSeq.seqReq := rfl

theorem seq_source (dim n : Nat) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliSeqSpecification.sourceGs 4 [] dim
      (PauliSeqSpecification.parameters n) 0 PauliSeqSpecification.source S) :
    S = Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 1)) := by
  unfold PendingCompiler.SourceAt at h
  change some (Com.useq (Com.embedU (BaseUCom.X (0 + 0))) (Com.embedU (BaseUCom.X (0 + 1))))
    = some S at h
  cases h
  rfl

theorem seq_source_spec (fuel dim D n : Nat) (h1 : 1 < D) (hfit : D < dim) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliSeqSpecification.sourceGs 4 [] dim
      (PauliSeqSpecification.parameters n) 0 PauliSeqSpecification.source S) :
    specTriple PauliSeqSpecification.original PauliSeqSpecification.original_defs fuel
      (Obligation.ctxOfEnv dim (PauliSeqSpecification.parameters n)) dim S := by
  rw [seq_source dim n S h, seq_block]
  exact FormalRV.Examples.PauliSeq.seq_correct _ fuel _ dim (by omega)

/-- `PauliSeq` without a semantic premise: the source row is the existing proof. -/
theorem seq_program (fuel dim D n : Nat) (h1 : 1 < D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt PauliSeqSpecification.sourceGs 4 [] dim
        (PauliSeqSpecification.parameters n) 0 PauliSeqSpecification.source S ∧
      ScopedInterpretation.denote Synthesis.truncate PauliSeqSpecification.saved.file.gadgets 64
        [] dim (.lit D) (.lit D) (.lit D) (PauliSeqSpecification.parameters n)
        PauliSeqSpecification.saved.body = some actual ∧
      ResolvedFullSpec.approxSpecTriple PauliSeqSpecification.saved.spec
        PauliSeqSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSeqSpecification.parameters n)) dim actual ∧
      specOutcomesOf PauliSeqSpecification.saved.spec PauliSeqSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSeqSpecification.parameters n)) dim actual ∧
      CountsAt PauliSeqSpecification.saved.resource PauliSeqSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSeqSpecification.parameters n))
        (PauliSeqSpecification.generated dim D).target.out
        (PauliSeqSpecification.parameters n) [] ∧
      ErrorAt PauliSeqSpecification.saved.resource PauliSeqSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliSeqSpecification.parameters n)) 0 ∧
      AccessCapacity.Admitted (PauliSeqSpecification.generated dim D).target.out
        (PauliSeqSpecification.parameters n) [] (fun _ ↦ 0) :=
  PauliSeqSpecification.verified_program fuel dim D n h1 hfit
    (fun S h ↦ seq_source_spec fuel dim D n h1 hfit S h)

/-! ## `PauliLoop` -/

theorem loop_block :
    PauliLoopSpecification.original = FormalRV.Examples.PauliLoop.loopReq := rfl

theorem loop_lookup (dim n : Nat) :
    (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n)).lookupVar "n" = (n : ℂ) := by
  rw [Obligation.ctxOfEnv_lookupVar dim _ [] "n" (by decide)]
  rfl

/-- The elaborated source loop is the ascending unrolling whose cells are single flips. -/
theorem loop_source (dim n : Nat) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliLoopSpecification.sourceGs 4 [] dim
      (PauliLoopSpecification.parameters n) 0 PauliLoopSpecification.source S) :
    S = (List.range n).foldl
      (fun acc k ↦ Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip := by
  unfold PendingCompiler.SourceAt at h
  change (FormalRV.QParam.unrollAsc (fun k ↦ Circ.X (.lit (0 + k))) (n - 0)).toBaseCom [] dim
    (PauliLoopSpecification.parameters n) 0 = some S at h
  rw [FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc [] dim _ 0 _
    (fun k ↦ Com.embedU (BaseUCom.X (0 + (0 + k)))) (fun _ ↦ rfl)] at h
  cases h
  simp only [Nat.sub_zero, Nat.zero_add]

theorem loop_source_spec (fuel dim D n : Nat) (hn : n ≤ D) (hfit : D < dim) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliLoopSpecification.sourceGs 4 [] dim
      (PauliLoopSpecification.parameters n) 0 PauliLoopSpecification.source S) :
    specTriple PauliLoopSpecification.original PauliLoopSpecification.original_defs fuel
      (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n)) dim S := by
  rw [loop_source dim n S h, loop_block]
  exact FormalRV.Examples.PauliLoop.loop_correct _ fuel _ dim n (loop_lookup dim n) (by omega)

/-- `PauliLoop` without a semantic premise: the source row is the existing proof. -/
theorem loop_program (fuel dim D n : Nat) (hn : n ≤ D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt PauliLoopSpecification.sourceGs 4 [] dim
        (PauliLoopSpecification.parameters n) 0 PauliLoopSpecification.source S ∧
      ScopedInterpretation.denote Synthesis.truncate PauliLoopSpecification.saved.file.gadgets
        64 [] dim (.lit D) (.lit D) (.lit D) (PauliLoopSpecification.parameters n)
        PauliLoopSpecification.saved.body = some actual ∧
      ResolvedFullSpec.approxSpecTriple PauliLoopSpecification.saved.spec
        PauliLoopSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n)) dim actual ∧
      specOutcomesOf PauliLoopSpecification.saved.spec PauliLoopSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n)) dim actual ∧
      CountsAt PauliLoopSpecification.saved.resource PauliLoopSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n))
        (PauliLoopSpecification.generated dim D).target.out
        (PauliLoopSpecification.parameters n) [] ∧
      ErrorAt PauliLoopSpecification.saved.resource PauliLoopSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliLoopSpecification.parameters n)) 0 ∧
      AccessCapacity.Admitted (PauliLoopSpecification.generated dim D).target.out
        (PauliLoopSpecification.parameters n) [] (fun _ ↦ 0) :=
  PauliLoopSpecification.verified_program fuel dim D n hn hfit
    (fun S h ↦ loop_source_spec fuel dim D n hn hfit S h)

/-! ## `PauliCond` -/

theorem cond_block :
    PauliCondSpecification.original = FormalRV.Examples.PauliCond.condReq := rfl

theorem cond_lookup_n (dim n cst : Nat) :
    (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)).lookupVar "n"
      = (n : ℂ) := by
  rw [Obligation.ctxOfEnv_lookupVar dim _ [] "n" (by decide)]
  rfl

theorem cond_lookup_cst (dim n cst : Nat) :
    (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)).lookupVar "cst"
      = (cst : ℂ) := by
  rw [Obligation.ctxOfEnv_lookupVar dim _ [] "cst" (by decide)]
  rfl

/-- Each elaborated trip is a parameter-selected flip or a skip; both arms are lowered. -/
theorem cond_cell (dim n cst k : Nat) :
    (if Nat.testBit cst (0 + k) = true then Circ.X (.lit (0 + k)) else Circ.skip).toBaseCom
        [] dim (PauliCondSpecification.parameters n cst) 0
      = some (if Nat.testBit cst (0 + k) = true
          then Com.embedU (BaseUCom.X (0 + (0 + k))) else Com.cskip) := by
  by_cases hb : Nat.testBit cst (0 + k) = true
  · simp only [hb, if_true]
    rfl
  · simp only [hb]
    rfl

theorem cond_source (dim n cst : Nat) (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliCondSpecification.sourceGs 4 [] dim
      (PauliCondSpecification.parameters n cst) 0 PauliCondSpecification.source S) :
    S = (List.range n).foldl
      (fun acc k ↦ Com.useq acc
        (if Nat.testBit cst k then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip := by
  unfold PendingCompiler.SourceAt at h
  change (FormalRV.QParam.unrollAsc
    (fun k ↦ if Nat.testBit cst (0 + k) = true then Circ.X (.lit (0 + k)) else Circ.skip)
    (n - 0)).toBaseCom [] dim (PauliCondSpecification.parameters n cst) 0 = some S at h
  rw [FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc [] dim _ 0 _
    (fun k ↦ if Nat.testBit cst (0 + k) = true
      then Com.embedU (BaseUCom.X (0 + (0 + k))) else Com.cskip)
    (fun k ↦ cond_cell dim n cst k)] at h
  cases h
  simp only [Nat.sub_zero, Nat.zero_add]

theorem cond_source_spec (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim)
    (S : BaseCom dim)
    (h : PendingCompiler.SourceAt PauliCondSpecification.sourceGs 4 [] dim
      (PauliCondSpecification.parameters n cst) 0 PauliCondSpecification.source S) :
    specTriple PauliCondSpecification.original PauliCondSpecification.original_defs fuel
      (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)) dim S := by
  rw [cond_source dim n cst S h, cond_block]
  exact FormalRV.Examples.PauliCond.cond_correct _ fuel _ dim n cst
    (cond_lookup_n dim n cst) (cond_lookup_cst dim n cst) (by omega)

/-- `PauliCond` without a semantic premise: the source row is the existing proof. -/
theorem cond_program (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt PauliCondSpecification.sourceGs 4 [] dim
        (PauliCondSpecification.parameters n cst) 0 PauliCondSpecification.source S ∧
      ScopedInterpretation.denote Synthesis.truncate PauliCondSpecification.saved.file.gadgets
        64 [] dim (.lit D) (.lit D) (.lit D) (PauliCondSpecification.parameters n cst)
        PauliCondSpecification.saved.body = some actual ∧
      ResolvedFullSpec.approxSpecTriple PauliCondSpecification.saved.spec
        PauliCondSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)) dim actual ∧
      specOutcomesOf PauliCondSpecification.saved.spec PauliCondSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)) dim actual ∧
      CountsAt PauliCondSpecification.saved.resource PauliCondSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst))
        (PauliCondSpecification.generated dim D).target.out
        (PauliCondSpecification.parameters n cst) [] ∧
      ErrorAt PauliCondSpecification.saved.resource PauliCondSpecification.saved.defs fuel
        (Obligation.ctxOfEnv dim (PauliCondSpecification.parameters n cst)) 0 ∧
      AccessCapacity.Admitted (PauliCondSpecification.generated dim D).target.out
        (PauliCondSpecification.parameters n cst) [] (fun _ ↦ 0) :=
  PauliCondSpecification.verified_program fuel dim D n cst hn hfit
    (fun S h ↦ cond_source_spec fuel dim D n cst hn hfit S h)

#verify_clean pauli_block
#verify_clean pauli_source
#verify_clean pauli_source_spec
#verify_clean pauli_program
#verify_clean seq_block
#verify_clean seq_source
#verify_clean seq_source_spec
#verify_clean seq_program
#verify_clean loop_block
#verify_clean loop_lookup
#verify_clean loop_source
#verify_clean loop_source_spec
#verify_clean loop_program
#verify_clean cond_block
#verify_clean cond_lookup_n
#verify_clean cond_lookup_cst
#verify_clean cond_cell
#verify_clean cond_source
#verify_clean cond_source_spec
#verify_clean cond_program

end FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLadderSources
