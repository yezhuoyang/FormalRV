import FormalRV.Compile.NativePlan.NativeScopedArtifact

/-!
# D2 local protocol contracts of admitted artifacts

This module extracts D2 local protocol evidence from the public artifact gates: a `NodeContract` per plan node
and a `Contract` per file, built by `ofChecks` and reached from
`NativePlanArtifact.DataCertificate.local_contracts` and `NativeScopedArtifact.CheckedData.local_contracts`.
No new compiler or certificate input is introduced. Code identity includes signed stabilizers and logical
words. The node theorems cover measurements, guarded measurements, preparations, rotations and frames, with
the demand facts `NodeContract.preparation_demand` and `Contract.extraction_demand`. These contracts concern
abstract QEC instructions; private service circuits and noisy fault tolerance are separate implementation
contracts. Whole-program placement is the D3 boundary.
-/

namespace FormalRV.Compile
namespace NativeLocalContracts
open FormalRV.QParamQEC.Syntax FormalRV.QParamPPM NativeLoweringPlan
open TranslationValidation

structure NodeContract (code : CodeBlock) (decls : List (String × String × Nat))
    (df lf : String) (plans : List (Option String × Plan)) (p : Plan) : Prop where
  children : NativePlanCoverage.sourceChildren p.step.source =
    some (p.children.map (fun c ↦ c.step.source))
  emission : NativePlanCoverage.emitted p.step p.children = true
  reservation : NativePlanReservations.localCheck p = true
  measurement : NativePlanMeasurements.localCheck code decls p = true
  operands : NativePlanOperands.operandsCheck code df lf p = true
  ports : NativePlanOperands.portsCheck plans p = true
  placement : NativePlanOperands.placementCheck p = true
  records : NativePlanRecords.readCheck p.step = true ∧
    NativePlanRecords.writesCheck plans p = true
  allocation : NativePlanAllocation.localCheck p = true

structure Contract (source normalized : SourceFile) (target : File)
    (plans : List (Option String × Plan)) : Prop where
  declarations : ∀ code, CodeSelection.resolve source = some code →
    (code.name :: target.mergedDecls.map Prod.fst).Nodup ∧
      ∀ declaration ∈ target.mergedDecls,
        declaration.2.1 = code.name ∧ 0 < declaration.2.2
  protocols : ∃ code df lf,
    CodeSelection.resolve source = some code ∧ target.codes = [code] ∧
    (∀ entry ∈ plans, ∀ p ∈ NativePlanCoverage.nodes entry.2,
      NodeContract code target.mergedDecls df lf plans p) ∧
    (∀ rounds metadata, Stmt.extract rounds metadata ∈ EmittedExtraction.allStatements target →
      ∃ site, metadata = some site ∧ EmittedExtraction.siteCheck code rounds site = true) ∧
    NativePlanCoverage.checkFile normalized target plans = true

theorem ofChecks
    (selected : CodeSelection.check source target = true)
    (checked : NativePlanPortBounds.checkFile normalized target plans = true)
    (extraction : EmittedExtraction.checkFile target = true) :
    Contract source normalized target plans := by
  obtain ⟨code, resolved, codes⟩ := CodeSelection.check_sound selected
  simp only [NativePlanPortBounds.checkFile, NativePlanAllocation.checkFile,
    NativePlanRecords.checkFile, Bool.and_eq_true] at checked
  have operands := checked.1.1.1
  simp only [NativePlanOperands.checkFile, codes, Bool.and_eq_true] at operands
  split at operands
  next actualCode dfCode dw df lfCode lw lf sameCode families =>
    have equalCode : actualCode = code := by simpa using! sameCode.symm
    subst actualCode
    have headers := operands.1
    simp only [NativePlanHeaders.checkFile, NativePlanCalls.checkFile,
      NativePlanMeasurements.checkFile, codes, NativePlanReservations.checkFile,
      Bool.and_eq_true] at headers
    refine ⟨fun code found ↦ CodeSelection.merged_unique selected found,
      code, df, lf, resolved, codes, ?_, ?_, headers.1.1.1.1⟩
    · intro entry present p member
      have coverage := (NativePlanCoverage.file_roots headers.1.1.1.1).2 entry present
      have ops := List.all_eq_true.mp operands.2 entry present
      simp only [Bool.and_eq_true] at ops
      have op := NativePlanOperands.every_node ops.2 member
      have recs := List.all_eq_true.mp checked.1.1.2 entry present
      simp only [Bool.and_eq_true] at recs
      exact ⟨NativePlanCoverage.source_children coverage member,
        NativePlanCoverage.emission coverage member,
        NativePlanReservations.every_node
          (List.all_eq_true.mp headers.1.1.1.2 entry present) member,
        NativePlanMeasurements.every_node
          (List.all_eq_true.mp headers.1.1.2 entry present) member,
        op.1, op.2.1, op.2.2, NativePlanRecords.every_node recs.2 member,
        NativePlanAllocation.every_node
          (List.all_eq_true.mp checked.1.2 entry present) member⟩
    · exact fun rounds metadata member ↦ EmittedExtraction.file_extract extraction codes member
  next => simp at operands

variable {code : CodeBlock}

theorem NodeContract.measurement_body
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .meas q dst ∨ p.step.source = .measP factors dst) :
    ∃ protocol, read p.step.target = some protocol ∧
      Nonempty (NativePlanMeasurements.Certificate code decls
        p.step.before.resources p.step.after.resources protocol) := by
  apply NativePlanMeasurements.body_certificate
  rcases kind with h | h <;> simpa [NativePlanMeasurements.localCheck, h] using! c.measurement

theorem NodeContract.guarded_measurement
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .cond selector (.measP factors dst)) :
    ∃ actual body protocol, p.step.target = .guard [actual] body ∧
      read body = some protocol ∧ Nonempty (NativePlanMeasurements.Certificate code decls
        p.step.before.resources p.step.after.resources protocol) := by
  have h := c.measurement
  simp only [NativePlanMeasurements.localCheck, kind] at h
  split at h
  next actual body target =>
    obtain ⟨protocol, read, cert⟩ := NativePlanMeasurements.body_certificate h
    exact ⟨actual, body, protocol, target, read, cert⟩
  next => simp at h

def preparationWidth : MagicSpecies → Nat
  | .cczState => 3 | _ => 1

theorem NodeContract.preparation
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .prepMagic species destination) :
    NativePlanCoverage.preparationShape species p.step.target = true ∧
      NativePlanReservations.preparationCheck p.step (preparationWidth species) = true := by
  have children := c.children
  simp only [kind, NativePlanCoverage.sourceChildren, Option.some.injEq,
    Eq.comm (a := ([] : List QParamPPMAST)), List.map_eq_nil_iff] at children
  have emitted := c.emission
  have reserved := c.reservation
  refine ⟨by simpa [NativePlanCoverage.emitted, kind, children] using! emitted, ?_⟩
  cases species <;>
    simpa [NativePlanReservations.localCheck, kind, children, preparationWidth] using! reserved

theorem NodeContract.rotation
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .ppmRot negative factors exponent magic alo ahi blo bhi) :
    NativePlanMeasurements.rotationCheck p.step = true := by
  simpa [NativePlanMeasurements.localCheck, kind] using! c.measurement

theorem NodeContract.preparation_demand
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .prepMagic species destination)
    (actual : p.step.target.spine = .stmt (.alloc .logical band) :: rest)
    (env : Environment) :
    env.eval band.lo = env.eval p.step.before.resources.logical ∧
      env.eval band.hi = env.eval p.step.before.resources.logical + preparationWidth species ∧
      env.eval band.hi - env.eval band.lo = preparationWidth species :=
  NativePlanReservations.preparation_width (c.preparation kind).2 actual _ _

theorem Contract.extraction_demand (c : Contract source normalized target plans)
    (member : Stmt.extract rounds metadata ∈ EmittedExtraction.allStatements target)
    (env : Environment) :
    ∃ code site factors workspace, CodeSelection.resolve source = some code ∧
      metadata = some site ∧ site.eparents = some factors ∧ site.eanc = some workspace ∧
      env.eval rounds = code.d ∧ site.eblocks = factors.length ∧
      env.eval site.edst.lo ≤ env.eval site.edst.hi ∧
      env.eval workspace.lo ≤ env.eval workspace.hi ∧
      env.eval site.edst.hi - env.eval site.edst.lo =
        (parents env factors).length * code.d * code.stabs.length ∧
      env.eval workspace.hi - env.eval workspace.lo =
        (parents env factors).length * code.d * code.stabs.length := by
  obtain ⟨code, df, lf, selected, codes, nodes, extraction, coverage⟩ := c.protocols
  obtain ⟨site, metadata, checked⟩ := extraction rounds metadata member
  obtain ⟨factors, workspace, fields⟩ := EmittedExtraction.site_exact checked env
  exact ⟨code, site, factors, workspace, selected, metadata, fields⟩

theorem NodeContract.frame
    (c : NodeContract code decls df lf plans p)
    (kind : p.step.source = .frameP factors ∨
      p.step.source = .cond selector (.frameP factors)) (env : Environment) :
    env.eval p.step.after.resources.syndrome = env.eval p.step.before.resources.syndrome ∧
    env.eval p.step.after.resources.physical = env.eval p.step.before.resources.physical ∧
    env.eval p.step.after.resources.logical = env.eval p.step.before.resources.logical ∧
    env.eval p.step.after.resources.records = env.eval p.step.before.resources.records := by
  have h : NativePlanReservations.sameResources
      p.step.before.resources p.step.after.resources = true := by
    rcases kind with h | h <;> simpa [NativePlanMeasurements.localCheck, h] using! c.measurement
  obtain ⟨a, b, c, d⟩ := NativePlanMeasurements.resources_eval h env
  exact ⟨a.symm, b.symm, c.symm, d.symm⟩

end NativeLocalContracts

theorem NativePlanArtifact.DataCertificate.local_contracts
    (c : NativePlanArtifact.DataCertificate sourceText targetText source target plans) :
    NativeLocalContracts.Contract source source target plans :=
  NativeLocalContracts.ofChecks c.codeSelected c.planChecked c.extractionChecked

theorem NativeScopedArtifact.CheckedData.local_contracts
    (c : NativeScopedArtifact.CheckedData scope sourceText targetText source normalized target plans) :
    NativeLocalContracts.Contract source normalized target plans :=
  NativeLocalContracts.ofChecks c.codeSelected c.planChecked c.extractionChecked

#verify_clean NativeLocalContracts.ofChecks
#verify_clean NativeLocalContracts.NodeContract.measurement_body
#verify_clean NativeLocalContracts.NodeContract.guarded_measurement
#verify_clean NativeLocalContracts.NodeContract.preparation
#verify_clean NativeLocalContracts.NodeContract.rotation
#verify_clean NativeLocalContracts.NodeContract.preparation_demand
#verify_clean NativeLocalContracts.Contract.extraction_demand
#verify_clean NativeLocalContracts.NodeContract.frame
#verify_clean NativePlanArtifact.DataCertificate.local_contracts
#verify_clean NativeScopedArtifact.CheckedData.local_contracts
end FormalRV.Compile
