"""Record checked-call build evidence, separating actual dependencies from historical cache extras.

This checks build provenance, not Lean proof terms; the Lean compiler and #verify_clean do that.
Every mismatch remains in the report. A change to any actual target input or private snapshot
file fails validation, even if the aggregate log contains a successful build footer.
"""

import argparse
import json
import re
from datetime import datetime, timezone
from pathlib import Path

import snapshot_reusable as snapshot


COMPILER_CLOSURE_MODULES = [
    "FormalRV.QParamSpecPPM.ExactSourceSpec",
    "FormalRV.QParamSpecPPM.ClosedProductionExactSpec",
    "FormalRV.QParamSpecPPM.ScopedGuardedLoopH",
    "FormalRV.QParamSpecPPM.GuardedProductionLoopH",
    "FormalRV.QParamSpecPPM.GuardedProductionFrontend",
    "FormalRV.QParamSpecPPM.ClosedProductionFrontend",
    "FormalRV.QParamSpecPPM.ClosedProductionConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RestoredLookupSpecs",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSavedSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopH",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseChecked",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA",
]


QROM_RECORD_MODULES = [
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.GuardedProductionDraft",
    "FormalRV.QParamSpecPPM.SourceReadOnlyRun",
    "FormalRV.QParamSpecPPM.CircuitRecordSSA",
    "FormalRV.QParamSpecPPM.CircuitRecordConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.DraftReuseRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CircuitRecordRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordData",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA",
]

QROM_COMPILER_MODULES = QROM_RECORD_MODULES + [
    "FormalRV.QParamSpecPPM.CompilerSyntaxReduction",
    "FormalRV.QParamSpecPPM.ClosedProductionConditions",
    "FormalRV.QParamSpecPPM.ClosedProductionGeneralSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CompilerSyntaxRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromQuantum",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSemantics",
]


CLOSED_PRODUCTION_MODULES = [
    "FormalRV.QParamSpecPPM.SelectedBranchDraft",
    "FormalRV.QParamSpecPPM.ClosedProductionCompile",
    "FormalRV.QParamSpecPPM.ClosedProductionFrontend",
    "FormalRV.QParamSpecPPM.ClosedProductionSemantics",
    "FormalRV.QParamSpecPPM.ClosedProductionOutcomes",
    "FormalRV.QParamSpecPPM.ClosedProductionReviewed",
    "FormalRV.QParamSpecPPM.ClosedProductionConditions",
    "FormalRV.QParamSpecPPM.GuardErasedFrame",
    "FormalRV.QParamSpecPPM.GuardErasedSpec",
    "FormalRV.QParamSpecPPM.ClosedProductionGeneralSpec",
    "FormalRV.QParamSpecPPM.FreshRecordConsumption",
    "FormalRV.QParamSpecPPM.SymbolicAccess",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromPins",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSSA",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedCertificateRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GuardErasedRegression",
]


CLOSED_RECURSION_MODULES = [
    "FormalRV.QParamPPM.ClosedBranchScoping",
    "FormalRV.QParamSpecPPM.SelectedProgramBranches",
    "FormalRV.QParamSpecPPM.ClosedBranchInterpretation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseData",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSemantics",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseArtifact",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseChecked",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSavedResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedScopingRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromScoping",
]


RECURSIVE_QROM_MODULES = [
    "FormalRV.QParamSpecPPM.RecursiveResourceExpressions",
    "FormalRV.QParamSpecPPM.RetainedResourceExecution",
    "FormalRV.QParamSpecPPM.RetainedResourceBudgets",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraRecursiveResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraRecursiveExecution",
]

QROM_SUMMARY_MODULES = [
    "FormalRV.QParamSpecPPM.BinaryResourceSummary",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraQromSummaryData",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraResourceSummary",
]

RECURSIVE_QROM_ROWS_MODULES = [
    "FormalRV.QParamSpecPPM.BinaryRetainedResources",
    "FormalRV.QParamSpecPPM.BinaryResourceTactics",
    "FormalRV.QParamSpecPPM.BinaryResourceRows",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupRetainedResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromSavedRows",
]


RECURSIVE_RESOURCE_BRANCHES_MODULES = [
    "FormalRV.QParamSpecPPM.ResourceFunctionComposition",
    "FormalRV.QParamSpecPPM.NamedPhysicalResources",
    "FormalRV.QParamSpecPPM.GuardedProgramBranches",
    "FormalRV.QParamSpecPPM.GuardedBranchDraft",
    "FormalRV.QParamSpecPPM.GuardedProductionFrontend",
    "FormalRV.QParamSpecPPM.GuardedProductionConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraCallHierarchy",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraAdderHierarchy",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraHierarchyRows",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLegacyRows",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedBranchRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveScopingRegression",

]


RETAINED_RESOURCE_ROWS_MODULES = [
    "FormalRV.QParamSpecPPM.ResourceFunctionCalls",
    "FormalRV.QParamSpecPPM.LegacyOperationResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallCoverage",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceFunctionRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LegacyResourceRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLegacyResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraNamedResources",
]


ACCESS_FULL_SPEC_MODULES = [
    "FormalRV.QParamSpecPPM.AccessSummary",
    "FormalRV.QParamSpecPPM.AccessCapacity",
    "FormalRV.QParamSpecPPM.SavedCapacity",
    "FormalRV.QParamSpecPPM.ResolvedFullSpec",
    "FormalRV.QParamSpecPPM.GuardedFullSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ReadBeforeWrite",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.SavedCapacityRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.FullAssertionRegression",
]


LOCAL_RESOURCE_CONTEXT_MODULES = [
    "FormalRV.QParamSpecPPM.ResourceIndexSoundness",
    "FormalRV.QParamSpecPPM.ResourceDerivationSoundness",
    "FormalRV.QParamSpecPPM.GeneratedResourceColumn",
    "FormalRV.QParamSpecPPM.SavedResourceCertificate",
    "FormalRV.QParamSpecPPM.ResourceInputScope",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LocalResourceContext",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceScopeRegression",
]

RESOURCE_SSA_MODULES = [
    "FormalRV.QParamSpecPPM.ResourceIndexSoundness",
    "FormalRV.QParamSpecPPM.ResourceDerivationSoundness",
    "FormalRV.QParamSpecPPM.SSAReservation",
    "FormalRV.QParamSpecPPM.GeneratedResourceColumn",
    "FormalRV.QParamSpecPPM.SavedResourceCertificate",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedReadoutResourcesSSA",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceSSARegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedResourceErrorRegression",
]

MODULES = [
    "FormalRV.QParamSpecPPM.SourceCallSubstitution",
    "FormalRV.QParamSpecPPM.ScopedCallBoundary",
    "FormalRV.QParamSpecPPM.ScopedCheckedCall",
    "FormalRV.QParamSpecPPM.ScopedCheckedCallSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderCallProducer",
]

LOOP_MODULES = [
    "FormalRV.QParamSpecPPM.SourceScopedSubstitution",
    "FormalRV.QParamSpecPPM.ScopedStructuralCall",
    "FormalRV.QParamSpecPPM.ScopedRzLoop",
    "FormalRV.QParamSpecPPM.ScopedRzLoopCall",
    "FormalRV.QParamSpecPPM.ScopedRzLoopCallSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RzLadderCall",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralCallSubstitution",
]

PRODUCER_MODULES = [
    "FormalRV.QParamSpecPPM.ScopedProductionCore",
    "FormalRV.QParamSpecPPM.ScopedProducedCalls",
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ScopedProductionBounds",
    "FormalRV.QParamSpecPPM.ScopedProducedSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparHCorpus",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.NestedRzProduction",
]

FRONTEND_MODULES = [
    "FormalRV.QParamSpecPPM.ProductionDraft",
    "FormalRV.QParamSpecPPM.ProductionDraftStructure",
    "FormalRV.QParamSpecPPM.ProductionCompile",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.ProductionFrontendSpec",
    "FormalRV.QParamSpecPPM.ProductionConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedNparHAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRzAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMergedRun",
]

CORPUS_DISPATCH_MODULES = [
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ProductionDraftStructure",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.ProductionArtifact",
    "FormalRV.QParamSpecPPM.ProductionReflection",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMeasurementAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedBranchLoop",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorrect",
]

RUN_GROUPING_MODULES = [
    "FormalRV.QParamSpecPPM.AllocatedAssociation",
    "FormalRV.QParamSpecPPM.SourceSequenceAssociation",
    "FormalRV.QParamSpecPPM.SourceRunGrouping",
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ProductionDraft",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.ProductionFrontendSpec",
    "FormalRV.QParamSpecPPM.ProductionAssociatedArtifact",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedNparHAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedRuns",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedApproximation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedTargetAssociation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedSavedAssociation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductGrouping",
]

PRINTED_MEASUREMENT_MODULES = [
    "FormalRV.QParamSpecPPM.ApproximateTargetCongruence",
    "FormalRV.QParamSpecPPM.SingleZMeasurement",
    "FormalRV.Examples.Primer.MzArtifactChannel",
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ProductionDraftStructure",
    "FormalRV.QParamSpecPPM.TargetSequenceCut",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.ProductionSavedFrontend",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedMeasurement",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedLoop",
]

RETAINED_FRAMES_MODULES = [
    "FormalRV.QParamSpecPPM.RetainedFramePacket",
    "FormalRV.QParamSpecPPM.RecordedReadout",
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ProductionDraftStructure",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.QParamSpecPPM.ScopedOutcomeTransport",
    "FormalRV.QParamSpecPPM.ProductionSavedOutcomes",
    "FormalRV.QParamSpecPPM.ProductionReviewedOutcomes",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.RetainedFrameRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ReviewedOutcomeRegression",
]


GUARDED_PRODUCER_MODULES = [
    "FormalRV.QParamSpecPPM.GuardedProductionBounds",
    "FormalRV.QParamSpecPPM.GuardedProductionDraft",
    "FormalRV.QParamSpecPPM.GuardedProductionStructure",
    "FormalRV.QParamSpecPPM.GuardedProductionGuards",
    "FormalRV.QParamSpecPPM.GuardedProductionFrontend",
    "FormalRV.QParamSpecPPM.GuardedOutcomeTransport",
    "FormalRV.QParamSpecPPM.GuardedProductionOutcomes",
    "FormalRV.QParamSpecPPM.GuardedProductionReviewed",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedReadoutDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedProducerRegression",
]


def checked_exports(code):
    """Resolve literal audit guards in their own namespace, including sibling namespaces.

    Sections also enter the scope stack because their `end` must not pop a namespace.
    Lean validates the commands themselves; this only locates their build-log entries.
    """
    namespace, scopes, exports = "", [], []
    commands = re.finditer(
        r"(?m)^\s*(namespace|section|end|#verify_clean)(?:[ \t]+([\w.?!']+))?[ \t]*$", code)
    for command in commands:
        kind, name = command.groups()
        if kind in ("namespace", "section"):
            scopes.append(namespace)
            if kind == "namespace":
                if not name:
                    raise ValueError("Unnamed namespace in audit module")
                namespace = name.removeprefix("_root_.") if name.startswith("_root_.") \
                    else ".".join(part for part in (namespace, name) if part)
        elif kind == "end":
            if not scopes:
                raise ValueError("Unmatched end in audit module")
            namespace = scopes.pop()
        else:
            if not name:
                raise ValueError("Missing declaration in #verify_clean")
            exports.append(name.removeprefix("_root_.")
                           if name.startswith(("FormalRV.", "_root_.")) else
                           ".".join(part for part in (namespace, name) if part))
    if scopes:
        raise ValueError("Unclosed scope in audit module")
    if len(exports) != len(re.findall(r"(?m)^[ \t]*#verify_clean\b", code)):
        raise ValueError("Unsupported #verify_clean syntax: refusing to omit an audit guard")
    return exports


def target_closure(root, target):
    pending, seen, unresolved = [target.replace(".", "/") + ".lean"], set(), set()
    while pending:
        relative = pending.pop()
        if relative in seen:
            continue
        path = (root / relative).resolve(strict=True)
        if not path.is_relative_to(root):
            raise ValueError(f"Dependency escaped the project: {relative}")
        seen.add(relative)
        text = path.read_text(encoding="utf-8-sig")
        if path.suffix == ".lean":
            clean = snapshot.without_comments(text)
            for line in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", clean):
                pending.extend(name.replace(".", "/") + ".lean" for name in line.split()
                               if name == "FormalRV" or name.startswith("FormalRV."))
            for literal in re.findall(
                    r'"((?:FormalRV|Exercise)/[^"\n]+\.(?:prog|spec|qppm|qec|sysprog|lean))"', clean):
                if "{" not in literal and "}" not in literal:
                    if (root / literal).is_file():
                        pending.append(literal)
                    else:
                        unresolved.add(literal)
        elif path.suffix in (".prog", ".spec"):
            for use in re.findall(r"(?m)^\s*use\s+([^\s#]+)", text):
                pending.append((path.parent / use.strip('"')).resolve().relative_to(root).as_posix())
    return seen, unresolved


RECURSIVE_RECORD_SUPPORT_MODULES = COMPILER_CLOSURE_MODULES + [
    "FormalRV.QParamSpecPPM.SourceWriteSupport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSupport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveComposition",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.SourceSupportRegression",
]

AUTOMATIC_RECORD_ADMISSION_MODULES = RECURSIVE_RECORD_SUPPORT_MODULES + [
    "FormalRV.QParamSpecPPM.SSAReservation",
    "FormalRV.QParamSpecPPM.AllocatorRecordLayout",
    "FormalRV.QParamSpecPPM.AllocatorRecordShape",
    "FormalRV.QParamSpecPPM.AllocatorRecordAdmission",
    "FormalRV.QParamSpecPPM.ClosedProductionRecordAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.AutomaticQromRecords",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.AllocatorRecordRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRecordError",
]

ALL_DEPTH_TARGET_SCOPING_MODULES = AUTOMATIC_RECORD_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.ClosedScopeSpine",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetSpine",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthStage",
]

ALL_DEPTH_RESOURCE_ADMISSION_MODULES = ALL_DEPTH_TARGET_SCOPING_MODULES + [
    "FormalRV.QParamSpecPPM.ClosedScopeContinuation",
    "FormalRV.QParamSpecPPM.RecordAllocationCapsule",
    "FormalRV.QParamSpecPPM.ScopedContinuationWrites",
    "FormalRV.QParamSpecPPM.ClosedStageRealization",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAllocation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicSupport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthRecords",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAncillaSupport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAncillas",
]

ALL_DEPTH_ACCESS_ADMISSION_MODULES = ALL_DEPTH_RESOURCE_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.AccessContinuation",
    "FormalRV.QParamSpecPPM.ClosedIndexArrays",
    "FormalRV.QParamSpecPPM.ReservationContinuation",
    "FormalRV.QParamSpecPPM.AccessHandleSupport",
    "FormalRV.QParamSpecPPM.ClosedProductionAccessAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetInduction",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAccess",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicLayout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthPublicLayout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromGeneratedAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.AccessAdmissionRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionInstance",
]


DESCENDING_PRODUCTION_MODULES = ALL_DEPTH_ACCESS_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.GuardedSameRegion",
    "FormalRV.QParamSpecPPM.DescendingBounds",
    "FormalRV.QParamSpecPPM.ScopedGuardedLoopDown",
    "FormalRV.QParamSpecPPM.GuardedDescendingRun",
    "FormalRV.QParamSpecPPM.GuardedProductionLoopDown",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopDown",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedDescendingH",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.DescendingApproximationRegression",
]


BACKWARD_PRODUCTION_MODULES = DESCENDING_PRODUCTION_MODULES + [
    "FormalRV.QParamSpecPPM.GuardedRegionBackward",
    "FormalRV.QParamSpecPPM.GuardedBackwardStructure",
    "FormalRV.QParamSpecPPM.GuardedBackwardLoops",
    "FormalRV.QParamSpecPPM.GuardedBackwardLoopH",
    "FormalRV.QParamSpecPPM.BackwardProductionDraft",
    "FormalRV.QParamSpecPPM.BackwardProductionRetarget",
    "FormalRV.QParamSpecPPM.BackwardProductionLoopDown",
    "FormalRV.QParamSpecPPM.BackwardProductionLoops",
    "FormalRV.QParamSpecPPM.BackwardProductionBranches",
    "FormalRV.QParamSpecPPM.BackwardProductionFrontend",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardProductionRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardStructureRegression",
]

BACKWARD_CLASSICAL_MODULES = BACKWARD_PRODUCTION_MODULES + [
    "FormalRV.QParamSpecPPM.PrivateRecordEmission",
    "FormalRV.QParamSpecPPM.GuardedBackwardIdentity",
    "FormalRV.QParamSpecPPM.BackwardClassicalLeaves",
    "FormalRV.QParamSpecPPM.ClosedProductionVMAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardPrintedClassical",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRejection",
]


QROM_QUANTUM_BLOCK_MODULES = BACKWARD_CLASSICAL_MODULES + [
    "FormalRV.QParamSpecPPM.LocalGateMergeForms",
    "FormalRV.QParamSpecPPM.GuardedProductionNormalization",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumDrafts",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumLayout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantum",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceLeaf",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLayout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLoop",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantum",
]

RECURSIVE_QUANTUM_COMPILATION_MODULES = QROM_QUANTUM_BLOCK_MODULES + [
    "FormalRV.QParamSpecPPM.AllocatedCursorFacts",
    "FormalRV.QParamSpecPPM.ScopedPacketSplicing",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceCallFacts",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumContract",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumReadOnly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromRecursiveQuantumStep",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumSpecTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumFamily",
]

ALL_DEPTH_SAVED_QUANTUM_MODULES = RECURSIVE_QUANTUM_COMPILATION_MODULES + [
    "FormalRV.QParamSpecPPM.BandWireBounds",
    "FormalRV.QParamSpecPPM.SpatialGuardedSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthSavedSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthApproxSpec",
]

LOOKUP_CALLER_QUANTUM_MODULES = ALL_DEPTH_SAVED_QUANTUM_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerPackets",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerSpatial",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSavedCallerSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupOriginalSource",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupWholeProgram",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerApproximate",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupProgramResources",
]


EXPLICIT_RECURSIVE_ERROR_MODULES = LOOKUP_CALLER_QUANTUM_MODULES + [
    "FormalRV.QParamSpecPPM.ProductionContinuity",
    "FormalRV.QParamSpecPPM.DraftContinuity",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromDraftContinuity",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromBoundedPackets",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeContract",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeStep",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeAllDepth",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupBoundedPackets",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupContinuityExpression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitBudget",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitApproximation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitArtifact",
]


LOOKUP_WHOLE_ADMISSION_MODULES = EXPLICIT_RECURSIVE_ERROR_MODULES + [
    "FormalRV.QParamSpecPPM.ScopedExecutionAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupAdmittedProgram",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupAdmittedSavedRows",
]


GIDNEY_READOUT_ADMISSION_MODULES = LOOKUP_WHOLE_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.SpecInputCongruence",
    "FormalRV.QParamSpecPPM.SpecOutcomeInputCongruence",
    "FormalRV.QParamSpecPPM.ExactResolvedSpec",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutSpecs",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutRows",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutOutcomes",
]

GIDNEY_STRIDED_ADMISSION_MODULES = GIDNEY_READOUT_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.ClosedProductionExecution",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutLayout",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedSpecs",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedRows",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacements",
]

GIDNEY_RETAINED_ADMISSION_MODULES = GIDNEY_STRIDED_ADMISSION_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallData",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCalls",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCursor",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallBudgets",
]


LOOKUP_COMPLETE_PROGRAM_MODULES = GIDNEY_RETAINED_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.SpecificationCompletion",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupApproximateSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSpecificationInputs",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ComplicatedPrograms",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallSpecification",
]


# The Gidney readout chain (GIDNEY_*_MODULES minus LOOKUP_WHOLE_ADMISSION_MODULES) is excluded:
# a 2026-09-11 concurrent edit to Audit/Gidney2025/Gidney2025.prog changed the readout spec
# blocks without regenerating the .qppm, so those modules no longer build. Every other module
# of LOOKUP_COMPLETE_PROGRAM_MODULES is retained.
PAULI_LADDER_PROGRAMS_MODULES = LOOKUP_WHOLE_ADMISSION_MODULES + [
    "FormalRV.QParamSpecPPM.SpecificationCompletion",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupApproximateSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSpecificationInputs",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ComplicatedPrograms",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliSeqSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLoopSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCondSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLadderSources",
]

# The `Shor` program-contract modules. ⚠ This milestone covers the SOURCE half and the
# target's CLAUSE TEXT only; it contains no compiled-program execution row, and its aggregate
# docstring says so. It does NOT extend `PAULI_LADDER_PROGRAMS_MODULES`, because the Shor
# semantic lane (`Audit/Vanilla/Chain*`) is a separate and far heavier closure.
SHOR_PROGRAM_CONTRACTS_MODULES = [
    "FormalRV.QParamSpecPPM.InputZeroClean",
    "FormalRV.QParamSpecPPM.CompileDiagnostics",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.EmbedProducerWitness",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeEmbedFrontend",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDraft",
]

# Explicit target-call semantics and its compositional producer. The Shor check is syntax
# provenance only; this milestone does not claim a Shor execution or specification theorem.
CITED_CALL_CONTRACTS_MODULES = [
    "FormalRV.QParamSpecPPM.CitedCallSemantics",
    "FormalRV.QParamSpecPPM.CitedCallPacket",
    "FormalRV.QParamSpecPPM.CitedCallLoops",
    "FormalRV.QParamSpecPPM.CitedCallProducer",
    "FormalRV.QParamSpecPPM.CitedCompile",
    "FormalRV.QParamSpecPPM.CitedCompilerCorrectness",
    "FormalRV.QParamSpecPPM.CitedCallDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallWitnesses",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallControls",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedPauliCall",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCitedCompile",
]

# Incremental Shor callee and local error checks; no whole-program target specification.
SHOR_CLOSURE_MODULES = CITED_CALL_CONTRACTS_MODULES + [
    "FormalRV.QParamSpecPPM.CitedCallFrontend",
    "FormalRV.QParamSpecPPM.TruncationBudget",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorTruncationBudget",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLoopSpecification",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCondSpecification",
]

CITED_LAYOUT_MODULES = SHOR_CLOSURE_MODULES + [
    "FormalRV.QParamSpecPPM.CitedScopeSummary",
    "FormalRV.QParamSpecPPM.CitedAllocationSummary",
    "FormalRV.QParamSpecPPM.CitedLoopDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLayoutRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBranchRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLoopFrontendRegression",
]


CITED_DOWN_MODULES = CITED_LAYOUT_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownAllocation",
    "FormalRV.QParamSpecPPM.CitedBackwardPacket",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownApproximation",
]

CITED_DOWN_DRAFT_MODULES = CITED_DOWN_MODULES + [
    "FormalRV.QParamSpecPPM.CitedBackwardLocal",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBackwardLocalRegression",
    "FormalRV.QParamSpecPPM.CitedBackwardDraft",
    "FormalRV.QParamSpecPPM.CitedBackwardFrontend",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownDraftRegression",
]


SHOR_QFT_MODULES = CITED_DOWN_DRAFT_MODULES + [
    "FormalRV.QParamSpecPPM.ControlledRzTruncation",
    "FormalRV.QParamSpecPPM.ProductionDraft",
    "FormalRV.QParamSpecPPM.ScopedPacketProducer",
    "FormalRV.QParamSpecPPM.ProductionFrontend",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftClosure",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftBudget",
]


SHOR_QFT_BUDGET_MODULES = SHOR_QFT_MODULES + [
    "FormalRV.QParamSpecPPM.ResourceContraction",
    "FormalRV.QParamSpecPPM.ContractiveHRegion",
    "FormalRV.QParamSpecPPM.CliffordRunContraction",
    "FormalRV.QParamSpecPPM.CliffordRunPacket",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError",
]

SHOR_CONTROLLED_MODULES = SHOR_QFT_BUDGET_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledSwap",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledCarry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrepDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrepConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorHierarchy",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryBackward",
]


SHOR_PARENT_MODULES = SHOR_CONTROLLED_MODULES + [
    "FormalRV.QParamSpecPPM.CitedLoopAssemblyProof",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopCompiler",
]

SHOR_CHAIN_MODULES = SHOR_PARENT_MODULES + [
    "FormalRV.QParamSpecPPM.CitedDraftInterop",
    "FormalRV.QParamSpecPPM.CitedBackwardRun",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedShiftedBackwardRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CitedInteropRegression",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainCompiler",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapCompiler",
]

SHOR_CALLER_MODULES = SHOR_CHAIN_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamilyDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamilyConditions",
]

SHOR_MAJORITY_MODULES = SHOR_CALLER_MODULES + [
    "FormalRV.QParamSpecPPM.CitedRunAllocationSummary",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainDraft",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainCompiler",
]

SHOR_ADDER_MODULES = SHOR_MAJORITY_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderCompiler",
]

SHOR_CARRY_POSITION_MODULES = SHOR_ADDER_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryLoopFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddPrefix",
]

SHOR_COND_ADD_MODULES = SHOR_CARRY_POSITION_MODULES + [
    "FormalRV.QParamSpecPPM.CitedCallBodyTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddMiddle",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddMiddleConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAddCompiler",
]


SHOR_COND_SUB_MODULES = SHOR_COND_ADD_MODULES + [
    "FormalRV.QParamSpecPPM.CitedDraftEntry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubCompiler",
]


SHOR_COMPARE_MODULES = SHOR_COND_SUB_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPacketDraft",
    "FormalRV.QParamSpecPPM.CitedSequenceGrouping",
    "FormalRV.QParamSpecPPM.CitedPacketCompiler",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryCapacity",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareTailConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareCompiler",
]


SHOR_CTRL_COMPARE_MODULES = SHOR_COMPARE_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPacketBranch",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareTailConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareCompiler",
]


SHOR_MOD_ADD_FIRST_MODULES = SHOR_CTRL_COMPARE_MODULES + [
    "FormalRV.QParamSpecPPM.EmptyRunCounts",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedRunFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedLoopFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedCallFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddPreparation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddMiddle",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddMiddleConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddCondAddCompiler",
]


SHOR_MOD_COMPARE_MODULES = SHOR_MOD_ADD_FIRST_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPacketEntry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantRunFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantLoopFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantCallFamily",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareTailConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareAssembly",
]


SHOR_MODULAR_MODULES = SHOR_MOD_COMPARE_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractPreparation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractMiddle",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractMiddleConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractAssembly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareTailConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareAssembly",
    "FormalRV.QParamSpecPPM.CitedEmptyDraft",
    "FormalRV.QParamSpecPPM.CitedSequenceSuffix",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularFinal",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularAssembly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularCompiler",
]


SHOR_PACKET_PROVIDER_MODULES = SHOR_MODULAR_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPacketStructure",
    "FormalRV.QParamSpecPPM.CitedPacketStructureCompatibility",
    "FormalRV.QParamSpecPPM.CitedPacketFrontend",
    "FormalRV.QParamSpecPPM.CitedBodyCatalog",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularProvider",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSyntax",
]


SHOR_MASKED_INSTANCE_MODULES = SHOR_PACKET_PROVIDER_MODULES + [
    "FormalRV.QParamSpecPPM.CitedAllocationTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceSyntax",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceRun",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceLoop",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceCall",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceProvider",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked",
]


SHOR_MULTIPLICATION_LEAVES_MODULES = SHOR_MASKED_INSTANCE_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceSyntax",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceRun",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceLoop",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceCall",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceProvider",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConstant",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryLoops",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdder",
]


SHOR_MULTIPLICATION_COND_ADD_MODULES = SHOR_MULTIPLICATION_LEAVES_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPacketEntryTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddMiddle",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddAssembly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddProvider",
]


SHOR_MULTIPLICATION_COMPARE_MODULES = SHOR_MULTIPLICATION_COND_ADD_MODULES + [
    "FormalRV.QParamSpecPPM.CitedPinnedCatalog",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareStages",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareTail",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationComparePrefixConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareTailConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareSuffixConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareAssembly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareRecords",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareProvider",
]


SHOR_MULTIPLICATION_SUBTRACT_MODULES = SHOR_MULTIPLICATION_COMPARE_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractPreparation",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractMiddle",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractAssembly",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractPrefixAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractMiddleAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractSuffixAdmission",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractConditions",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractResources",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractProvider",
]


SHOR_MUL_CTRL_COMPARE_MODULES = SHOR_MULTIPLICATION_SUBTRACT_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompare" + part
    for part in ("Stages", "Tail", "PrefixAdmission", "TailAdmission", "SuffixAdmission",
                 "Assembly", "Records", "Resources", "Provider")
]

SHOR_MUL_MODULAR_MODULES = SHOR_MUL_CTRL_COMPARE_MODULES + [
    "FormalRV.QParamSpecPPM.CitedContractiveForward",
] + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModular" + part
    for part in ("Final", "Assembly", "Conditions", "Resources", "Provider")
]


SHOR_MULTIPLICATION_LAYOUT_MODULES = SHOR_MUL_MODULAR_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceSummaries",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMaskedEntry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceSummaries",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarrySummaries",
]


SHOR_MULTIPLICATION_CHAIN_MODULES = SHOR_MULTIPLICATION_LAYOUT_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChainSyntax",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChainEntry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderSummaries",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntryProvider",
]


SHOR_MULTIPLICATION_COND_ADD_ENTRY_MODULES = SHOR_MULTIPLICATION_CHAIN_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd" + part
    for part in ("Entry", "Summaries", "EntryProvider")
] + [
    "FormalRV.QParamSpecPPM.CitedUnitBounds",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPreparationUnitBounds",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryUnitBounds",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationEntryBounds",
]


SHOR_MULTIPLICATION_COMPARE_ENTRY_MODULES = SHOR_MULTIPLICATION_COND_ADD_ENTRY_MODULES + [
    "FormalRV.QParamSpecPPM.CitedRunSiteHygiene",
] + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplication" + part
    for part in ("InverseEntry", "CopyEntry", "CompareEntry", "CompareEntrySummaries",
                 "CompareEntryBounds", "CompareEntryProvider", "CompareAfterCondAdd")
]


SHOR_MULTIPLICATION_SUBTRACT_ENTRY_MODULES = SHOR_MULTIPLICATION_COMPARE_ENTRY_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplication" + part
    for part in ("SubtractEntry", "SubtractEntrySummaries", "SubtractEntryBounds",
                 "SubtractEntryProvider", "SubtractAfterCompare")
]


SHOR_MUL_CTRL_COMPARE_ENTRY_MODULES = SHOR_MULTIPLICATION_SUBTRACT_ENTRY_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrl" + part
    for part in ("CopyEntry", "CompareEntry", "CompareEntrySummaries", "CompareEntryBounds",
                 "CompareEntryProvider", "CompareAfterSubtract")
]


SHOR_MUL_MODULAR_ENTRY_MODULES = SHOR_MUL_CTRL_COMPARE_ENTRY_MODULES + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMul" + part
    for part in ("FinalCopyEntry", "ModularChildren", "ModularEntry", "ModularEntryProvider",
                 "ModularFamilyProvider")
]


CERTIFIED_FRONTEND_MODULES = [
    "FormalRV.QParamSpecPPM." + name for name in (
        "CertifiedPacket", "CertifiedPacketLoops", "CertifiedPacketGrouping", "CertifiedPacketRun",
        "CertifiedCompiler", "CertifiedFrontend", "CertifiedCatalog", "CertifiedContractiveFrontend",
        "CertifiedRecursiveFrontend")
] + [
    "FormalRV.Audit.CompilationApproximation_2026_09_05." + name for name in (
        "KernelSyntaxRegression", "CertifiedCompilerRegression", "CertifiedApproximationRegression",
        "CertifiedRecursiveRegression", "CertifiedContractiveRegression")
]
CERTIFIED_FUEL_MODULES = CERTIFIED_FRONTEND_MODULES + [
    "FormalRV.QParamSpecPPM.CertifiedContext",
    "FormalRV.QParamSpecPPM.CertifiedFuel",
    "FormalRV.QParamSpecPPM.CertifiedFuelCatalog",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedFuelRegression",
]
CERTIFIED_COMPILER_MODULES = SHOR_MUL_MODULAR_ENTRY_MODULES + CERTIFIED_FUEL_MODULES + [
    "FormalRV.QParamSpecPPM.ProductionEntryTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulFinalCopyEntryTransport",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCertifiedLoop",
    "FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--milestone", choices=("checked-calls", "loop-calls", "structural-producer",
                                               "generated-obligations", "corpus-dispatch",
                                               "run-grouping", "printed-measurement", "retained-frames",
                                               "guarded-producer", "resource-ssa",
                                               "local-resource-context", "access-full-spec",
                                               "retained-resource-rows", "recursive-resource-branches",
                                               "recursive-qrom", "qrom-summary",
                                               "recursive-qrom-rows", "closed-recursion",
                                               "closed-production", "qrom-records", "qrom-compiler",
                                               "compiler-closure", "recursive-record-support",
                                               "automatic-record-admission", "all-depth-target-scoping",
                                               "all-depth-resource-admission",
                                               "all-depth-access-admission", "descending-production",
                                               "backward-production", "backward-classical",
                                               "qrom-quantum-blocks", "recursive-quantum-compilation",
                                               "all-depth-saved-quantum", "lookup-caller-quantum",
                                               "explicit-recursive-error", "lookup-whole-admission",
                                               "gidney-readout-admission", "gidney-strided-admission",
                                               "gidney-retained-admission",
                                               "lookup-complete-program",
                                               "pauli-ladder-programs",
                                               "shor-program-contracts", "cited-call-contracts",
                                               "shor-closure-contracts", "cited-layout-contracts",
                                               "cited-down-contracts", "cited-down-draft-contracts",
                                               "shor-qft-contracts", "shor-qft-budget-contracts",
                                               "shor-controlled-contracts",
                                               "shor-parent-contracts", "shor-chain-contracts",
                                               "shor-caller-contracts", "shor-majority-contracts",
                                               "shor-adder-contracts", "shor-carry-position-contracts",
                                               "shor-cond-add-contracts",
                                               "shor-cond-sub-contracts",
                                               "shor-compare-contracts", "shor-ctrlcompare-contracts",
                                               "shor-modadd-first-contracts",
                                               "shor-mod-compare-contracts",
                                               "shor-modular-contracts", "shor-packet-provider-contracts",
                                               "shor-masked-instance-contracts",
                                               "shor-multiplication-leaves-contracts",
                                               "shor-multiplication-condadd-contracts",
                                               "shor-multiplication-compare-contracts",
                                               "shor-multiplication-subtract-contracts",
                                               "shor-mul-ctrl-compare-contracts",
                                               "shor-mul-modular-contracts",
                                               "shor-multiplication-layout-contracts",
                                               "shor-multiplication-chain-contracts",
                                               "shor-multiplication-condadd-entry-contracts",
                                               "shor-multiplication-compare-entry-contracts",
                                               "shor-multiplication-subtract-entry-contracts",
                                               "shor-mul-ctrl-compare-entry-contracts",
                                               "shor-mul-modular-entry-contracts",
                                               "certified-compiler-contracts",
                                               "certified-frontend-contracts",
                                               "certified-fuel-contracts"),
                        default="checked-calls")
    parser.add_argument("--evidence-dir", type=Path,
                        help="Directory containing the snapshot manifest and aggregate build log")
    args = parser.parse_args()
    modules, report_name = {
        "checked-calls": (MODULES, "CheckedCallProducer"),
        "loop-calls": (LOOP_MODULES, "LoopCalls"),
        "structural-producer": (PRODUCER_MODULES, "StructuralProducer"),
        "generated-obligations": (FRONTEND_MODULES, "GeneratedObligations"),
        "corpus-dispatch": (CORPUS_DISPATCH_MODULES, "CorpusDispatch"),
        "run-grouping": (RUN_GROUPING_MODULES, "RunGrouping"),
        "printed-measurement": (PRINTED_MEASUREMENT_MODULES, "PrintedMeasurement"),
        "retained-frames": (RETAINED_FRAMES_MODULES, "RetainedFrames"),
        "guarded-producer": (GUARDED_PRODUCER_MODULES, "GuardedProducer"),
        "resource-ssa": (RESOURCE_SSA_MODULES, "ResourceSSA"),
        "local-resource-context": (LOCAL_RESOURCE_CONTEXT_MODULES, "LocalResourceContext"),
        "access-full-spec": (ACCESS_FULL_SPEC_MODULES, "AccessFullSpec"),
        "retained-resource-rows": (RETAINED_RESOURCE_ROWS_MODULES, "RetainedResourceRows"),
        "recursive-resource-branches": (RECURSIVE_RESOURCE_BRANCHES_MODULES,
                                        "RecursiveResourceBranches"),
        "recursive-qrom": (RECURSIVE_QROM_MODULES, "RecursiveQrom"),
        "qrom-summary": (QROM_SUMMARY_MODULES, "QromSummary"),
        "recursive-qrom-rows": (RECURSIVE_QROM_ROWS_MODULES, "RecursiveQromRows"),
        "closed-recursion": (CLOSED_RECURSION_MODULES, "ClosedRecursion"),
        "closed-production": (CLOSED_PRODUCTION_MODULES, "ClosedProduction"),
        "qrom-records": (QROM_RECORD_MODULES, "QromRecords"),
        "qrom-compiler": (QROM_COMPILER_MODULES, "QromCompiler"),
        "compiler-closure": (COMPILER_CLOSURE_MODULES, "CompilerClosure"),
        "recursive-record-support": (RECURSIVE_RECORD_SUPPORT_MODULES, "RecursiveRecordSupport"),
        "automatic-record-admission": (AUTOMATIC_RECORD_ADMISSION_MODULES,
                                       "AutomaticRecordAdmission"),
        "all-depth-target-scoping": (ALL_DEPTH_TARGET_SCOPING_MODULES, "AllDepthTargetScoping"),
        "all-depth-resource-admission": (ALL_DEPTH_RESOURCE_ADMISSION_MODULES,
                                         "AllDepthResourceAdmission"),
        "all-depth-access-admission": (ALL_DEPTH_ACCESS_ADMISSION_MODULES,
                                       "AllDepthAccessAdmission"),
        "descending-production": (DESCENDING_PRODUCTION_MODULES, "DescendingProduction"),
        "backward-production": (BACKWARD_PRODUCTION_MODULES, "BackwardProduction"),
        "backward-classical": (BACKWARD_CLASSICAL_MODULES, "BackwardClassical"),
        "qrom-quantum-blocks": (QROM_QUANTUM_BLOCK_MODULES, "QromQuantumBlocks"),
        "recursive-quantum-compilation": (RECURSIVE_QUANTUM_COMPILATION_MODULES,
                                          "RecursiveQuantumCompilation"),
        "all-depth-saved-quantum": (ALL_DEPTH_SAVED_QUANTUM_MODULES, "AllDepthSavedQuantum"),
        "lookup-caller-quantum": (LOOKUP_CALLER_QUANTUM_MODULES, "LookupCallerQuantum"),
        "explicit-recursive-error": (EXPLICIT_RECURSIVE_ERROR_MODULES, "ExplicitRecursiveError"),
        "lookup-whole-admission": (LOOKUP_WHOLE_ADMISSION_MODULES, "LookupWholeAdmission"),
        "gidney-readout-admission": (GIDNEY_READOUT_ADMISSION_MODULES, "GidneyReadoutAdmission"),
        "gidney-strided-admission": (GIDNEY_STRIDED_ADMISSION_MODULES, "GidneyStridedAdmission"),
        "gidney-retained-admission": (GIDNEY_RETAINED_ADMISSION_MODULES, "GidneyRetainedAdmission"),
        "lookup-complete-program": (LOOKUP_COMPLETE_PROGRAM_MODULES, "LookupCompleteProgram"),
        "pauli-ladder-programs": (PAULI_LADDER_PROGRAMS_MODULES, "PauliLadderPrograms"),
        "shor-program-contracts": (SHOR_PROGRAM_CONTRACTS_MODULES, "ShorProgramContracts"),
        "cited-call-contracts": (CITED_CALL_CONTRACTS_MODULES, "CitedCallContracts"),
        "shor-closure-contracts": (SHOR_CLOSURE_MODULES, "ShorClosureContracts"),
        "cited-layout-contracts": (CITED_LAYOUT_MODULES, "CitedLayoutContracts"),
        "cited-down-contracts": (CITED_DOWN_MODULES, "CitedDownContracts"),
        "cited-down-draft-contracts": (CITED_DOWN_DRAFT_MODULES, "CitedDownDraftContracts"),
        "shor-qft-contracts": (SHOR_QFT_MODULES, "ShorQftContracts"),
        "shor-qft-budget-contracts": (SHOR_QFT_BUDGET_MODULES, "ShorQftBudgetContracts"),
        "shor-controlled-contracts": (SHOR_CONTROLLED_MODULES, "ShorControlledContracts"),
        "shor-parent-contracts": (SHOR_PARENT_MODULES, "ShorParentContracts"),
        "shor-chain-contracts": (SHOR_CHAIN_MODULES, "ShorChainContracts"),
        "shor-caller-contracts": (SHOR_CALLER_MODULES, "ShorCallerContracts"),
        "shor-majority-contracts": (SHOR_MAJORITY_MODULES, "ShorMajorityContracts"),
        "shor-adder-contracts": (SHOR_ADDER_MODULES, "ShorAdderContracts"),
        "shor-carry-position-contracts": (SHOR_CARRY_POSITION_MODULES,
                                           "ShorCarryPositionContracts"),
        "shor-cond-add-contracts": (SHOR_COND_ADD_MODULES, "ShorCondAddContracts"),
        "shor-cond-sub-contracts": (SHOR_COND_SUB_MODULES, "ShorCondSubContracts"),
        "shor-compare-contracts": (SHOR_COMPARE_MODULES, "ShorCompareContracts"),
        "shor-ctrlcompare-contracts": (SHOR_CTRL_COMPARE_MODULES, "ShorCtrlCompareContracts"),
        "shor-modadd-first-contracts": (SHOR_MOD_ADD_FIRST_MODULES, "ShorModAddFirstContracts"),
        "shor-mod-compare-contracts": (SHOR_MOD_COMPARE_MODULES, "ShorModCompareContracts"),
        "shor-modular-contracts": (SHOR_MODULAR_MODULES, "ShorModularContracts"),
        "shor-packet-provider-contracts": (SHOR_PACKET_PROVIDER_MODULES,
                                           "ShorPacketProviderContracts"),
        "shor-masked-instance-contracts": (SHOR_MASKED_INSTANCE_MODULES,
                                          "ShorMaskedInstanceContracts"),
        "shor-multiplication-leaves-contracts": (SHOR_MULTIPLICATION_LEAVES_MODULES,
                                                 "ShorMultiplicationLeavesContracts"),
        "shor-multiplication-condadd-contracts": (SHOR_MULTIPLICATION_COND_ADD_MODULES,
                                                  "ShorMultiplicationCondAddContracts"),
        "shor-multiplication-compare-contracts": (SHOR_MULTIPLICATION_COMPARE_MODULES,
                                                  "ShorMultiplicationCompareContracts"),
        "shor-multiplication-subtract-contracts": (SHOR_MULTIPLICATION_SUBTRACT_MODULES,
                                                   "ShorMultiplicationSubtractContracts"),
        "shor-mul-ctrl-compare-contracts": (SHOR_MUL_CTRL_COMPARE_MODULES,
                                             "ShorMulCtrlCompareContracts"),
        "shor-mul-modular-contracts": (SHOR_MUL_MODULAR_MODULES,
                                        "ShorMulModularContracts"),
        "shor-multiplication-layout-contracts": (SHOR_MULTIPLICATION_LAYOUT_MODULES,
                                                 "ShorMultiplicationLayoutContracts"),
        "shor-multiplication-chain-contracts": (SHOR_MULTIPLICATION_CHAIN_MODULES,
                                                "ShorMultiplicationChainContracts"),
        "shor-multiplication-condadd-entry-contracts":
            (SHOR_MULTIPLICATION_COND_ADD_ENTRY_MODULES,
             "ShorMultiplicationCondAddEntryContracts"),
        "shor-multiplication-compare-entry-contracts":
            (SHOR_MULTIPLICATION_COMPARE_ENTRY_MODULES,
             "ShorMultiplicationCompareEntryContracts"),
        "shor-multiplication-subtract-entry-contracts":
            (SHOR_MULTIPLICATION_SUBTRACT_ENTRY_MODULES,
             "ShorMultiplicationSubtractEntryContracts"),
        "shor-mul-ctrl-compare-entry-contracts":
            (SHOR_MUL_CTRL_COMPARE_ENTRY_MODULES,
             "ShorMulCtrlCompareEntryContracts"),
        "shor-mul-modular-entry-contracts":
            (SHOR_MUL_MODULAR_ENTRY_MODULES,
             "ShorMulModularEntryContracts"),
        "certified-compiler-contracts":
            (CERTIFIED_COMPILER_MODULES, "CertifiedCompilerContracts"),
        "certified-frontend-contracts":
            (CERTIFIED_FRONTEND_MODULES, "CertifiedFrontendContracts"),
        "certified-fuel-contracts":
            (CERTIFIED_FUEL_MODULES, "CertifiedFuelContracts"),
    }[args.milestone]
    audit = args.evidence_dir.resolve(strict=True) if args.evidence_dir else snapshot.AUDIT
    manifest_path = audit / "ReusableCompilation.sources.json"
    manifest = json.loads(manifest_path.read_text())
    private, checkout = Path(manifest["private"]).resolve(), Path(manifest["main"]).resolve()
    closure, unresolved = target_closure(private, manifest["target"])
    mismatches = []
    for relative, expected in manifest["files"].items():
        for side, root in (("main", checkout), ("private", private)):
            path = root / relative
            wanted = expected.get("private_sha256", expected["sha256"]) if side == "private" \
                else expected["sha256"]
            if not path.is_file() or snapshot.digest(path.read_bytes()) != wanted:
                mismatches.append({"side": side, "path": relative,
                                   "target_dependency": relative in closure})
    missing_inputs = sorted(closure - manifest["files"].keys())
    log_path = audit / "ReusableCompilation.build.log"
    log = log_path.read_text(encoding="utf-8-sig")
    accepted = set(re.findall(r"verifier ACCEPTS `([^`]+)`", log))
    rejected = sorted(set(re.findall(r"verifier REJECTS `([^`]+)`", log)))
    expected_exports = []
    for module in modules:
        code = snapshot.without_comments((private / (module.replace(".", "/") + ".lean"))
                                         .read_text(encoding="utf-8-sig"))
        expected_exports.extend(checked_exports(code))
    missing_exports = sorted(set(expected_exports) - accepted)
    footer = re.search(r"Build completed successfully \((\d+) jobs\)\.", log)
    build_after_snapshot = log_path.stat().st_mtime >= \
        datetime.fromisoformat(manifest["timestamp_utc"]).timestamp()
    passed = bool(footer) and build_after_snapshot and not missing_inputs and not missing_exports \
        and not rejected and not unresolved \
        and not any(m["side"] == "private" or m["target_dependency"] for m in mismatches)
    report = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "milestone": args.milestone,
        "target": manifest["target"], "success": passed,
        "aggregate_jobs": int(footer.group(1)) if footer else None,
        "build_after_snapshot": build_after_snapshot,
        "manifest_inputs": len(manifest["files"]), "target_inputs": len(closure),
        "new_exports": expected_exports, "new_export_count": len(expected_exports),
        "missing_exports": missing_exports, "unrecorded_target_inputs": missing_inputs,
        "rejected_exports": rejected, "unresolved_literal_paths": sorted(unresolved),
        "all_mismatches": mismatches,
        "manifest_sha256": snapshot.digest(manifest_path.read_bytes()),
        "build_log_sha256": snapshot.digest(log_path.read_bytes()),
        "validator_sha256": snapshot.digest(Path(__file__).read_bytes()),
        "snapshot_helper_sha256": snapshot.digest(Path(snapshot.__file__).read_bytes()),
    }
    (audit / f"{report_name}.validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
