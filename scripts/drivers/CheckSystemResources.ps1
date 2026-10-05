[CmdletBinding()]
param()

# Run from an environment with the repository's OCaml switch and Lean on PATH.
# Use a separate Dune build directory while other compiler tasks share the checkout.
$ErrorActionPreference = 'Stop'
$resourceRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$previousResourceThreads = $env:LEAN_NUM_THREADS

function Invoke-ResourceCheck {
    param([string]$Executable, [string[]]$Arguments)
    & $Executable @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "Resource check failed: $Executable $($Arguments -join ' ') (exit $LASTEXITCODE)"
    }
}

function Assert-ResourceArtifact {
    param([string]$Generated, [string]$Certified, [string]$Label)
    $generatedBytes = [IO.File]::ReadAllBytes((Join-Path $resourceRoot $Generated))
    $certifiedBytes = [IO.File]::ReadAllBytes((Join-Path $resourceRoot $Certified))
    if ($generatedBytes.Length -ne $certifiedBytes.Length) {
        throw "$Label differs from its certified artifact (byte lengths differ). Review and regenerate it."
    }
    for ($resourceByteIndex = 0; $resourceByteIndex -lt $generatedBytes.Length; $resourceByteIndex++) {
        if ($generatedBytes[$resourceByteIndex] -ne $certifiedBytes[$resourceByteIndex]) {
            throw "$Label differs from its certified artifact at byte $resourceByteIndex. Review and regenerate it."
        }
    }
}

try {
    Invoke-ResourceCheck 'python' @((Join-Path $resourceRoot 'scripts/artifact_checks/check_sysprog_specs.py'))
    $env:LEAN_NUM_THREADS = '2'
    Invoke-ResourceCheck 'lake' @('build', 'FormalRV.QParamSpecSys.Tests.AncillaBandwidthTests')
    Push-Location (Join-Path $resourceRoot 'compiler')
    try {
        Invoke-ResourceCheck 'dune' @('runtest', '--build-dir', '_build_resource_review',
            '-j', '2', '--force')
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/program_completeness.exe', '--', (Join-Path $resourceRoot 'FormalRV/Examples'))
        Invoke-ResourceCheck 'dune' @('build', '--build-dir', '_build_resource_review',
            'bin/main.exe')
        Invoke-ResourceCheck 'python' @((Join-Path $resourceRoot 'scripts/artifact_checks/check_machine_input_cli.py'),
            '--compiler', (Join-Path $resourceRoot 'compiler/_build_resource_review/default/bin/main.exe'))
        Invoke-ResourceCheck 'python' @((Join-Path $resourceRoot 'scripts/artifact_checks/check_system_corpus_compilation.py'),
            '--compiler', (Join-Path $resourceRoot 'compiler/_build_resource_review/default/bin/main.exe'))
        New-Item -ItemType Directory -Force -Path '_scratch/resource-review' | Out-Null
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/resource_lifetimes.exe', '--', '--write-fixture',
            '_scratch/resource-review/06_checked_system.sysprog',
            '_scratch/resource-review/SystemCode.lean',
            '_scratch/resource-review/SystemMagicSource.lean')
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/06_checked_system.sysprog' `
            'compiler/examples/06_checked_system.sysprog' 'Fresh flat R2 output'
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/SystemCode.lean' `
            'FormalRV/Examples/CompilerExport/SystemCode.lean' 'Fresh extraction code declaration'
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/SystemMagicSource.lean' `
            'FormalRV/Examples/CompilerExport/SystemMagicSource.lean' 'Fresh QEC magic preparation'
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/resource_lifetimes.exe', '--', '--write-structured-fixture',
            '_scratch/resource-review/07_checked_structured.sysprog')
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/07_checked_structured.sysprog' `
            'compiler/examples/07_checked_structured.sysprog' 'Fresh structured R2 output'
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/system_surgery.exe', '--', '--write-fixture',
            '_scratch/resource-review/08_checked_surgery.sysprog',
            '_scratch/resource-review/SurgerySource.lean')
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/08_checked_surgery.sysprog' `
            'compiler/examples/08_checked_surgery.sysprog' 'Fresh surgery R2 output'
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/SurgerySource.lean' `
            'FormalRV/Examples/CompilerExport/SurgerySource.lean' 'Fresh surgery source export'
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/system_surgery_consumer.exe', '--', '--write-fixture',
            '_scratch/resource-review/09_checked_consumer.sysprog',
            '_scratch/resource-review/SurgeryConsumerSource.lean')
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/09_checked_consumer.sysprog' `
            'compiler/examples/09_checked_consumer.sysprog' 'Fresh surgery consumer R2 output'
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/SurgeryConsumerSource.lean' `
            'FormalRV/Examples/CompilerExport/SurgeryConsumerSource.lean' 'Fresh consumer source export'
        Invoke-ResourceCheck 'dune' @('exec', '--build-dir', '_build_resource_review',
            'test/system_injection.exe', '--', '--write-fixture',
            '_scratch/resource-review/10_checked_injection.sysprog',
            '_scratch/resource-review/InjectionSource.lean')
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/10_checked_injection.sysprog' `
            'compiler/examples/10_checked_injection.sysprog' 'Fresh complete T injection output'
        Assert-ResourceArtifact 'compiler/_scratch/resource-review/InjectionSource.lean' `
            'FormalRV/Examples/CompilerExport/InjectionSource.lean' 'Fresh complete T source export'
    } finally { Pop-Location }

    Push-Location $resourceRoot
    try {
        Invoke-ResourceCheck 'lake' @('build', 'FormalRV.QParamSpecSys.Execution.Lifetimes',
            'FormalRV.QParamSpecSys.Tests.LifetimesTests', 'FormalRV.QParamSpecSys.Execution.Protocol',
            'FormalRV.QParamSpecSys.Execution.LifetimeFrame', 'FormalRV.QParamSpecSys.Tests.ScheduleOrderControls',
            'FormalRV.QParamSpecSys.Materialize.IndexedSchedule', 'FormalRV.QParamSpecSys.Certificate.ScheduledResources',
            'FormalRV.QParamSpecSys.Tests.ScheduledResourcesTests',
            'FormalRV.QParamSpecSys.Materialize.IndexedCommutation',
            'FormalRV.QParamSpecSys.Certificate.ScheduleIndependence',
            'FormalRV.QParamSpecSys.Certificate.IndexedScheduleValues',
            'FormalRV.QParamSpecSys.Machine.MachineContract', 'FormalRV.QParamSpecSys.Certificate.VerifiedResources',
            'FormalRV.QParamSpecSys.Machine.MachineRates',
            'FormalRV.QParamSpecSys.Core.PoolEmbedding', 'FormalRV.QParamSpecSys.Certificate.PoolRealization',
            'FormalRV.QParamSpecSys.Tests.FactoryServicesTests',
            'FormalRV.QParamSpecSys.Tests.FileClosureTests', 'FormalRV.QParamSpecSys.Materialize.Materialize',
            'FormalRV.QParamSpecSys.Tests.MaterializeTests', 'FormalRV.QParamSpecSys.Composition.Composition',
            'FormalRV.QParamSpecSys.Certificate.StructuredResources',
            'FormalRV.QParamSpecSys.Certificate.HeaderTiming',
            'FormalRV.QParamSpecSys.Tests.MachineUnitsTests',
            'FormalRV.QParamSpecSys.Tests.NamedResourceSpecTests',
            'FormalRV.QParamSpecSys.Certificate.MagicUse', 'FormalRV.QParamSpecSys.Tests.MagicUseTests',
            'FormalRV.Compile.System.Protocol.SystemMagicPreparation', 'FormalRV.Compile.System.Protocol.SystemMagicProvenance',
            'FormalRV.QParamSpecSys.Core.Check', 'FormalRV.Compile.System.Protocol.SystemExtraction',
            'FormalRV.Compile.Code.CodeInterpretation',
            'FormalRV.Compile.System.Protocol.SystemControlled', 'FormalRV.Compile.Code.PauliWordMatrix',
            'FormalRV.Compile.System.Protocol.SystemSurgery', 'FormalRV.Compile.System.Protocol.SystemSurgeryQuantum',
            'FormalRV.Compile.System.Protocol.SystemSurgeryTensor', 'FormalRV.Compile.System.Protocol.SystemSurgeryTransport',
            'FormalRV.Compile.System.Protocol.SystemSurgeryLift', 'FormalRV.Compile.System.Protocol.SystemSurgeryRun',
            'FormalRV.Compile.System.Protocol.SystemConsumer',
            'FormalRV.Compile.System.Protocol.SystemPrimitive', 'FormalRV.Compile.System.Protocol.SystemCheckPrimitive',
            'FormalRV.Compile.System.Protocol.SystemPhasePrimitive', 'FormalRV.Compile.System.Protocol.SystemCheckPhase',
            'FormalRV.Compile.System.Protocol.SystemKeyLayout', 'FormalRV.Compile.System.Protocol.SystemKeyCoordinates',
            'FormalRV.Compile.System.Protocol.SystemBlockBinding', 'FormalRV.Compile.System.Protocol.SystemCheckAddressing',
            'FormalRV.Compile.System.Protocol.SystemCheckAddressingControls',
            'FormalRV.Compile.System.Protocol.SystemAddressedSurgery',
            'FormalRV.Compile.System.Physical.SystemPhysicalArena', 'FormalRV.Compile.System.Physical.SystemArenaPrimitive',
            'FormalRV.Compile.System.Physical.SystemPrimitiveIndependence',
            'FormalRV.Compile.System.Physical.SystemArenaIndependence',
            'FormalRV.Compile.System.Protocol.SystemTensorPermutation', 'FormalRV.Compile.System.Protocol.SystemTensorEmbedding',
            'FormalRV.Compile.System.Protocol.SystemCheckSpectators', 'FormalRV.Compile.System.Protocol.SystemCheckReset',
            'FormalRV.Compile.System.Protocol.SystemCheckResetControls',
            'FormalRV.Examples.CompilerExport.SystemCode',
            'FormalRV.Examples.CompilerExport.SystemMagicSource',
            'FormalRV.Examples.CompilerExport.SurgerySource',
            'FormalRV.Examples.CompilerExport.SurgeryConsumerSource',
            'FormalRV.Examples.CompilerExport.InjectionSource')
        Invoke-ResourceCheck 'lake' @('build',
            'FormalRV.Examples.CompilerExport.SystemResourceCertificate',
            'FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate')
        # Reread external .sysprog bytes and publish that exact AST for the semantic proof.
        # Lake does not track external files embedded by sys_def.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SystemResourceCertificate.olean',
            'FormalRV/Examples/CompilerExport/SystemResourceCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SystemExtractionCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/StructuredSystemCertificate.olean',
            'FormalRV/Examples/CompilerExport/StructuredSystemCertificate.lean')
        # The quantum bridge imports this exact current surgery AST and its resource proofs.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SurgeryResourceCertificate.olean',
            'FormalRV/Examples/CompilerExport/SurgeryResourceCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SurgerySystemCertificate.olean',
            'FormalRV/Examples/CompilerExport/SurgerySystemCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SurgeryRunCertificate.olean',
            'FormalRV/Examples/CompilerExport/SurgeryRunCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SurgeryConsumerResourceCertificate.olean',
            'FormalRV/Examples/CompilerExport/SurgeryConsumerResourceCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SurgeryConsumerCertificate.olean',
            'FormalRV/Examples/CompilerExport/SurgeryConsumerCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SurgeryConsumerRunCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SystemPoolCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SurgeryParentPrimitiveCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SurgeryPhasePrimitiveCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/HeaderTimingCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/SystemMagicPreparationCertificate.olean',
            'FormalRV/Examples/CompilerExport/SystemMagicPreparationCertificate.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/SystemMagicUseCertificate.lean')
        # The complete T fixture retains Guard and IdleExtract. This checks its boundary,
        # preparation and explicit unsupported cases; it does not certify full injection.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionBoundaryCertificate.olean',
            'FormalRV/Examples/CompilerExport/InjectionBoundaryCertificate.lean')
        # Bind the mixed data/T addresses and every primitive check to the current source.
        # The scoped joint instrument retains the actual parent order and codespace premise.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionJointReadback.olean',
            'FormalRV/Examples/CompilerExport/InjectionJointReadback.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionJointCertificate.olean',
            'FormalRV/Examples/CompilerExport/InjectionJointCertificate.lean')
        # Recheck the actual open chronological prefix with the same ledger and global protocol.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionJointSchedule.olean',
            'FormalRV/Examples/CompilerExport/InjectionJointSchedule.lean')
        # Shared semantic coordinates and exact local matrix embedding are separate from peak.
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionJointArena.olean',
            'FormalRV/Examples/CompilerExport/InjectionJointArena.lean')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '-o',
            '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/InjectionJointArenaMatrix.olean',
            'FormalRV/Examples/CompilerExport/InjectionJointArenaMatrix.lean')
        # Reset, preparation and readout use the same actual private check coordinate.
        Invoke-ResourceCheck 'lake' @('env', 'lean',
            'FormalRV/Examples/CompilerExport/InjectionJointCheckBranch.lean')
        # Visible machine, gadget and program contracts; freshly read external sysprog files.
        & (Join-Path $PSScriptRoot 'CheckFTQVMSpecs.ps1')
        & (Join-Path $PSScriptRoot 'CheckDJSystemSpec.ps1')
        & (Join-Path $PSScriptRoot 'CheckZZSystemSpec.ps1')
        & (Join-Path $PSScriptRoot 'CheckSystemCorpus.ps1')
        Invoke-ResourceCheck 'lake' @('env', 'lean', '--run', 'scripts/lean_checks/CheckExampleSysSpecs.lean')
    } finally { Pop-Location }
} finally { $env:LEAN_NUM_THREADS = $previousResourceThreads }
