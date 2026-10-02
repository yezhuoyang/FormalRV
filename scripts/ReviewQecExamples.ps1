[CmdletBinding()]
param([switch]$Regenerate)

# Full repeatable review of the QPPM -> QEC -> system example pipeline.
# Dune/OCaml and Lake/Lean must already be available in the calling environment.
$ErrorActionPreference = 'Stop'
$reviewRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..'))
$previousLeanThreads = $env:LEAN_NUM_THREADS

function Invoke-ReviewStep {
    param([string]$Executable, [string[]]$Arguments)
    & $Executable @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "Review failed: $Executable $($Arguments -join ' ') (exit $LASTEXITCODE)"
    }
}

try {
    $env:LEAN_NUM_THREADS = '2'
    Push-Location (Join-Path $reviewRoot 'compiler')
    try {
        Invoke-ReviewStep 'dune' @('exec', 'test/qec_corpus.exe', '--',
            '../FormalRV/Examples', '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv',
            '--inventory-only')
        Invoke-ReviewStep 'dune' @('runtest', '--force')
        Invoke-ReviewStep 'dune' @('exec', 'test/r1_scalar_admission.exe', '--', '--refuse-source',
            '../FormalRV/Examples/ControlScope/UnboundBad.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--accept-source',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/recursive_replay.exe', '--',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm', '--equivalent-source',
            '../FormalRV/Examples/GlobalCapacity/LookupInputs.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/recursive_replay.exe', '--',
            'test/fixtures/translation/RecursivePortPreservation.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/recursive_replay.exe', '--',
            'test/fixtures/translation/RecursivePortRewrite.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/recursive_replay.exe', '--',
            'test/fixtures/translation/CallBinderCapture.qppm')
        New-Item -ItemType Directory -Force -Path '_scratch/review-certificates' | Out-Null
        $signedFresh = '_scratch/review-certificates/signed-extraction'
        New-Item -ItemType Directory -Force -Path $signedFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/signed_extraction.exe', '--', $signedFresh)
        foreach ($signedName in @('five', 'five_negative', 'yy', 'yy_negative', 'five_transfer')) {
            foreach ($signedExtension in @('.qec', '.sysprog', 'Source.lean')) {
                $signedGenerated = Join-Path $signedFresh ($signedName + $signedExtension)
                $signedSaved = '../FormalRV/Examples/SignedExtraction/' + $signedName + $signedExtension
                if ($Regenerate) {
                    Copy-Item -LiteralPath $signedGenerated -Destination $signedSaved
                }
                if ((Get-FileHash $signedGenerated).Hash -ne (Get-FileHash $signedSaved).Hash) {
                    throw "Signed extraction artifact is stale: $signedSaved; rerun with -Regenerate"
                }
            }
        }
        $clockSaved = '../FormalRV/Examples/LocalGadgetScaling/ClockOutputs.lean'
        $clockFresh = '_scratch/review-certificates/ClockOutputs.lean'
        Invoke-ReviewStep 'dune' @('exec', 'test/local_clock_scaling.exe', '--',
            '--export-clock', $clockFresh)
        if ($Regenerate) {
            Copy-Item -LiteralPath $clockFresh -Destination $clockSaved
        }
        if ((Get-FileHash $clockFresh).Hash -ne (Get-FileHash $clockSaved).Hash) {
            throw 'Native clock decomposition certificate is stale; rerun with -Regenerate'
        }
        foreach ($normalizationName in @('Shadowed', 'Nested')) {
            $normalizationInput = 'test/fixtures/translation/Normalization' + $normalizationName + '.qppm'
            $normalizationFresh = '_scratch/review-certificates/Normalization' + $normalizationName
            $normalizationSaved = '../FormalRV/Examples/SourceNormalization/' + $normalizationName
            $normalizationNamespace = 'FormalRV.Examples.SourceNormalization.' + $normalizationName
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                $normalizationInput, ($normalizationFresh + '.lean'), $normalizationNamespace)
            if ($Regenerate) {
                Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                    $normalizationInput, ($normalizationSaved + '.lean'), $normalizationNamespace)
            }
            $normalizationExpected = ([IO.File]::ReadAllText(
                (Resolve-Path ($normalizationFresh + '.lean')).Path)).Replace(
                'compiler/' + $normalizationFresh + '.qec',
                'FormalRV/Examples/SourceNormalization/' + $normalizationName + '.qec')
            if ($normalizationExpected -cne [IO.File]::ReadAllText(
                    (Resolve-Path ($normalizationSaved + '.lean')).Path) -or
                (Get-FileHash ($normalizationFresh + '.qec')).Hash -ne
                (Get-FileHash ($normalizationSaved + '.qec')).Hash) {
                throw "Source-normalization artifact is stale: $normalizationSaved"
            }
        }
        foreach ($localCase in @(@('MergedTypeCollision', 'Collision'), @('LocalProtocolsLP2', 'LP2'))) {
            $localInput = 'test/fixtures/translation/' + $localCase[0] + '.qppm'
            $localFresh = '_scratch/review-certificates/D2' + $localCase[1]
            $localSaved = '../FormalRV/Examples/LocalProtocols/' + $localCase[1]
            $localNamespace = 'FormalRV.Examples.LocalProtocols.' + $localCase[1]
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                $localInput, ($localFresh + '.lean'), $localNamespace)
            if ($Regenerate) {
                Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                    $localInput, ($localSaved + '.lean'), $localNamespace)
            }
            $localExpected = ([IO.File]::ReadAllText(
                (Resolve-Path ($localFresh + '.lean')).Path)).Replace(
                'compiler/' + $localFresh + '.qec',
                'FormalRV/Examples/LocalProtocols/' + $localCase[1] + '.qec')
            if ($localExpected -cne [IO.File]::ReadAllText(
                    (Resolve-Path ($localSaved + '.lean')).Path) -or
                (Get-FileHash ($localFresh + '.qec')).Hash -ne
                (Get-FileHash ($localSaved + '.qec')).Hash) {
                throw "Local protocol artifact is stale: $localSaved"
            }
        }
        $scopeSaved = '../FormalRV/Examples/ControlScope/Rotation.lean'
        $scopeFresh = '_scratch/review-certificates/ControlScopeRotation.lean'
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            '../FormalRV/Examples/ControlScope/Rotation.qppm', $scopeFresh,
            'FormalRV.Examples.ControlScope.Rotation')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                '../FormalRV/Examples/ControlScope/Rotation.qppm', $scopeSaved,
                'FormalRV.Examples.ControlScope.Rotation')
        }
        $scopeExpected = (Get-Content -Raw $scopeFresh).Replace(
            'compiler/_scratch/review-certificates/ControlScopeRotation.qec',
            'FormalRV/Examples/ControlScope/Rotation.qec')
        if ($scopeExpected -cne (Get-Content -Raw $scopeSaved) -or
            (Get-FileHash ([IO.Path]::ChangeExtension($scopeFresh, '.qec'))).Hash -ne
            (Get-FileHash ([IO.Path]::ChangeExtension($scopeSaved, '.qec'))).Hash) {
            throw 'Control-scope artifact is stale; rerun with -Regenerate'
        }
        # Regenerate the native output and data consumed by the split Lookup certificate.
        # The monolithic export stays in scratch; the accepted split gates run below.
        $lookupFresh = '_scratch/review-certificates/LookupInputs.lean'
        $lookupQec = '../FormalRV/Examples/GlobalCapacity/LookupInputs.qec'
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            '../FormalRV/Examples/GlobalCapacity/LookupInputs.qppm', $lookupFresh,
            'FormalRV.Examples.GlobalCapacity.LookupInputs', '--compact')
        if ($Regenerate) {
            Copy-Item -LiteralPath '_scratch/review-certificates/LookupInputs.qec' `
                -Destination $lookupQec
        }
        if ((Get-FileHash '_scratch/review-certificates/LookupInputs.qec').Hash -ne
            (Get-FileHash $lookupQec).Hash) {
            throw 'Lookup global-input QEC is stale; rerun with -Regenerate'
        }
        # Source association is independently certified, even while the full
        # Lookup lowering/resource certificate remains a separate release gate.
        $lookupSourceFresh = '_scratch/review-certificates/LookupSource.lean'
        $lookupSourceSaved = '../FormalRV/Examples/GlobalCapacity/LookupSource.lean'
        Invoke-ReviewStep 'dune' @('exec', 'test/compact_plan.exe', '--',
            '--export-lookup-source', $lookupSourceFresh)
        if ($Regenerate) {
            Copy-Item -LiteralPath $lookupSourceFresh -Destination $lookupSourceSaved
        }
        if ((Get-FileHash $lookupSourceFresh).Hash -ne (Get-FileHash $lookupSourceSaved).Hash) {
            throw 'Lookup source certificate is stale; rerun with -Regenerate'
        }
        $lookupNativeFresh = '_scratch/review-certificates/LookupNativeData.lean'
        $lookupNativeSaved = '../FormalRV/Examples/GlobalCapacity/LookupNativeData.lean'
        Invoke-ReviewStep 'dune' @('exec', 'test/compact_plan.exe', '--',
            '--export-lookup-native-data', $lookupNativeFresh)
        if ($Regenerate) {
            Copy-Item -LiteralPath $lookupNativeFresh -Destination $lookupNativeSaved
        }
        if ((Get-FileHash $lookupNativeFresh).Hash -ne (Get-FileHash $lookupNativeSaved).Hash) {
            throw 'Lookup native plan data is stale; rerun with -Regenerate'
        }
        $compactSaved = '../FormalRV/Examples/CallSummaries/Compact.lean'
        $compactFresh = '_scratch/review-certificates/CompactPlan.lean'
        Invoke-ReviewStep 'dune' @('exec', 'test/compact_plan.exe', '--', '--export', $compactFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/compact_plan.exe', '--', '--export', $compactSaved)
        }
        if ((Get-FileHash $compactFresh).Hash -ne (Get-FileHash $compactSaved).Hash) {
            throw 'Compact plan equality fixture is stale; rerun with -Regenerate'
        }
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/ReservationLoop.qppm',
            '_scratch/review-certificates/CompactLoop.lean',
            'FormalRV.CompactChecks.Loop', '--compact')
        $extractionFresh = '_scratch/review-certificates/ContractedExtraction'
        $extractionSaved = '../FormalRV/Examples/ContractedExtraction'
        New-Item -ItemType Directory -Force -Path $extractionFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/contracted_extraction.exe', '--',
            '--export', $extractionFresh)
        Invoke-ReviewStep 'dune' @('exec', 'test/contracted_maintenance.exe', '--',
            '--export', $extractionFresh)
        Invoke-ReviewStep 'dune' @('exec', 'test/contracted_addressed.exe', '--',
            '--export', $extractionFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/contracted_extraction.exe', '--',
                '--export', $extractionSaved)
            Invoke-ReviewStep 'dune' @('exec', 'test/contracted_maintenance.exe', '--',
                '--export', $extractionSaved)
            Invoke-ReviewStep 'dune' @('exec', 'test/contracted_addressed.exe', '--',
                '--export', $extractionSaved)
        }
        foreach ($name in @('Direct.qec', 'Direct.sysprog', 'DirectSource.lean',
            'Maintenance.qppm', 'Maintenance.qec', 'Maintenance.sysprog', 'MaintenanceSource.lean',
            'Addressed.qppm', 'Addressed.qec', 'Addressed.sysprog', 'AddressedSource.lean',
            'AddressedLimited.sysprog')) {
            if ((Get-FileHash (Join-Path $extractionFresh $name)).Hash -ne
                (Get-FileHash (Join-Path $extractionSaved $name)).Hash) {
                throw "Contracted extraction artifact is stale: $name; rerun with -Regenerate"
            }
        }
        Invoke-ReviewStep 'dune' @('exec', 'test/system_surgery.exe', '--', '--write-fixture',
            '_scratch/review-certificates/08_checked_surgery.sysprog',
            '_scratch/review-certificates/SurgerySource.lean')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/system_surgery.exe', '--', '--write-fixture',
                'examples/08_checked_surgery.sysprog',
                '../FormalRV/Examples/CompilerExport/SurgerySource.lean')
        }
        foreach ($pair in @(
            @('_scratch/review-certificates/08_checked_surgery.sysprog',
                'examples/08_checked_surgery.sysprog'),
            @('_scratch/review-certificates/SurgerySource.lean',
                '../FormalRV/Examples/CompilerExport/SurgerySource.lean'))) {
            if ((Get-FileHash $pair[0]).Hash -ne (Get-FileHash $pair[1]).Hash) {
                throw "Surgery artifact is stale: $($pair[1]); rerun with -Regenerate"
            }
        }
        $deliveryFresh = '_scratch/review-certificates/DeliveryPorts'
        $deliverySaved = '../FormalRV/Examples/DeliveryPorts'
        New-Item -ItemType Directory -Force -Path $deliveryFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/logical_delivery_extents.exe', '--',
            '--export', $deliveryFresh, '../FormalRV/Examples/PhysicalRanges/fast.sysprog')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/logical_delivery_extents.exe', '--',
                '--export', $deliverySaved, '../FormalRV/Examples/PhysicalRanges/fast.sysprog')
        }
        $deliveryFiles = @('Source.lean') + @('t_serial', 't_parallel', 't_slow_prepare',
            't_slow_factory', 'ccz_serial' | ForEach-Object { "$_.qec"; "$_.sysprog" })
        foreach ($name in $deliveryFiles) {
            if ((Get-FileHash (Join-Path $deliveryFresh $name)).Hash -ne
                (Get-FileHash (Join-Path $deliverySaved $name)).Hash) {
                throw "DeliveryPorts artifact is stale: $name; rerun with -Regenerate"
            }
        }
        $canonicalFresh = '_scratch/review-certificates/CanonicalContracts'
        $canonicalSaved = '../FormalRV/Examples/DeliveryPorts/CanonicalContracts'
        New-Item -ItemType Directory -Force -Path $canonicalFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/factory_representation.exe', '--',
            '--export', $canonicalFresh)
        Invoke-ReviewStep 'dune' @('exec', 'test/system_injection.exe', '--', '--write-fixture',
            (Join-Path $canonicalFresh 'full_injection.sysprog'),
            '_scratch/review-certificates/CanonicalInjectionSource.lean')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/factory_representation.exe', '--',
                '--export', $canonicalSaved)
            Copy-Item -LiteralPath (Join-Path $canonicalFresh 'full_injection.sysprog') `
                -Destination (Join-Path $canonicalSaved 'full_injection.sysprog')
        }
        foreach ($name in @('source.qec', 'canonical_0.sysprog', 'canonical_1.sysprog',
            'canonical_2.sysprog', 'canonical_3.sysprog', 'full_injection.sysprog')) {
            if ((Get-FileHash (Join-Path $canonicalFresh $name)).Hash -ne
                (Get-FileHash (Join-Path $canonicalSaved $name)).Hash) {
                throw "Canonical contract artifact is stale: $name; rerun with -Regenerate"
            }
        }
        # ContractBefore files are frozen counterexamples, never regenerated.
        $sourcePassFresh = '_scratch/review-certificates/SourcePasses'
        Invoke-ReviewStep 'dune' @('exec', 'test/code_selection.exe')
        $registryFresh = '_scratch/review-certificates/CodeRegistry.lean'
        $registrySaved = '../FormalRV/Examples/CodeSelection/Registry.lean'
        Invoke-ReviewStep 'dune' @('exec', 'test/code_selection.exe', '--',
            '--export-registry', $registryFresh)
        if ($Regenerate) {
            Copy-Item -LiteralPath $registryFresh -Destination $registrySaved
        }
        if ((Get-FileHash $registryFresh).Hash -ne (Get-FileHash $registrySaved).Hash) {
            throw 'Code registry artifact is stale; rerun with -Regenerate'
        }
        $sourcePassSaved = '../FormalRV/Examples/SourcePasses/Current'
        New-Item -ItemType Directory -Force -Path $sourcePassFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/source_passes.exe', '--',
            '--examples', '../FormalRV/Examples', $sourcePassFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/source_passes.exe', '--',
                '--examples', '../FormalRV/Examples', $sourcePassSaved)
        }
        foreach ($name in @('30_LoopMerge.qppm', '30_LoopMerge.qec',
            '40_GadgetLoop.qppm', '40_GadgetLoop.qec', 'Effects.lean')) {
            if ((Get-FileHash (Join-Path $sourcePassFresh $name)).Hash -ne
                (Get-FileHash (Join-Path $sourcePassSaved $name)).Hash) {
                throw "Source pass artifact is stale: $name; rerun with -Regenerate"
            }
        }
        # SourcePasses/Before contains frozen pre-admission outputs.
        # Always certify fresh compiler output, including in read-only artifact-review mode.
        Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
            '--aggregate-only', '_scratch/review-certificates')
        Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
            '--injection-audit', '_scratch/review-certificates')
        Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
            '--rotation-audit', '_scratch/review-certificates')
        Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
            '--parametric-audit', '_scratch/review-certificates')
        Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
            '--corpus-parametric-audit', '_scratch/review-certificates')
        Invoke-ReviewStep 'dune' @('exec', 'test/bound_walk_export.exe', '--',
            '../FormalRV/Examples', '_scratch/review-certificates/CorpusBoundFixtures.lean',
            '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv')
        Invoke-ReviewStep 'dune' @('exec', 'test/guard_composition.exe', '--',
            'examples', '_scratch/review-certificates/GuardCompositionFixtures.lean',
            '--continuation', '_scratch/review-certificates/LoopContinuationFixture.lean',
            '--choice-continuation', '_scratch/review-certificates/LoopChoiceContinuationFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/20_checked_nested_records.qppm',
            '_scratch/review-certificates/NestedRecordSummaryFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.NestedRecordSummaryFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/21_checked_nested_indexed_records.qppm',
            '_scratch/review-certificates/NestedIndexedRecordFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.NestedIndexedRecordFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/22_checked_recursive_record_consumer.qppm',
            '_scratch/review-certificates/RecursiveRecordConsumerFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveRecordConsumerFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/23_checked_guarded_record_context.qppm',
            '_scratch/review-certificates/GuardedRecordContextFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.GuardedRecordContextFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/24_checked_choice_record_context.qppm',
            '_scratch/review-certificates/ChoiceRecordContextFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ChoiceRecordContextFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/25_checked_embedded_record_context.qppm',
            '_scratch/review-certificates/EmbeddedRecordContextFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.EmbeddedRecordContextFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/26_checked_recursive_loop_body.qppm',
            '_scratch/review-certificates/RecursiveLoopBodyFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveLoopBodyFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/27_checked_recursive_loop_return.qppm',
            '_scratch/review-certificates/RecursiveLoopReturnFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveLoopReturnFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/28_checked_recursive_dispatch.qppm',
            '_scratch/review-certificates/RecursiveDispatchFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveDispatchFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/29_checked_recursive_joins.qppm',
            '_scratch/review-certificates/RecursiveJoinsFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveJoinsFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/30_checked_descending_resources.qppm',
            '_scratch/review-certificates/DescendingResourcesFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingResourcesFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/31_checked_descending_return.qppm',
            '_scratch/review-certificates/DescendingReturnFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingReturnFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'examples/32_checked_descending_nested.qppm',
            '_scratch/review-certificates/DescendingNestedFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingNestedFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm',
            '_scratch/review-certificates/LookupRecursionFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.LookupRecursionFixture', '--source-only')
        Invoke-ReviewStep 'dune' @('exec', 'test/shared_parent.exe', '--',
            'test/fixtures/translation/SharedParent.qppm',
            '_scratch/review-certificates/SharedParentFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'test/port_overwrite.exe', '--',
            'test/fixtures/translation/PortOverwrite.qppm',
            '_scratch/review-certificates/PortOverwriteFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'test/call_return.exe', '--',
            'test/fixtures/translation/CallReturn.qppm',
            '_scratch/review-certificates/CallReturnFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/CallLoop.qppm',
            '_scratch/review-certificates/CallLoopFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.CallLoopFixture')
        Invoke-ReviewStep 'dune' @('exec', 'test/call_loop_guard.exe', '--',
            'test/fixtures/translation/CallLoopGuard.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/call_loop_guard.exe', '--',
            'test/fixtures/translation/ReadOnlyLoopGuard.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'test/loop_record_order.exe', '--', '--export',
            '_scratch/review-certificates/LoopRecordOrderFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'test/source_effects.exe', '--', '--export',
            '_scratch/review-certificates/EffectLoopFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/RecursivePortPreservation.qppm',
            '_scratch/review-certificates/RecursivePortPreservationFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursivePortPreservationFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/RecursivePortRewrite.qppm',
            '_scratch/review-certificates/RecursivePortRewriteFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursivePortRewriteFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/RecursivePortRewrite.qppm',
            '_scratch/review-certificates/RecursivePortPlanFixture.lean',
            'FormalRV.CompilerExportTests.RecursivePortPlanFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/ReservationLoop.qppm',
            '_scratch/review-certificates/ReservationLoopPlanFixture.lean',
            'FormalRV.CompilerExportTests.ReservationLoopPlanFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/RecordSelection.qppm',
            '_scratch/review-certificates/RecordSelectionPlanFixture.lean',
            'FormalRV.CompilerExportTests.RecordSelectionPlanFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/AllocationBounds.qppm',
            '_scratch/review-certificates/AllocationBoundsPlanFixture.lean',
            'FormalRV.CompilerExportTests.AllocationBoundsPlanFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            'test/fixtures/translation/NestedPortBounds.qppm',
            '_scratch/review-certificates/NestedPortBoundsPlanFixture.lean',
            'FormalRV.CompilerExportTests.NestedPortBoundsPlanFixture')
        $reviewCoverageSources = @(
            @('RecursiveWithHelper', '../FormalRV/Examples/RecursionAdmission/Helper.qppm'),
            @('NestedPortBounds', 'test/fixtures/translation/NestedPortBounds.qppm'),
            @('AllocationBounds', 'test/fixtures/translation/AllocationBounds.qppm'),
            @('HeaderLoop', 'test/fixtures/translation/HeaderLoop.qppm'),
            @('RecordSelection', 'test/fixtures/translation/RecordSelection.qppm'),
            @('HeaderRoundUp', 'test/fixtures/translation/HeaderRoundUp.qppm'),
            @('CallResources', 'test/fixtures/translation/CallResources.qppm'),
            @('UncalledRecursive', 'test/fixtures/translation/UncalledRecursive.qppm'),
            @('RotationContext', 'test/fixtures/translation/RotationContext.qppm'),
            @('ChoiceRecords', 'test/fixtures/translation/ChoiceRecords.qppm'),
            @('CoverageControl', 'test/fixtures/translation/CoverageControl.qppm'),
            @('ReservationLoop', 'test/fixtures/translation/ReservationLoop.qppm'),
            @('RecursiveLoop', 'test/fixtures/translation/RecursiveLoop.qppm'),
            @('SharedParent', 'test/fixtures/translation/SharedParent.qppm'),
            @('ScopedLoopParents', 'test/fixtures/translation/ScopedLoopParents.qppm'),
            @('RecursivePortRewrite', 'test/fixtures/translation/RecursivePortRewrite.qppm'),
            @('CorpusLoopMerge', '../FormalRV/Examples/QParamPPM/30_LoopMerge.qppm'),
            @('CorpusGadgetLoop', '../FormalRV/Examples/QParamPPM/40_GadgetLoop.qppm'))
        foreach ($reviewCoverage in $reviewCoverageSources) {
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                $reviewCoverage[1],
                "_scratch/review-certificates/Coverage$($reviewCoverage[0]).lean",
                "FormalRV.CompilerExportTests.Coverage$($reviewCoverage[0])")
        }
        # Share Lean's import loading across the independent fresh-artifact proofs.
        foreach ($extractionExample in @(
            @('Nested', 'test/fixtures/translation/NestedPortBounds.qppm', $false),
            @('RelocatedAlias', 'test/fixtures/translation/RelocatedParentAlias.qppm', $true))) {
            $extractionName = $extractionExample[0]
            $extractionSaved = "../FormalRV/Examples/EmittedExtraction/$extractionName.lean"
            $extractionFresh = "_scratch/review-certificates/Extraction$extractionName.lean"
            $extractionOptions = @()
            if ($extractionExample[2]) { $extractionOptions += '--compact' }
            Invoke-ReviewStep 'dune' (@('exec', 'bin/export_plan.exe', '--',
                $extractionExample[1], $extractionFresh,
                "FormalRV.Examples.EmittedExtraction.$extractionName") + $extractionOptions)
            if ($Regenerate) {
                Invoke-ReviewStep 'dune' (@('exec', 'bin/export_plan.exe', '--',
                    $extractionExample[1], $extractionSaved,
                    "FormalRV.Examples.EmittedExtraction.$extractionName") + $extractionOptions)
            }
            $extractionExpected = (Get-Content -Raw $extractionFresh).Replace(
                "compiler/_scratch/review-certificates/Extraction$extractionName.qec",
                "FormalRV/Examples/EmittedExtraction/$extractionName.qec")
            if ($extractionExpected -cne (Get-Content -Raw $extractionSaved) -or
                (Get-FileHash ([IO.Path]::ChangeExtension($extractionFresh, '.qec'))).Hash -ne
                (Get-FileHash ([IO.Path]::ChangeExtension($extractionSaved, '.qec'))).Hash) {
                throw "Final extraction artifact $extractionName is stale; rerun with -Regenerate"
            }
        }
        foreach ($recursionExample in @(
            @('Recursive', 'test/fixtures/translation/RecursiveLoop.qppm'),
            @('Helper', '../FormalRV/Examples/RecursionAdmission/Helper.qppm'))) {
            $recursionName = $recursionExample[0]
            $recursionSaved = "../FormalRV/Examples/RecursionAdmission/$recursionName.lean"
            $recursionFresh = "_scratch/review-certificates/Recursion$recursionName.lean"
            $recursionNamespace = "FormalRV.Examples.RecursionAdmission.$recursionName"
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                $recursionExample[1], $recursionFresh, $recursionNamespace)
            if ($Regenerate) {
                Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                    $recursionExample[1], $recursionSaved, $recursionNamespace)
            }
            $recursionExpected = (Get-Content -Raw $recursionFresh).Replace(
                "compiler/_scratch/review-certificates/Recursion$recursionName.qec",
                "FormalRV/Examples/RecursionAdmission/$recursionName.qec")
            if ($recursionExpected -cne (Get-Content -Raw $recursionSaved) -or
                (Get-FileHash ([IO.Path]::ChangeExtension($recursionFresh, '.qec'))).Hash -ne
                (Get-FileHash ([IO.Path]::ChangeExtension($recursionSaved, '.qec'))).Hash) {
                throw "Recursion admission artifact is stale: $recursionName; rerun with -Regenerate"
            }
        }
        $capacitySaved = '../FormalRV/Examples/GlobalCapacity'
        $capacityFresh = '_scratch/review-certificates/GlobalCapacity'
        Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--accept-source',
            "$capacitySaved/Before/CallResourcesCaptured.qppm")
        New-Item -ItemType Directory -Force -Path $capacityFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            "$capacitySaved/Captured.qppm", "$capacityFresh/Repaired.lean",
            'FormalRV.Examples.GlobalCapacity.Repaired')
        $repairedExpected = (Get-Content -Raw "$capacityFresh/Repaired.lean").Replace(
            'compiler/_scratch/review-certificates/GlobalCapacity/Repaired.qec',
            'FormalRV/Examples/GlobalCapacity/Repaired.qec')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                "$capacitySaved/Captured.qppm", "$capacitySaved/Repaired.lean",
                'FormalRV.Examples.GlobalCapacity.Repaired')
        }
        if ($repairedExpected -cne (Get-Content -Raw "$capacitySaved/Repaired.lean") -or
            (Get-FileHash "$capacityFresh/Repaired.qec").Hash -ne
            (Get-FileHash "$capacitySaved/Repaired.qec").Hash) {
            throw 'Repaired source artifact is stale; rerun with -Regenerate'
        }
        foreach ($scope in @(
            @('40_Lookup', 'OriginalLookupScope'),
            @('ex_Lookup', 'OriginalLookupExampleScope'))) {
            $scopeInput = "../FormalRV/Examples/Lookup/$($scope[0]).qppm"
            $scopeName = $scope[1]
            $scopeFresh = "$capacityFresh/$scopeName.lean"
            $scopeSaved = "$capacitySaved/$scopeName.lean"
            Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--export-scope',
                $scopeInput, $scopeFresh, "FormalRV.Examples.GlobalCapacity.$scopeName")
            if ($Regenerate) { Copy-Item -LiteralPath $scopeFresh -Destination $scopeSaved }
            if ((Get-FileHash $scopeFresh).Hash -ne (Get-FileHash $scopeSaved).Hash) {
                throw "Original Lookup scope certificate is stale: $scopeName; rerun with -Regenerate"
            }
        }
        $originalNativeFresh = "$capacityFresh/OriginalLookupNativeData.lean"
        $originalNativeSaved = "$capacitySaved/OriginalLookupNativeData.lean"
        Invoke-ReviewStep 'dune' @('exec', 'test/compact_plan.exe', '--', '--export-native-data',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm', $originalNativeFresh,
            'FormalRV.Examples.GlobalCapacity.OriginalLookupNativeData')
        if ($Regenerate) { Copy-Item -LiteralPath $originalNativeFresh -Destination $originalNativeSaved }
        if ((Get-FileHash $originalNativeFresh).Hash -ne (Get-FileHash $originalNativeSaved).Hash) {
            throw 'Original Lookup native plans are stale; rerun with -Regenerate'
        }
        Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--export', $capacityFresh)
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
            "$capacitySaved/Renamed.qppm", "$capacityFresh/Renamed.lean",
            'FormalRV.Examples.GlobalCapacity.Renamed')
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--export', $capacitySaved)
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                "$capacitySaved/Renamed.qppm", "$capacitySaved/Renamed.lean",
                'FormalRV.Examples.GlobalCapacity.Renamed')
        }
        foreach ($name in @('Before.lean', 'Renamed.qec', 'Renamed.sysprog')) {
            if ((Get-FileHash "$capacityFresh/$name").Hash -ne
                (Get-FileHash "$capacitySaved/$name").Hash) {
                throw "Global capacity artifact is stale: $name; rerun with -Regenerate"
            }
        }
        $capacityExpected = (Get-Content -Raw "$capacityFresh/Renamed.lean").Replace(
            'compiler/_scratch/review-certificates/GlobalCapacity/Renamed.qec',
            'FormalRV/Examples/GlobalCapacity/Renamed.qec')
        if ($capacityExpected -cne (Get-Content -Raw "$capacitySaved/Renamed.lean")) {
            throw 'Global capacity proof is stale; rerun with -Regenerate'
        }
        $headerSaved = '../FormalRV/Examples/DataCapacity'
        $headerFresh = '_scratch/review-certificates/DataCapacity'
        New-Item -ItemType Directory -Force -Path $headerFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--export-header', $headerFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/global_capacity.exe', '--', '--export-header', $headerSaved)
        }
        if ((Get-FileHash "$headerFresh/Recovered.sysprog").Hash -ne
            (Get-FileHash "$headerSaved/Recovered.sysprog").Hash) {
            throw 'Recovered typed data capacity fixture is stale; rerun with -Regenerate'
        }
        # Whole-program allocation certificates reuse the ordinary native artifact exporter.
        $allocationCases = @(
            @('Loop', 'test/fixtures/translation/ReservationLoop.qppm'),
            @('Nested', 'test/fixtures/translation/NestedPortBounds.qppm'),
            @('NestedCalls', 'test/fixtures/translation/NestedCall.qppm', $true),
            @('DescendingCalls', 'test/fixtures/translation/NestedDescendingCallee.qppm', $true),
            @('Recursive', '../FormalRV/Examples/RecursionAdmission/Helper.qppm'),
            @('Table', '../FormalRV/Examples/ResourceComposition/Table.qppm'),
            @('MultiLogical', '../FormalRV/Examples/ResourceComposition/MultiLogical.qppm'),
            @('RepeatedSummary', 'test/fixtures/translation/RepeatedSummaryBounds.qppm', $true),
            @('Guarded', 'test/fixtures/translation/NestedRuntimeGuards.qppm'))
        foreach ($allocationCase in $allocationCases) {
            $allocationName = $allocationCase[0]
            $allocationSaved = "../FormalRV/Examples/ResourceComposition/$allocationName.lean"
            $allocationFresh = "_scratch/review-certificates/Allocation$allocationName.lean"
            $allocationNamespace = "FormalRV.Examples.ResourceComposition.$allocationName"
            $allocationOptions = @()
            if ($allocationCase.Count -gt 2 -and $allocationCase[2]) {
                $allocationOptions += '--compact'
            }
            Invoke-ReviewStep 'dune' (@('exec', 'bin/export_plan.exe', '--',
                $allocationCase[1], $allocationFresh, $allocationNamespace) + $allocationOptions)
            if ($Regenerate) {
                Invoke-ReviewStep 'dune' (@('exec', 'bin/export_plan.exe', '--',
                    $allocationCase[1], $allocationSaved, $allocationNamespace) + $allocationOptions)
            }
            $allocationExpected = (Get-Content -Raw $allocationFresh).Replace(
                "compiler/_scratch/review-certificates/Allocation$allocationName.qec",
                "FormalRV/Examples/ResourceComposition/$allocationName.qec")
            if ($allocationExpected -cne (Get-Content -Raw $allocationSaved) -or
                (Get-FileHash ([IO.Path]::ChangeExtension($allocationFresh, '.qec'))).Hash -ne
                (Get-FileHash ([IO.Path]::ChangeExtension($allocationSaved, '.qec'))).Hash) {
                throw "Allocation artifact is stale: $allocationName; rerun with -Regenerate"
            }
        }
        # The table reader fixture borrows an authored machine only to exercise
        # native system syntax; opaque rotation has no physical certificate here.
        $tableReaderFresh = '_scratch/review-certificates/TableReader.qec'
        $tableReaderSaved = '../FormalRV/Examples/ResourceComposition/TableReader.sysprog'
        Invoke-ReviewStep 'dune' @('exec', 'bin/main.exe', '--', 'qec',
            '../FormalRV/Examples/ResourceComposition/Table.qppm', '--machine',
            '../FormalRV/Examples/Cuccaro/cuccaro.machine', '-o', $tableReaderFresh)
        $tableReaderSystem = [IO.Path]::ChangeExtension($tableReaderFresh, '.sysprog')
        if ($Regenerate) {
            Copy-Item -LiteralPath $tableReaderSystem -Destination $tableReaderSaved
        }
        if ((Get-FileHash $tableReaderSystem).Hash -ne (Get-FileHash $tableReaderSaved).Hash) {
            throw 'Table system reader fixture is stale; rerun with -Regenerate'
        }
        $guardReservationFresh = '_scratch/review-certificates/GuardReservation'
        $guardReservationSaved = '../FormalRV/Examples/GuardReservation'
        New-Item -ItemType Directory -Force -Path $guardReservationFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/guard_reservation.exe', '--',
            '--export', $guardReservationFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/guard_reservation.exe', '--',
                '--export', $guardReservationSaved)
        }
        if ((Get-FileHash "$guardReservationFresh/NamedLoop.qec").Hash -ne
            (Get-FileHash "$guardReservationSaved/NamedLoop.qec").Hash) {
            throw 'Guard reservation artifact is stale; rerun with -Regenerate'
        }
        $callRecordsSaved = '../FormalRV/Examples/CallRecords'
        $callRecordsFresh = '_scratch/review-certificates/CallRecords'
        New-Item -ItemType Directory -Force -Path $callRecordsFresh | Out-Null
        Invoke-ReviewStep 'dune' @('exec', 'test/r2_record_reservation.exe', '--', '--export', $callRecordsFresh)
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/r2_record_reservation.exe', '--', '--export', $callRecordsSaved)
        }
        foreach ($callRecordsFile in @('Incoming.qec', 'Incoming.sysprog', 'Generated.lean')) {
            if ((Get-FileHash "$callRecordsFresh/$callRecordsFile").Hash -ne
                (Get-FileHash "$callRecordsSaved/$callRecordsFile").Hash) {
                throw "Call record window fixture is stale: $callRecordsFile; rerun with -Regenerate"
            }
        }
        $reviewCoverageImports = @('import FormalRV.Compile.NativeResourceAudit')
        $reviewCoverageBodies = @()
        foreach ($reviewCoverage in $reviewCoverageSources) {
            $reviewCoverageLines = Get-Content -Encoding UTF8 -LiteralPath `
                "_scratch/review-certificates/Coverage$($reviewCoverage[0]).lean"
            $reviewCoverageImports += $reviewCoverageLines | Where-Object { $_.StartsWith('import ') }
            $reviewCoverageBodies += $reviewCoverageLines | Where-Object { -not $_.StartsWith('import ') }
            $coverageNamespace = "FormalRV.CompilerExportTests.Coverage$($reviewCoverage[0])"
            $reviewCoverageBodies += @"
namespace $coverageNamespace
-- Explicit regression instances; this is not universal parameter-family acceptance.
theorem allocation_instances_checked : ([0, 1, 3].all fun point =>
    (FormalRV.Compile.NativeResourceAudit.certify source target
      { vars := source.params.map (fun name => (name, if name == "e" then 3 else point)) }
      1000 100).isOk) = true := by
  decide +kernel
#verify_clean allocation_instances_checked
end $coverageNamespace
"@
        }
        $reviewCoverageBatch = ((@($reviewCoverageImports | Select-Object -Unique) +
            @('') + $reviewCoverageBodies) -join "`n") + "`n"
        [IO.File]::WriteAllText((Join-Path (Get-Location) '_scratch/review-certificates/NativeCoverageBatch.lean'),
            $reviewCoverageBatch, [Text.UTF8Encoding]::new($false))
        Invoke-ReviewStep 'dune' @('exec', 'test/resource_protocol_audit.exe', '--',
            '--export', '_scratch/review-certificates/ExtractionFaultFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/CallBinderCapture.qppm',
            '_scratch/review-certificates/CallBinderCaptureFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.CallBinderCaptureFixture')
        Invoke-ReviewStep 'dune' @('exec', 'test/local_sequence.exe', '--',
            'test/fixtures/translation/LocalSequence.qppm',
            '_scratch/review-certificates/LocalSequenceFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'test/program_relocation.exe', '--',
            'test/fixtures/translation',
            '_scratch/review-certificates/ProgramRelocationFixture.lean')
        Invoke-ReviewStep 'dune' @('exec', 'test/embedded_scope.exe', '--',
            'test/fixtures/translation/EmbeddedScope.qppm',
            '_scratch/review-certificates/EmbeddedScopeFixture.lean',
            'examples/25_checked_embedded_record_context.qppm')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ParameterGap.qppm',
            '_scratch/review-certificates/ParameterGapFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ParameterGapFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/DescendingRecordRead.qppm',
            '_scratch/review-certificates/DescendingRecordReadFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingRecordReadFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ScopedLoopParents.qppm',
            '_scratch/review-certificates/ScopedLoopParentsFixture.lean', 'steane',
            'FormalRV.CompilerExportTests.ScopedLoopParentsFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/LoopGap.qppm',
            '_scratch/review-certificates/LoopGapFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.LoopGapFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/RotationContext.qppm',
            '_scratch/review-certificates/RotationContextFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RotationContextFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/PowerAssociativity.qppm',
            '_scratch/review-certificates/PowerAssociativityFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.PowerAssociativityFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ConditionalIndices.qppm',
            '_scratch/review-certificates/ConditionalIndicesFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ConditionalIndicesFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ControlCallee.qppm',
            '_scratch/review-certificates/ControlCalleeFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ControlCalleeFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/DescendingCall.qppm',
            '_scratch/review-certificates/DescendingCallFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingCallFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/NestedCall.qppm',
            '_scratch/review-certificates/NestedCallFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.NestedCallFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/DescendingCallee.qppm',
            '_scratch/review-certificates/DescendingCalleeFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingCalleeFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/DescendingNames.qppm',
            '_scratch/review-certificates/DescendingNamesFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.DescendingNamesFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/NestedDescendingCallee.qppm',
            '_scratch/review-certificates/NestedDescendingCalleeFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.NestedDescendingCalleeFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ControlNames.qppm',
            '_scratch/review-certificates/ControlNamesFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ControlNamesFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/RecursiveLoop.qppm',
            '_scratch/review-certificates/RecursiveLoopFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveLoopFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm',
            '_scratch/review-certificates/LookupTargetFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.LookupTargetFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
            'test/fixtures/translation/RecursiveLoop.qppm',
            '_scratch/review-certificates/RecursiveLoopResourceFixture.lean',
            'FormalRV.CompilerExportTests.RecursiveLoopResourceFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/RecursiveRankSecond.qppm',
            '_scratch/review-certificates/RecursiveRankSecondFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.RecursiveRankSecondFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
            'test/fixtures/translation/RecursiveRankSecond.qppm',
            '_scratch/review-certificates/RecursiveRankSecondReport.lean',
            'FormalRV.CompilerExportTests.RecursiveRankSecondReport')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
            '../FormalRV/Examples/Lookup/40_Lookup.qppm',
            '_scratch/review-certificates/LookupResourceFixture.lean',
            'FormalRV.CompilerExportTests.LookupResourceFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
            'test/fixtures/translation/RecursiveTrailingCost.qppm',
            '_scratch/review-certificates/RecursiveTrailingResourceFixture.lean',
            'FormalRV.CompilerExportTests.RecursiveTrailingResourceFixture')
        Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
            'test/fixtures/translation/ChoiceRecords.qppm',
            '_scratch/review-certificates/ChoiceRecordsFixture.lean', 'surface',
            'FormalRV.CompilerExportTests.ChoiceRecordsFixture')
        foreach ($name in @('NestedChoice', 'NestedEmbedding', 'GuardNestedChoice', 'AffineLoopRecords', 'MultipleWriterRecords', 'MixedLoopRecords', 'NestedRuntimeGuards')) {
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                "test/fixtures/translation/$name.qppm",
                "_scratch/review-certificates/${name}Fixture.lean", 'surface',
                "FormalRV.CompilerExportTests.${name}Fixture")
        }
        if ($Regenerate) {
            Invoke-ReviewStep 'dune' @('exec', 'test/qec_corpus.exe', '--',
                '../FormalRV/Examples', '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv', '--write')
            Invoke-ReviewStep 'dune' @('exec', 'bin/main.exe', '--', 'lower',
                '../FormalRV/Examples', '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv',
                '--write', '--force')
            Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
                '--aggregate-only', '../FormalRV/Examples/CompilerExport')
            Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
                '--injection-audit', '../FormalRV/Examples/CompilerExport')
            Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
                '--rotation-audit', '../FormalRV/Examples/CompilerExport')
            Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
                '--parametric-audit', '../FormalRV/Examples/CompilerExport')
            Invoke-ReviewStep 'dune' @('exec', 'test/lean_export_tests.exe', '--',
                '--corpus-parametric-audit', '../FormalRV/Examples/CompilerExport')
            Invoke-ReviewStep 'dune' @('exec', 'test/bound_walk_export.exe', '--',
                '../FormalRV/Examples', '../FormalRV/Examples/CompilerExport/CorpusBoundFixtures.lean',
                '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv')
            Invoke-ReviewStep 'dune' @('exec', 'test/guard_composition.exe', '--',
                'examples', '../FormalRV/Examples/CompilerExport/GuardCompositionFixtures.lean',
                '--continuation', '../FormalRV/Examples/CompilerExport/LoopContinuationFixture.lean',
                '--choice-continuation',
                '../FormalRV/Examples/CompilerExport/LoopChoiceContinuationFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/20_checked_nested_records.qppm',
                '../FormalRV/Examples/CompilerExport/NestedRecordSummaryFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.NestedRecordSummaryFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/21_checked_nested_indexed_records.qppm',
                '../FormalRV/Examples/CompilerExport/NestedIndexedRecordFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.NestedIndexedRecordFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/22_checked_recursive_record_consumer.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveRecordConsumerFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveRecordConsumerFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/23_checked_guarded_record_context.qppm',
                '../FormalRV/Examples/CompilerExport/GuardedRecordContextFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.GuardedRecordContextFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/24_checked_choice_record_context.qppm',
                '../FormalRV/Examples/CompilerExport/ChoiceRecordContextFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ChoiceRecordContextFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/25_checked_embedded_record_context.qppm',
                '../FormalRV/Examples/CompilerExport/EmbeddedRecordContextFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.EmbeddedRecordContextFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/26_checked_recursive_loop_body.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveLoopBodyFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveLoopBodyFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/27_checked_recursive_loop_return.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveLoopReturnFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveLoopReturnFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/28_checked_recursive_dispatch.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveDispatchFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveDispatchFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/29_checked_recursive_joins.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveJoinsFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveJoinsFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/30_checked_descending_resources.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingResourcesFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingResourcesFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/31_checked_descending_return.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingReturnFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingReturnFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'examples/32_checked_descending_nested.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingNestedFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingNestedFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                '../FormalRV/Examples/Lookup/40_Lookup.qppm',
                '../FormalRV/Examples/CompilerExport/LookupRecursionFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.LookupRecursionFixture', '--source-only')
            Invoke-ReviewStep 'dune' @('exec', 'test/shared_parent.exe', '--',
                'test/fixtures/translation/SharedParent.qppm',
                '../FormalRV/Examples/CompilerExport/SharedParentFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'test/port_overwrite.exe', '--',
                'test/fixtures/translation/PortOverwrite.qppm',
                '../FormalRV/Examples/CompilerExport/PortOverwriteFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'test/call_return.exe', '--',
                'test/fixtures/translation/CallReturn.qppm',
                '../FormalRV/Examples/CompilerExport/CallReturnFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/CallLoop.qppm',
                '../FormalRV/Examples/CompilerExport/CallLoopFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.CallLoopFixture')
            Invoke-ReviewStep 'dune' @('exec', 'test/loop_record_order.exe', '--', '--export',
                '../FormalRV/Examples/CompilerExport/LoopRecordOrderFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'test/source_effects.exe', '--', '--export',
                '../FormalRV/Examples/CompilerExport/EffectLoopFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/RecursivePortPreservation.qppm',
                '../FormalRV/Examples/CompilerExport/RecursivePortPreservationFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursivePortPreservationFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/RecursivePortRewrite.qppm',
                '../FormalRV/Examples/CompilerExport/RecursivePortRewriteFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursivePortRewriteFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                'test/fixtures/translation/RecursivePortRewrite.qppm',
                '../FormalRV/Examples/CompilerExport/RecursivePortPlanFixture.lean',
                'FormalRV.CompilerExportTests.RecursivePortPlanFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                'test/fixtures/translation/ReservationLoop.qppm',
                '../FormalRV/Examples/CompilerExport/ReservationLoopPlanFixture.lean',
                'FormalRV.CompilerExportTests.ReservationLoopPlanFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                'test/fixtures/translation/RecordSelection.qppm',
                '../FormalRV/Examples/CompilerExport/RecordSelectionPlanFixture.lean',
                'FormalRV.CompilerExportTests.RecordSelectionPlanFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                'test/fixtures/translation/AllocationBounds.qppm',
                '../FormalRV/Examples/CompilerExport/AllocationBoundsPlanFixture.lean',
                'FormalRV.CompilerExportTests.AllocationBoundsPlanFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_plan.exe', '--',
                'test/fixtures/translation/NestedPortBounds.qppm',
                '../FormalRV/Examples/CompilerExport/NestedPortBoundsPlanFixture.lean',
                'FormalRV.CompilerExportTests.NestedPortBoundsPlanFixture')
            Invoke-ReviewStep 'dune' @('exec', 'test/resource_protocol_audit.exe', '--',
                '--export', '../FormalRV/Examples/CompilerExport/ExtractionFaultFixture.lean')
            # CallBinderCaptureBefore is a frozen negative control, never regenerated.
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/CallBinderCapture.qppm',
                '../FormalRV/Examples/CompilerExport/CallBinderCaptureFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.CallBinderCaptureFixture')
            Invoke-ReviewStep 'dune' @('exec', 'test/local_sequence.exe', '--',
                'test/fixtures/translation/LocalSequence.qppm',
                '../FormalRV/Examples/CompilerExport/LocalSequenceFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'test/program_relocation.exe', '--',
                'test/fixtures/translation',
                '../FormalRV/Examples/CompilerExport/ProgramRelocationFixture.lean')
            Invoke-ReviewStep 'dune' @('exec', 'test/embedded_scope.exe', '--',
                'test/fixtures/translation/EmbeddedScope.qppm',
                '../FormalRV/Examples/CompilerExport/EmbeddedScopeFixture.lean',
                'examples/25_checked_embedded_record_context.qppm')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ParameterGap.qppm',
                '../FormalRV/Examples/CompilerExport/ParameterGapFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ParameterGapFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/DescendingRecordRead.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingRecordReadFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingRecordReadFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ScopedLoopParents.qppm',
                '../FormalRV/Examples/CompilerExport/ScopedLoopParentsFixture.lean', 'steane',
                'FormalRV.CompilerExportTests.ScopedLoopParentsFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/LoopGap.qppm',
                '../FormalRV/Examples/CompilerExport/LoopGapFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.LoopGapFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/RotationContext.qppm',
                '../FormalRV/Examples/CompilerExport/RotationContextFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RotationContextFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/PowerAssociativity.qppm',
                '../FormalRV/Examples/CompilerExport/PowerAssociativityFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.PowerAssociativityFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ConditionalIndices.qppm',
                '../FormalRV/Examples/CompilerExport/ConditionalIndicesFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ConditionalIndicesFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ControlCallee.qppm',
                '../FormalRV/Examples/CompilerExport/ControlCalleeFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ControlCalleeFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/DescendingCall.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingCallFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingCallFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/NestedCall.qppm',
                '../FormalRV/Examples/CompilerExport/NestedCallFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.NestedCallFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/DescendingCallee.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingCalleeFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingCalleeFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/DescendingNames.qppm',
                '../FormalRV/Examples/CompilerExport/DescendingNamesFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.DescendingNamesFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/NestedDescendingCallee.qppm',
                '../FormalRV/Examples/CompilerExport/NestedDescendingCalleeFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.NestedDescendingCalleeFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ControlNames.qppm',
                '../FormalRV/Examples/CompilerExport/ControlNamesFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ControlNamesFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/RecursiveLoop.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveLoopFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveLoopFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                '../FormalRV/Examples/Lookup/40_Lookup.qppm',
                '../FormalRV/Examples/CompilerExport/LookupTargetFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.LookupTargetFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
                'test/fixtures/translation/RecursiveLoop.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveLoopResourceFixture.lean',
                'FormalRV.CompilerExportTests.RecursiveLoopResourceFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/RecursiveRankSecond.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveRankSecondFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.RecursiveRankSecondFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
                'test/fixtures/translation/RecursiveRankSecond.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveRankSecondReport.lean',
                'FormalRV.CompilerExportTests.RecursiveRankSecondReport')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
                '../FormalRV/Examples/Lookup/40_Lookup.qppm',
                '../FormalRV/Examples/CompilerExport/LookupResourceFixture.lean',
                'FormalRV.CompilerExportTests.LookupResourceFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_recursion.exe', '--',
                'test/fixtures/translation/RecursiveTrailingCost.qppm',
                '../FormalRV/Examples/CompilerExport/RecursiveTrailingResourceFixture.lean',
                'FormalRV.CompilerExportTests.RecursiveTrailingResourceFixture')
            Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                'test/fixtures/translation/ChoiceRecords.qppm',
                '../FormalRV/Examples/CompilerExport/ChoiceRecordsFixture.lean', 'surface',
                'FormalRV.CompilerExportTests.ChoiceRecordsFixture')
            foreach ($name in @('NestedChoice', 'NestedEmbedding', 'GuardNestedChoice', 'AffineLoopRecords', 'MultipleWriterRecords', 'MixedLoopRecords', 'NestedRuntimeGuards')) {
                Invoke-ReviewStep 'dune' @('exec', 'bin/export_lean.exe', '--',
                    "test/fixtures/translation/$name.qppm",
                    "../FormalRV/Examples/CompilerExport/${name}Fixture.lean", 'surface',
                    "FormalRV.CompilerExportTests.${name}Fixture")
            }
            Invoke-ReviewStep 'dune' @('exec', 'test/artifact_export_tests.exe', '--',
                '--write', '..')
        }
        Invoke-ReviewStep 'dune' @('exec', 'test/artifact_export_tests.exe', '--',
            '--check', '..')
        Invoke-ReviewStep 'dune' @('exec', 'test/qec_corpus.exe', '--',
            '../FormalRV/Examples', '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv', '--check')
        Invoke-ReviewStep 'dune' @('exec', 'bin/main.exe', '--', 'lower',
            '../FormalRV/Examples', '--manifest', '../FormalRV/Examples/CORPUS_MANIFEST.tsv', '--check')
        $reviewFreshFile = '_scratch/review-certificates/AllFixtures.lean'
        $reviewFixtureFile = '../FormalRV/Examples/CompilerExport/AllFixtures.lean'
        $reviewFreshHash = (Get-FileHash -LiteralPath $reviewFreshFile -Algorithm SHA256).Hash
        $reviewFixtureHash = (Get-FileHash -LiteralPath $reviewFixtureFile -Algorithm SHA256).Hash
        if ($reviewFreshHash -ne $reviewFixtureHash) {
            throw 'Exported proof fixtures differ from fresh compiler output; run with -Regenerate.'
        }
        $reviewAxisFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/InjectionAxisFixtures.lean' -Algorithm SHA256
        $reviewAxisSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/InjectionAxisFixtures.lean' -Algorithm SHA256
        if ($reviewAxisFresh.Hash -ne $reviewAxisSaved.Hash) {
            throw 'Injection audit fixtures differ from fresh compiler output; run with -Regenerate.'
        }
        $reviewRotationFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/RotationFixtures.lean' -Algorithm SHA256
        $reviewRotationSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/RotationFixtures.lean' -Algorithm SHA256
        if ($reviewRotationFresh.Hash -ne $reviewRotationSaved.Hash) {
            throw 'Rotation fixtures differ from fresh compiler output; run with -Regenerate.'
        }
        $reviewParametricFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/ParametricFixtures.lean' -Algorithm SHA256
        $reviewParametricSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/ParametricFixtures.lean' -Algorithm SHA256
        if ($reviewParametricFresh.Hash -ne $reviewParametricSaved.Hash) {
            throw 'Parametric fixtures differ from fresh compiler output; run with -Regenerate.'
        }
        $reviewCorpusFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/CorpusParametricFixtures.lean' -Algorithm SHA256
        $reviewCorpusSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/CorpusParametricFixtures.lean' -Algorithm SHA256
        if ($reviewCorpusFresh.Hash -ne $reviewCorpusSaved.Hash) {
            throw 'Corpus parametric fixtures differ from fresh output; run with -Regenerate.'
        }
        $reviewBoundFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/CorpusBoundFixtures.lean' -Algorithm SHA256
        $reviewBoundSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/CorpusBoundFixtures.lean' -Algorithm SHA256
        if ($reviewBoundFresh.Hash -ne $reviewBoundSaved.Hash) {
            throw 'Corpus bound queries differ from fresh output; run with -Regenerate.'
        }
        $reviewGuardFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/GuardCompositionFixtures.lean' -Algorithm SHA256
        $reviewGuardSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/GuardCompositionFixtures.lean' -Algorithm SHA256
        if ($reviewGuardFresh.Hash -ne $reviewGuardSaved.Hash) {
            throw 'Guard composition fixtures differ from fresh output; run with -Regenerate.'
        }
        $reviewContinuationFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/LoopContinuationFixture.lean' -Algorithm SHA256
        $reviewContinuationSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/LoopContinuationFixture.lean' -Algorithm SHA256
        if ($reviewContinuationFresh.Hash -ne $reviewContinuationSaved.Hash) {
            throw 'Loop continuation fixture differs from fresh output; run with -Regenerate.'
        }
        $reviewContinuationQecFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/LoopContinuationFixture.qec' -Algorithm SHA256
        $reviewContinuationQecSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/LoopContinuationFixture.qec' -Algorithm SHA256
        if ($reviewContinuationQecFresh.Hash -ne $reviewContinuationQecSaved.Hash) {
            throw 'Loop continuation QEC differs from fresh output; run with -Regenerate.'
        }
        foreach ($reviewChoiceExtension in @('lean', 'qec')) {
            $reviewChoiceName = "LoopChoiceContinuationFixture.$reviewChoiceExtension"
            $reviewChoiceFresh = Get-FileHash -LiteralPath `
                "_scratch/review-certificates/$reviewChoiceName" -Algorithm SHA256
            $reviewChoiceSaved = Get-FileHash -LiteralPath `
                "../FormalRV/Examples/CompilerExport/$reviewChoiceName" -Algorithm SHA256
            if ($reviewChoiceFresh.Hash -ne $reviewChoiceSaved.Hash) {
                throw 'Loop choice continuation differs from fresh output; run with -Regenerate.'
            }
        }
        $reviewParentFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/SharedParentFixture.lean' -Algorithm SHA256
        $reviewParentSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/SharedParentFixture.lean' -Algorithm SHA256
        if ($reviewParentFresh.Hash -ne $reviewParentSaved.Hash) {
            throw 'Shared-parent fixture differs from fresh output; run with -Regenerate.'
        }
        $reviewPortsFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/PortOverwriteFixture.lean' -Algorithm SHA256
        $reviewPortsSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/PortOverwriteFixture.lean' -Algorithm SHA256
        if ($reviewPortsFresh.Hash -ne $reviewPortsSaved.Hash) {
            throw 'Prepared-port fixture differs from fresh output; run with -Regenerate.'
        }
        $reviewReturnFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/CallReturnFixture.lean' -Algorithm SHA256
        $reviewReturnSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/CallReturnFixture.lean' -Algorithm SHA256
        if ($reviewReturnFresh.Hash -ne $reviewReturnSaved.Hash) {
            throw 'Call-return fixture differs from fresh output; run with -Regenerate.'
        }
        foreach ($reviewCallLoopExtension in @('lean', 'qec')) {
            $reviewCallLoopFresh = Get-FileHash -LiteralPath `
                "_scratch/review-certificates/CallLoopFixture.$reviewCallLoopExtension" -Algorithm SHA256
            $reviewCallLoopSaved = Get-FileHash -LiteralPath `
                "../FormalRV/Examples/CompilerExport/CallLoopFixture.$reviewCallLoopExtension" -Algorithm SHA256
            if ($reviewCallLoopFresh.Hash -ne $reviewCallLoopSaved.Hash) {
                throw 'Call-loop fixture differs from fresh output; run with -Regenerate.'
            }
        }
        $reviewOrderFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/LoopRecordOrderFixture.lean' -Algorithm SHA256
        $reviewOrderSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/LoopRecordOrderFixture.lean' -Algorithm SHA256
        if ($reviewOrderFresh.Hash -ne $reviewOrderSaved.Hash) {
            throw 'Loop record-order fixture differs from fresh output; run with -Regenerate.'
        }
        $reviewEffectsFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/EffectLoopFixture.lean' -Algorithm SHA256
        $reviewEffectsSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/EffectLoopFixture.lean' -Algorithm SHA256
        if ($reviewEffectsFresh.Hash -ne $reviewEffectsSaved.Hash) {
            throw 'Loop effect fixture differs from fresh output; run with -Regenerate.'
        }
        $reviewLocalFresh = Get-FileHash -LiteralPath `
            '_scratch/review-certificates/LocalSequenceFixture.lean' -Algorithm SHA256
        $reviewLocalSaved = Get-FileHash -LiteralPath `
            '../FormalRV/Examples/CompilerExport/LocalSequenceFixture.lean' -Algorithm SHA256
        if ($reviewLocalFresh.Hash -ne $reviewLocalSaved.Hash) {
            throw 'Local sequence fixture differs from fresh output; run with -Regenerate.'
        }
        foreach ($fixture in @('EmbeddedScopeFixture.lean', 'ParameterGapFixture.lean',
                'ParameterGapFixture.qec', 'LoopGapFixture.lean', 'LoopGapFixture.qec',
                'DescendingRecordReadFixture.lean', 'DescendingRecordReadFixture.qec',
                'ScopedLoopParentsFixture.lean', 'ScopedLoopParentsFixture.qec',
                'RotationContextFixture.lean', 'RotationContextFixture.qec',
                'ControlCalleeFixture.lean', 'ControlCalleeFixture.qec',
                'DescendingCallFixture.lean', 'DescendingCallFixture.qec',
                'NestedCallFixture.lean', 'NestedCallFixture.qec',
                'DescendingCalleeFixture.lean', 'DescendingCalleeFixture.qec',
                'DescendingNamesFixture.lean', 'DescendingNamesFixture.qec',
                'NestedDescendingCalleeFixture.lean', 'NestedDescendingCalleeFixture.qec',
                'ControlNamesFixture.lean', 'ControlNamesFixture.qec',
                'RecursiveLoopFixture.lean', 'RecursiveLoopFixture.qec',
                'LookupTargetFixture.lean', 'LookupTargetFixture.qec',
                'RecursiveLoopResourceFixture.lean', 'LookupResourceFixture.lean',
                'RecursiveRankSecondFixture.lean', 'RecursiveRankSecondFixture.qec',
                'RecursiveRankSecondReport.lean',
                'RecursiveTrailingResourceFixture.lean',
                'ChoiceRecordsFixture.lean', 'ChoiceRecordsFixture.qec',
                'NestedChoiceFixture.lean', 'NestedChoiceFixture.qec',
                'NestedEmbeddingFixture.lean', 'NestedEmbeddingFixture.qec',
                'GuardNestedChoiceFixture.lean', 'GuardNestedChoiceFixture.qec',
                'AffineLoopRecordsFixture.lean', 'AffineLoopRecordsFixture.qec',
                'NestedRecordSummaryFixture.lean', 'NestedRecordSummaryFixture.qec',
                'NestedIndexedRecordFixture.lean', 'NestedIndexedRecordFixture.qec',
                'RecursiveRecordConsumerFixture.lean', 'RecursiveRecordConsumerFixture.qec',
                'GuardedRecordContextFixture.lean', 'GuardedRecordContextFixture.qec',
                'ChoiceRecordContextFixture.lean', 'ChoiceRecordContextFixture.qec',
                'EmbeddedRecordContextFixture.lean', 'EmbeddedRecordContextFixture.qec',
                'RecursiveLoopBodyFixture.lean', 'RecursiveLoopBodyFixture.qec',
                'RecursiveLoopReturnFixture.lean', 'RecursiveLoopReturnFixture.qec',
                'RecursiveDispatchFixture.lean', 'RecursiveDispatchFixture.qec',
                'RecursiveJoinsFixture.lean', 'RecursiveJoinsFixture.qec',
                'DescendingResourcesFixture.lean', 'DescendingResourcesFixture.qec',
                'DescendingReturnFixture.lean', 'DescendingReturnFixture.qec',
                'DescendingNestedFixture.lean', 'DescendingNestedFixture.qec',
                'LookupRecursionFixture.lean', 'LookupRecursionFixture.qec',
                'RecursivePortPreservationFixture.lean', 'RecursivePortPreservationFixture.qec',
                'RecursivePortRewriteFixture.lean', 'RecursivePortRewriteFixture.qec',
                'RecursivePortPlanFixture.lean', 'RecursivePortPlanFixture.qec',
                'ReservationLoopPlanFixture.lean', 'ReservationLoopPlanFixture.qec',
                'RecordSelectionPlanFixture.lean', 'RecordSelectionPlanFixture.qec',
                'AllocationBoundsPlanFixture.lean', 'AllocationBoundsPlanFixture.qec',
                'NestedPortBoundsPlanFixture.lean', 'NestedPortBoundsPlanFixture.qec',
                'ExtractionFaultFixture.lean',
                'CallBinderCaptureFixture.lean', 'CallBinderCaptureFixture.qec',
                'MultipleWriterRecordsFixture.lean', 'MultipleWriterRecordsFixture.qec',
                'MixedLoopRecordsFixture.lean', 'MixedLoopRecordsFixture.qec',
                'NestedRuntimeGuardsFixture.lean', 'NestedRuntimeGuardsFixture.qec',
                'ProgramRelocationFixture.lean')) {
            $fresh = Get-FileHash -LiteralPath (Join-Path '_scratch/review-certificates' $fixture)
            $saved = Get-FileHash -LiteralPath `
                (Join-Path '../FormalRV/Examples/CompilerExport' $fixture)
            if ($fresh.Hash -ne $saved.Hash) {
                throw "$fixture differs from fresh output; run with -Regenerate."
            }
        }
    } finally { Pop-Location }

    Push-Location $reviewRoot
    try {
        if ($Regenerate) {
            Invoke-ReviewStep 'lake' @('build', 'FormalRV.Compile.ArtifactRead')
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M3000',
                'compiler/test/generate_parsed_artifacts.lean')
        }
        Invoke-ReviewStep 'lake' @('build', 'FormalRV.Compile.IndexScope',
            'FormalRV.Compile.CertifiedFuel',
            'FormalRV.Compile.ParametricExpansion', 'FormalRV.Compile.TableMaxReadControls',
            'FormalRV.Compile.FrameComposition', 'FormalRV.Compile.ResourceComposition',
            'FormalRV.Compile.ParametricControlFlow', 'FormalRV.QParamQEC.TableMaxFileControls',
            'FormalRV.Examples.CompilerExport.ParametricRotationControls',
            'FormalRV.Examples.CompilerExport.ParametricRotationCorrect',
            'FormalRV.Examples.CompilerExport.CorpusParametricSurface',
            'FormalRV.Examples.CompilerExport.CorpusParametricSurgery',
            'FormalRV.Examples.CompilerExport.CorpusQuantum',
            'FormalRV.Compile.SymbolicBoundControls',
            'FormalRV.Compile.ParametricFileCoverage',
            'FormalRV.Examples.CompilerExport.CorpusBoundAudit',
            'FormalRV.Examples.CompilerExport.ParametricSyntaxControls',
            'FormalRV.Examples.CompilerExport.ParametricComposedCorrect',
            'FormalRV.Compile.AffinePlacement',
            'FormalRV.Examples.CompilerExport.ActualGuardComposition',
            'FormalRV.Examples.CompilerExport.GuardedLoopQuantum',
            'FormalRV.Examples.CompilerExport.RecordAliasControls',

            'FormalRV.Examples.CompilerExport.SharedParentCorrect',
            'FormalRV.Compile.CompilerContext',
            'FormalRV.Examples.CompilerExport.PortOverwriteCorrect',
            'FormalRV.Compile.LoopEntry',
            'FormalRV.Examples.CompilerExport.LoopScopeCounterexamples',
            'FormalRV.Examples.CompilerExport.CallScopeCorrect',
            'FormalRV.Compile.CallReturnContext',
            'FormalRV.Examples.CompilerExport.CallReturnCorrect',
            'FormalRV.Examples.CompilerExport.CallReturnQuantum',
            'FormalRV.Compile.TraversalCoverage',
            'FormalRV.Compile.SourceLeafBounds',
            'FormalRV.Compile.PreparationLayoutComplete',
            'FormalRV.Examples.CompilerExport.GuardedLoopTraversal',
            'FormalRV.Examples.CompilerExport.TraversalControls',
            'FormalRV.Compile.PhysicalFileCoverage',
            'FormalRV.Compile.TargetContinuation',
            'FormalRV.Examples.CompilerExport.PhysicalActionControls',
            'FormalRV.Examples.CompilerExport.ParametricContinuationQuantum',
            'FormalRV.Compile.ConstructedQuantumCoverage',
            'FormalRV.Examples.CompilerExport.AutomaticDerivations',
            'FormalRV.Examples.CompilerExport.AutomaticQuantumCoverage',
            'FormalRV.Examples.CompilerExport.LoopRecordQuantum',
            'FormalRV.Examples.CompilerExport.EffectQuantum',
            'FormalRV.Examples.CompilerExport.LocalSequenceQuantum',
            'FormalRV.Examples.CompilerExport.LocalFileStructure',
            'FormalRV.Examples.CompilerExport.LocalSharedParent',
            'FormalRV.Examples.CompilerExport.ConstructedGuardQuantum',
            'FormalRV.Examples.CompilerExport.HierarchicalQuantum',
            'FormalRV.Examples.CompilerExport.EmbeddedScopeQuantum',
            'FormalRV.Examples.CompilerExport.ParameterGap',
            'FormalRV.Examples.CompilerExport.CommonReceipt',
            'FormalRV.Examples.CompilerExport.ParameterGapUniform',
            'FormalRV.Examples.CompilerExport.LoopGap',
            'FormalRV.Examples.CompilerExport.LoopGapQuantum',
            'FormalRV.Examples.CompilerExport.RotationContext',
            'FormalRV.Examples.CompilerExport.SparseHierarchy',
            'FormalRV.Examples.CompilerExport.ConstructedHistory',
            'FormalRV.Examples.CompilerExport.ChoiceSpine',
            'FormalRV.Examples.CompilerExport.NestedChoice',
            'FormalRV.Examples.CompilerExport.NestedEmbedding',
            'FormalRV.Examples.CompilerExport.GuardNestedChoiceFile',
            'FormalRV.Examples.CompilerExport.AffineLoopRecords',
            'FormalRV.Examples.CompilerExport.MixedLoopRecords',
            'FormalRV.Examples.CompilerExport.LoopRecordReentry',
            'FormalRV.Examples.CompilerExport.ConstructedRecordLoop',
            'FormalRV.Examples.CompilerExport.ConstructedPreparationLoop',
            'FormalRV.Examples.CompilerExport.ConstructedLoopExit',
            'FormalRV.Examples.CompilerExport.ConstructedLoopContext',
            'FormalRV.Examples.CompilerExport.ScopedLoopParents',
            'FormalRV.Examples.CompilerExport.RelocatedParents',
            'FormalRV.Examples.CompilerExport.ScopedLoweringParents',
            'FormalRV.Examples.CompilerExport.OriginAllocationContext',
            'FormalRV.Examples.CompilerExport.OriginLoopReturn',
            'FormalRV.Examples.CompilerExport.RecursiveOrigins',
            'FormalRV.Examples.CompilerExport.RelocatedProgram',
            'FormalRV.Examples.CompilerExport.ScopedLeafParents',
            'FormalRV.Examples.CompilerExport.ScopedRecordSelectors',
            'FormalRV.Examples.CompilerExport.ScopedRecordSequence',
            'FormalRV.Examples.CompilerExport.ScopedCursorSequence',
            'FormalRV.Examples.CompilerExport.ScopedSequenceCorrect',
            'FormalRV.Examples.CompilerExport.ScopedOverwriteCorrect',
            'FormalRV.Examples.CompilerExport.ScopedNestedGuards',
            'FormalRV.Examples.CompilerExport.ScopedGuardedArtifacts',
            'FormalRV.Examples.CompilerExport.ScopedEmbeddedCorrect',
            'FormalRV.Examples.CompilerExport.ScopedSparseEmbedded',
            'FormalRV.Examples.CompilerExport.ScopedParameterGap',
            'FormalRV.Examples.CompilerExport.ScopedRecursiveChoices',
            'FormalRV.Examples.CompilerExport.SymbolicFamilySelectors',
            'FormalRV.Examples.CompilerExport.OrderedFamilySelectors',
            'FormalRV.Examples.CompilerExport.ScopedFamilyConsumers',
            'FormalRV.Examples.CompilerExport.FamilyBinderReentry',
            'FormalRV.Examples.CompilerExport.ScopedEffectReentry',
            'FormalRV.Examples.CompilerExport.ScopedEffectIterations',
            'FormalRV.Examples.CompilerExport.ScopedLoopRecordExports',
            'FormalRV.Examples.CompilerExport.ScopedLoopContextExports',
            'FormalRV.Examples.CompilerExport.ScopedLoopExit',
            'FormalRV.Examples.CompilerExport.ScopedLoopContinuation',
            'FormalRV.Examples.CompilerExport.LoopContinuationChecks',
            'FormalRV.Examples.CompilerExport.ScopedLoopChoiceContinuation',
            'FormalRV.Examples.CompilerExport.GeneratedScopedLoop',
            'FormalRV.Examples.CompilerExport.GeneratedScopedProgram',
            'FormalRV.Examples.CompilerExport.NestedRecordSummaries',
            'FormalRV.Examples.CompilerExport.NestedRecordSelectors',
            'FormalRV.Examples.CompilerExport.GeneratedRecordSelectors',
            'FormalRV.Examples.CompilerExport.IndexedRecordSelectors',
            'FormalRV.Examples.CompilerExport.NestedIndexedRecordSelectors',
            'FormalRV.Examples.CompilerExport.RecordSubstitutionControls',
            'FormalRV.Examples.CompilerExport.GeneratedRecordContext',
            'FormalRV.Examples.CompilerExport.GeneratedGuardedRecordContext',
            'FormalRV.Examples.CompilerExport.GeneratedChoiceRecordContext',
            'FormalRV.Examples.CompilerExport.GeneratedEmbeddedRecordContext',
            'FormalRV.Examples.CompilerExport.GeneratedRecursiveLoopBody',
            'FormalRV.Examples.CompilerExport.GeneratedRecursiveLoopReturn',
            'FormalRV.Examples.CompilerExport.GeneratedRecursiveDispatch',
            'FormalRV.Examples.CompilerExport.GeneratedRecursiveJoins',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingResources',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingReturn',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingCaller',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingCounter',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingCounterReplay',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingCounterCaller',
            'FormalRV.Examples.CompilerExport.GeneratedDescendingDispatch',
            'FormalRV.Examples.CompilerExport.CheckedDescendingNested',
            'FormalRV.Examples.CompilerExport.GeneratedCallBudget',
            'FormalRV.Examples.CompilerExport.RankedLookupCalls',
            'FormalRV.Examples.CompilerExport.GeneratedCallRecordReturn',
            'FormalRV.Examples.CompilerExport.GeneratedCallFrames',

            'FormalRV.Examples.CompilerExport.FramedSurgeryControls',
            'FormalRV.Examples.CompilerExport.GeneratedFramedCalls',
            'FormalRV.Examples.CompilerExport.GeneratedCallEntry',
            'FormalRV.Examples.CompilerExport.GeneratedCallContinuation',
            'FormalRV.Examples.CompilerExport.GeneratedGuardedCallReturn',
            'FormalRV.Examples.CompilerExport.GeneratedRetainedSourceLink',
            'FormalRV.Examples.CompilerExport.GeneratedRetainedCallLink',
            'FormalRV.Examples.CompilerExport.GeneratedRetainedCallReplay',
            'FormalRV.Examples.CompilerExport.RetainedFamilyDomain',

            'FormalRV.Examples.CompilerExport.GeneratedCallLoopMutations',
            'FormalRV.Examples.CompilerExport.GeneratedCallSignature',
            'FormalRV.Examples.CompilerExport.GeneratedBodyFraming',
            'FormalRV.Examples.CompilerExport.GeneratedGuardFraming',
            'FormalRV.Examples.CompilerExport.GeneratedProgramFraming',
            'FormalRV.Examples.CompilerExport.GeneratedPrimitiveComparison',
            'FormalRV.Examples.CompilerExport.GeneratedControlComparison',
            'FormalRV.Examples.CompilerExport.RecursiveMultiplicityChecks',
            'FormalRV.Examples.CompilerExport.RankedTargetExamples',
            'FormalRV.Examples.CompilerExport.ReportedTargetExamples',
            'FormalRV.Examples.CompilerExport.ReportedSourceExamples',
            'FormalRV.Examples.CompilerExport.ReportedMultiplicityExamples',
            'FormalRV.Examples.CompilerExport.CodeBasisGate',
            'FormalRV.Examples.CompilerExport.RecursiveReturnChecks',
            'FormalRV.Examples.CompilerExport.RecursivePortReturnChecks',
            'FormalRV.Examples.CompilerExport.NativeLoweringPlanChecks',
            'FormalRV.Examples.CompilerExport.NativePlanCoverageControls',
            'FormalRV.Examples.CompilerExport.NativePlanReservationControls',
            'FormalRV.Examples.CompilerExport.NativePlanMeasurementControls',
            'FormalRV.Examples.CompilerExport.NativePlanCallControls',
            'FormalRV.Examples.CompilerExport.NativePlanHeaderControls',
            'FormalRV.Examples.CompilerExport.NativePlanOperandControls',
            'FormalRV.Examples.CompilerExport.NativePlanRecordControls',
            'FormalRV.Examples.CompilerExport.NativePlanAllocationControls',
            'FormalRV.Examples.CompilerExport.NativePlanPortBoundsControls',
            'FormalRV.Examples.CompilerExport.ExtractionFaultAudit',
            'FormalRV.Examples.CompilerExport.SurgeryPreparationAudit',
            'FormalRV.Examples.CompilerExport.SurgeryCompletionAudit',
            'FormalRV.Examples.SignedExtraction.Controls',
            'FormalRV.Examples.SignedExtraction.five_transfer',
            'FormalRV.Examples.ContractedExtraction.Audit',
            'FormalRV.Examples.ContractedExtraction.MaintenanceAudit',
            'FormalRV.Examples.ContractedExtraction.AddressedAudit',
            'FormalRV.Examples.DeliveryPorts.LatencyAudit',
            'FormalRV.Examples.DeliveryPorts.FactoryAudit',
            'FormalRV.Examples.DeliveryPorts.ServicePortsAudit',
            'FormalRV.Examples.DeliveryPorts.CanonicalContractAudit',
            'FormalRV.Examples.DeliveryPorts.SourceResources',
            'FormalRV.Examples.SourcePasses.Audit',
            'FormalRV.Examples.CallSummaries.Audit',
            'FormalRV.Examples.CallSummaries.Compact',
            'FormalRV.Examples.GlobalCapacity.ReaderAliases',
            'FormalRV.Examples.GlobalCapacity.LookupSource',
            'FormalRV.Examples.GlobalCapacity.LookupNative',
            'FormalRV.Examples.GlobalCapacity.LookupText',
            'FormalRV.Examples.GlobalCapacity.LookupTarget',
            'FormalRV.Examples.CompilerExport.TextChunks',

            'FormalRV.Compile.NativePlanArtifact',
            'FormalRV.Compile.ArtifactSourceText',
            'FormalRV.Compile.NativePlanRecursion',
            'FormalRV.Examples.RecursionAdmission.Audit',
            'FormalRV.Examples.GlobalCapacity.Audit',
            'FormalRV.Examples.DataCapacity.Audit',
            'FormalRV.Examples.CallRecords.Audit',
            'FormalRV.Examples.ResourceComposition.Audit',
            'FormalRV.Examples.ResourceComposition.Uniform',
            'FormalRV.Examples.ResourceComposition.Constructed',
            'FormalRV.Examples.ResourceComposition.Relocated',
            'FormalRV.Examples.GlobalCapacity.OriginalLookupScope',
            'FormalRV.Examples.GlobalCapacity.OriginalLookupExampleScope',
            'FormalRV.Examples.GlobalCapacity.ScopedResources',
            'FormalRV.Examples.GlobalCapacity.OriginalLookupTarget',
            'FormalRV.Examples.ResourceComposition.Emitted',
            'FormalRV.Examples.ResourceComposition.Calls',
            'FormalRV.Examples.ResourceComposition.Coefficients',
            'FormalRV.Examples.ResourceComposition.RepeatedSummary',
            'FormalRV.Examples.ResourceComposition.RecursiveFile',
            'FormalRV.Examples.ResourceComposition.RecursiveScope',
            'FormalRV.Examples.ResourceComposition.RecursiveContracts',
            'FormalRV.Examples.ResourceComposition.GeneratedRegions',
            'FormalRV.Examples.ResourceComposition.GeneratedGraph',
            'FormalRV.Compile.NativeFamilyArtifact',
            'FormalRV.Examples.ResourceComposition.TableFile',
            'FormalRV.Examples.ResourceComposition.Physical',
            'FormalRV.Examples.ResourceComposition.System',
            'FormalRV.Examples.ResourceComposition.TableReader',
            'FormalRV.Examples.LocalGadgetScaling.ClockOutputs',
            'FormalRV.Examples.GuardReservation.Audit',
            'FormalRV.Examples.ControlScope.Audit',
            'FormalRV.Compile.EmittedExtraction',
            'FormalRV.Examples.EmittedExtraction.Audit',
            'FormalRV.Examples.EmittedExtraction.RelocatedAlias',
            'FormalRV.Examples.SourcePasses.ArtifactAudit',
            'FormalRV.Examples.SourceNormalization.Audit',
            'FormalRV.Examples.LocalProtocols.Audit',
            'FormalRV.Compile.CodeSelection',
            'FormalRV.Examples.CodeSelection.Audit',
            'FormalRV.Examples.CodeSelection.Registry',
            'FormalRV.Examples.CompilerExport.RecursiveResourceExamples',
            'FormalRV.Examples.CompilerExport.RecursiveCursorChecks',
            'FormalRV.Examples.CompilerExport.ParentFootprintChecks',
            'FormalRV.Examples.CompilerExport.RecursivePortPreservationChecks',
            'FormalRV.Examples.CompilerExport.RecursivePortConstruction',
            'FormalRV.Examples.CompilerExport.CallBinderCaptureChecks',
            'FormalRV.Examples.CompilerExport.DuplicateGadgetChecks',
            'FormalRV.Examples.CompilerExport.ArtifactCallConstruction',
            'FormalRV.Examples.CompilerExport.ArtifactControlRead',
            'FormalRV.Examples.CompilerExport.ArtifactRotationRead',
            'FormalRV.Examples.CompilerExport.ArtifactQuantumChecks',
            'FormalRV.Examples.CompilerExport.ArtifactGapQuantum',
            'FormalRV.Examples.CompilerExport.DescendingRecordRead',
            'FormalRV.Examples.CompilerExport.PowerAssociativity',
            'FormalRV.Examples.CompilerExport.ConditionalIndices',
            'FormalRV.QParamPPM.File',
            'FormalRV.Compile.MachineResourceProduct',
            'FormalRV.Compile.ReplayAllocationTransport',
            'FormalRV.Compile.ScopedRecursiveRecordSummary',
            'FormalRV.Compile.ScopedProgramRecords',
            'FormalRV.Examples.CompilerExport.LoopChoiceContinuationChecks',
            'FormalRV.Examples.CompilerExport.SingleTripParents',
            'FormalRV.Examples.CompilerExport.SingleTripParentsQuantum')
        Invoke-ReviewStep 'lake' @('build', 'FormalRV.Compile.RotationMatching',
            'FormalRV.Examples.CompilerExport.RotationInstrumentControls',
            'FormalRV.Examples.CompilerExport.RotationMutationControls',
            'FormalRV.Examples.CompilerExport.RotationPortControls',
            'FormalRV.Compile.ValidationAudit',
            'FormalRV.Compile.CodeInterpretation', 'FormalRV.Compile.SignedPauliMatrix',
            'FormalRV.Compile.ValidatedSequence', 'FormalRV.QParamSys.FromSys',
            'FormalRV.Compile.CheckedExecution',
            'FormalRV.Compile.EncodedExecution', 'FormalRV.Compile.ExecutionObservation',
            'FormalRV.Compile.ExecutionCertification',
            'FormalRV.Compile.ArtifactCertification',
            'FormalRV.Compile.CheckedPreparationExecution', 'FormalRV.Compile.PreparationLayout',
            'FormalRV.Compile.PhysicalPreparation',
            'FormalRV.Compile.CanonicalPreparationExecution',
            'FormalRV.Compile.PreparationReadout',
            'FormalRV.Compile.PreparationMass',
            'FormalRV.Compile.PreparationPositivity',
            'FormalRV.Compile.GuardedPreparationCursor',
            'FormalRV.Compile.GuardedTargetExecution',
            'FormalRV.Compile.GuardedObservation',
            'FormalRV.Compile.GuardedExecutionSimulation',
            'FormalRV.Compile.DynamicPreparationMatch',
            'FormalRV.Compile.DynamicPreparationSimulation',
            'FormalRV.Examples.CompilerExport.DynamicPreparationControls',
            'FormalRV.Compile.DynamicReplay',
            'FormalRV.Compile.DynamicAtomCoverage',
            'FormalRV.Compile.DynamicReplayProducer',
            'FormalRV.Compile.DynamicReplaySimulation',
            'FormalRV.Compile.SignedDelivery',
            'FormalRV.Compile.EncodedActiveReset',
            'FormalRV.Compile.EncodedResourceReset',
            'FormalRV.Compile.SignedResourceObservation',
            'FormalRV.Compile.SignedCCZObservation',
            'FormalRV.Compile.BlockObservation',
            'FormalRV.Compile.LogicalSubsystem',
            'FormalRV.Compile.SignedPlacedDelivery',
            'FormalRV.Compile.DynamicFileScope',
            'FormalRV.Compile.DynamicFileStructure',
            'FormalRV.Compile.BlockRegister',
            'FormalRV.Compile.BlockRegisterOperators',
            'FormalRV.Compile.InventoryLogicalLayout',
            'FormalRV.Compile.InventoryPhysicalLayout',
            'FormalRV.Compile.InventoryRegister',
            'FormalRV.Compile.AddressedTensorTransport',
            'FormalRV.Compile.InventoryRegisterActions',
            'FormalRV.Compile.PartialLogicalLayout',
            'FormalRV.Compile.PartialLogicalObservation',
            'FormalRV.Compile.CursorLogicalLayout',
            'FormalRV.Compile.BlockRegisterChecks',
            'FormalRV.Compile.InventoryRegisterChecks',
            'FormalRV.Compile.LogicalSubsystemActions',
            'FormalRV.Examples.CompilerExport.DynamicReplayControls',
            'FormalRV.Examples.CompilerExport.EncodedActiveResetControls',
            'FormalRV.Examples.CompilerExport.DynamicFileStructureControls',
            'FormalRV.Examples.CompilerExport.GeneratedObservationControls',
            'FormalRV.Examples.CompilerExport.InventoryLayoutControls',
            'FormalRV.Examples.CompilerExport.SparseCursorControls',
            'FormalRV.Compile.CursorRegister',
            'FormalRV.Compile.PartialLogicalActions',
            'FormalRV.Compile.CursorRegisterActions',
            'FormalRV.Compile.EmittedSignedDelivery',
            'FormalRV.Compile.CursorSourceFactors',
            'FormalRV.Compile.CursorSourceActions',
            'FormalRV.Examples.CompilerExport.CursorRegisterControls',
            'FormalRV.Examples.CompilerExport.EmittedDeliveryControls',
            'FormalRV.Compile.CursorObservationFamily',
            'FormalRV.Compile.CursorOrdinarySemantics',
            'FormalRV.Compile.CursorOrdinaryReplay',
            'FormalRV.Examples.CompilerExport.CursorReplayControls',
            'FormalRV.Compile.CursorPreparationIsolation',
            'FormalRV.Compile.CursorFreshness',
            'FormalRV.Compile.BlockFamilyPermutation',
            'FormalRV.Compile.EncodedBlockReset',
            'FormalRV.Compile.ResourceRebinding',
            'FormalRV.Compile.InventoryResourceSelection',
            'FormalRV.Compile.InventoryBlockChart',
            'FormalRV.Compile.InventoryResourceChart',
            'FormalRV.Compile.InventoryResourceBits',
            'FormalRV.Compile.InventoryResourceReset',
            'FormalRV.Compile.SignedResourceChart',
            'FormalRV.Compile.InventorySignedDelivery',
            'FormalRV.Compile.PartialLogicalReduction',
            'FormalRV.Compile.CursorDeliveryReduction',
            'FormalRV.Compile.PartialLogicalShadow',
            'FormalRV.Compile.LogicalSubsystemComplement',
            'FormalRV.Compile.LogicalSubsystemObservation',
            'FormalRV.Compile.LogicalSubsystemReset',
            'FormalRV.Compile.DisjointLogicalSelection',
            'FormalRV.Compile.CursorResourceSelection',
            'FormalRV.Compile.PartialLogicalRebind',
            'FormalRV.Compile.CursorRebinding',
            'FormalRV.Compile.CursorReachability',
            'FormalRV.Compile.MagicStatePermutation',
            'FormalRV.Compile.SignedResourceOrder',
            'FormalRV.Compile.SpectatorReset',
            'FormalRV.Compile.CursorShadowDelivery',
            'FormalRV.Compile.WireObservationChart',
            'FormalRV.Compile.PartialLogicalObservationChart',
            'FormalRV.Compile.DisjointLogicalChart',
            'FormalRV.Compile.CursorResourceObservation',
            'FormalRV.Compile.DisjointRebindingQuantum',
            'FormalRV.Compile.InventoryLogicalResourceChart',
            'FormalRV.Compile.InventoryServiceReset',
            'FormalRV.Compile.InventoryDeliveryModel',
            'FormalRV.Compile.CursorPreparationQuantum',
            'FormalRV.Compile.CursorPreparationReplay',
            'FormalRV.Compile.CursorReplayLocals',
            'FormalRV.Compile.CursorReplayProbability',
            'FormalRV.Compile.CursorFileExecution',
            'FormalRV.Compile.InventoryExecutionProperties',
            'FormalRV.Compile.PartialLogicalInput',
            'FormalRV.Compile.CursorDeclaredInput',
            'FormalRV.Compile.DynamicFileQuantum',
            'FormalRV.Compile.DynamicFileProbability',
            'FormalRV.Compile.DynamicFileCoverage',
            'FormalRV.Compile.ExternalInjectionBranches',
            'FormalRV.Compile.NamedInjectionPreparation',
            'FormalRV.Compile.CanonicalPaddedOperator',
            'FormalRV.Compile.WireObservationOperators',
            'FormalRV.Compile.CanonicalInjectionAxes',
            'FormalRV.Compile.CanonicalInjectionReset',
            'FormalRV.Examples.CompilerExport.InjectionBridgeControls',
            'FormalRV.Compile.CanonicalInjectionRelations',
            'FormalRV.Compile.ExternalQuarterExecution',
            'FormalRV.Compile.CanonicalQuarterExecution',
            'FormalRV.Compile.CanonicalQuarterChannel',
            'FormalRV.Compile.CanonicalQuarterCorrect',
            'FormalRV.Examples.CompilerExport.QuarterCapsuleControls',
            'FormalRV.Compile.PreparedHelperTrace',
            'FormalRV.Compile.CanonicalHelperDiscard',
            'FormalRV.Compile.CanonicalQuarterDiscard',
            'FormalRV.Examples.CompilerExport.QuarterDiscardControls',
            'FormalRV.Compile.CanonicalTResetChannel',
            'FormalRV.Compile.CanonicalTComposition',
            'FormalRV.Examples.CompilerExport.TCompositionControls',
            'FormalRV.Compile.DisjointHelperObservation',
            'FormalRV.Compile.CanonicalDataDiscard',
            'FormalRV.Compile.SelectedDataAction',
            'FormalRV.Compile.SelectedQuarterInstrument',
            'FormalRV.Compile.SelectedTChannel',
            'FormalRV.Examples.CompilerExport.DataDiscardControls',
            'FormalRV.Compile.CanonicalCompatibleAxes',
            'FormalRV.Compile.InjectionRecordInstrument',
            'FormalRV.Compile.SelectedTCorrectness',
            'FormalRV.Compile.CertifiedInjectionInstrument',
            'FormalRV.Examples.CompilerExport.InjectionAxisCertificate',
            'FormalRV.Examples.CompilerExport.InjectionInstrumentControls',
            'FormalRV.Examples.CompilerExport.InjectionMutationControls',
            'FormalRV.Examples.CompilerExport.FullInjectionCertificate',
            'FormalRV.Examples.CompilerExport.FullResourceCertificate',
            'FormalRV.Examples.CompilerExport.InjectionIndexControls',
            'FormalRV.Examples.CompilerExport.DynamicQuantumControls',
            'FormalRV.Compile.DisjointRebindingChart',
            'FormalRV.Compile.CursorRebindingChart',
            'FormalRV.Compile.CanonicalPreparationChart',
            'FormalRV.Compile.SignedResourcePortChart',
            'FormalRV.Examples.CompilerExport.CursorResourceSelectionControls',
            'FormalRV.Examples.CompilerExport.CursorRebindingControls',
            'FormalRV.Compile.PartialLogicalSwap',
            'FormalRV.Compile.PartialLogicalSwapBits',
            'FormalRV.Compile.PartialLogicalIndexBits',
            'FormalRV.Compile.PartialLogicalCross',
            'FormalRV.Compile.PartialLogicalShadowObservation',
            'FormalRV.Examples.CompilerExport.LogicalSubsystemObservationControls',
            'FormalRV.Examples.CompilerExport.InventoryResourceChartControls',
            'FormalRV.Examples.CompilerExport.PreparationIsolationControls',
            'FormalRV.Compile.CanonicalDecodedArtifact', 'FormalRV.Compile.DecodedPreparation',
            'FormalRV.Compile.EncodingCompletenessDensity',
            'FormalRV.Compile.SparseEncodingCompleteness',
            'FormalRV.Compile.ArtifactText', 'FormalRV.Examples.CompilerExport.ArtifactFixtures',
            'FormalRV.Examples.CompilerExport.ArtifactParsedFixtures',
            'FormalRV.Examples.CompilerExport.ExecutionExpansionControls',
            'FormalRV.Examples.CompilerExport.QuantumCompilationControls',
            'FormalRV.Examples.CompilerExport.CodeRankControls',
            'FormalRV.Examples.CompilerExport.CodeRankAddressedControls',
            'FormalRV.Examples.CompilerExport.CodeRankPlacedControls',
            'FormalRV.Examples.CompilerExport.CodeRankQuantumControls',
            'FormalRV.Examples.CompilerExport.RankedExecutionControls',
            'FormalRV.Examples.CompilerExport.EncodingControls',
            'FormalRV.Examples.CompilerExport.EncodingCompletenessControls',
            'FormalRV.Examples.CompilerExport.EncodingCompletenessCodeControls',
            'FormalRV.Examples.CompilerExport.CanonicalSourceControls',
            'FormalRV.Examples.CompilerExport.CanonicalInputControls',
            'FormalRV.Examples.CompilerExport.PreparationCompilationControls',
            'FormalRV.Examples.CompilerExport.PreparationQuantumControls',
            'FormalRV.Examples.CompilerExport.PreparationTraceControls',
            'FormalRV.Examples.CompilerExport.KrausDiagramControls',
            'FormalRV.Examples.CompilerExport.CanonicalPreparationControls',
            'FormalRV.Examples.CompilerExport.CanonicalDeliveryControls',
            'FormalRV.Examples.CompilerExport.PreparationOutputControls',
            'FormalRV.Examples.CompilerExport.ArtifactHeaderControls',
            'FormalRV.Examples.CompilerExport.PreparationRebindControls',
            'FormalRV.Examples.CompilerExport.PreparationPhysicalControls',
            'FormalRV.Examples.CompilerExport.PreparationMassControls',
            'FormalRV.Examples.CompilerExport.PreparationPositivityControls',
            'FormalRV.Examples.CompilerExport.GuardedPreparationControls',
            'FormalRV.Examples.CompilerExport.GuardedTargetControls',
            'FormalRV.Examples.CompilerExport.GuardedQuantumModel',
            'FormalRV.Examples.CompilerExport.GuardedQuantumProducts',
            'FormalRV.Examples.CompilerExport.GuardedQuantumControls',
            'FormalRV.Examples.CompilerExport.GuardedOverwriteModel',
            'FormalRV.Examples.CompilerExport.GuardedOverwriteLocals',
            'FormalRV.Examples.CompilerExport.GuardedOverwriteControls',
            'FormalRV.Examples.CompilerExport.GuardedOverwriteRegression',
            'FormalRV.Examples.CompilerExport.PreparationDeliveryControls',
            'FormalRV.Examples.CompilerExport.PreparationCanonicalControls',
            'FormalRV.Examples.CompilerExport.GeneralCodeControls',
            'FormalRV.Compile.ExactMatrixEncoder',
            'FormalRV.Compile.ExactMatrixCompleteness',
            'FormalRV.Compile.BlockEncoding',
            'FormalRV.Compile.BlockEncodingFamily',
            'FormalRV.Compile.BlockEncodingDimension',
            'FormalRV.Compile.PlacedBlockEncoding',
            'FormalRV.Compile.CertifiedCodeBlock',
            'FormalRV.Compile.CodeRankSearch',
            'FormalRV.Compile.CodeBlockProducer',
            'FormalRV.Compile.LogicalEncoderSearch',
            'FormalRV.Compile.PauliTrace',
            'FormalRV.Compile.SignedCodespaceExistence',
            'FormalRV.Compile.DeclaredLogicalMatrices',
            'FormalRV.Compile.LogicalProjectorExistence',
            'FormalRV.Compile.LogicalEncoderCandidate',
            'FormalRV.Compile.LogicalEncoderOrbit',
            'FormalRV.Compile.LogicalEncoderGram',
            'FormalRV.Compile.CanonicalLogicalAction',
            'FormalRV.Compile.LogicalEncoderActions',
            'FormalRV.Compile.LogicalEncoderCoverage',
            'FormalRV.Compile.PauliBinaryDual',
            'FormalRV.Compile.CodeBasisDimension',
            'FormalRV.Compile.EncoderCompletenessFromRank',
            'FormalRV.Compile.LogicalEncoderComplete',
            'FormalRV.Compile.LayoutSearch',
            'FormalRV.Compile.ReachableMergeSigns',
            'FormalRV.Compile.MergedDeclarationRank',
            'FormalRV.Compile.MergedDeclarationSemantics',
            'FormalRV.Compile.CheckedMergedDeclaration',
            'FormalRV.Examples.CompilerExport.CodeRankSearchControls',
            'FormalRV.Examples.CompilerExport.LogicalEncoderSearchControls',
            'FormalRV.Examples.CompilerExport.LogicalEncoderCoverageControls',
            'FormalRV.Examples.CompilerExport.LayoutSearchControls',
            'FormalRV.Examples.CompilerExport.MergedDeclarationControls',
            'FormalRV.Examples.CompilerExport.GeneralCodeEncoding',
            'FormalRV.Examples.CompilerExport.GeneralCodeCompleteness',
            'FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt',
            'FormalRV.Examples.CompilerExport.GeneralCodeBlockControls',
            'FormalRV.Examples.CompilerExport.ReachableMergeControls',
            'FormalRV.QParamSys.EmittedRoundTrip', 'FormalRV.QParamSys.RoundTrip',
            'FormalRV.QParamSys.ChunkedRoundTrip',
            'FormalRV.QParamSpecSys.ControlTests', 'FormalRV.QParamSpecSys.OccupancyProofs',
            'FormalRV.QParamSpecSys.Lifetimes', 'FormalRV.System.Compile',
            'FormalRV.System.RecordBands', 'FormalRV.QParamSpecSys.Laws',
            'FormalRV.QParamSpecSys.BoundsProofs')
        # These files must be checked directly: Lake does not track the external artifact bytes.
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/LoopContinuationChecks.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/LoopChoiceContinuationChecks.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean',
            'compiler/_scratch/review-certificates/AllFixtures.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M6000',
            'FormalRV/Examples/CompilerExport/ArtifactControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactEncodedRead.olean',
            'FormalRV/Examples/CompilerExport/ArtifactEncodedRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactPreparationRead.olean',
            'FormalRV/Examples/CompilerExport/ArtifactPreparationRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactGuardedRead.olean',
            'FormalRV/Examples/CompilerExport/ArtifactGuardedRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/GuardedOverwriteArtifact.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/DynamicGuardedArtifact.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/GeneralCodeControls.olean',
            'FormalRV/Examples/CompilerExport/GeneralCodeControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/GeneralCodeQuantum.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactReadControls.olean',
            'FormalRV/Examples/CompilerExport/ArtifactReadControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactEncodedReceipt.olean',
            'FormalRV/Examples/CompilerExport/ArtifactEncodedReceipt.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/ArtifactExportReceipt.olean',
            'FormalRV/Examples/CompilerExport/ArtifactExportReceipt.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M5000',
            'FormalRV/Examples/CompilerExport/EncodedArtifactControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/CompilerExport/DecodedArtifactControls.olean',
            'FormalRV/Examples/CompilerExport/DecodedArtifactControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/DecodedArtifactMutationControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/PreparationDecodedControls.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'compiler/test/call_placement_parse.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'compiler/test/power_associativity.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ArtifactCallConstruction.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ArtifactControlRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ArtifactRotationRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ArtifactQuantumChecks.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ArtifactGapQuantum.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/DescendingRecordRead.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/PowerAssociativity.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ConditionalIndices.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ReportedTargetExamples.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ReportedSourceExamples.lean')
        foreach ($reviewProof in @(
            'FormalRV/Examples/CompilerExport/ReportedMultiplicityExamples.lean',
            'FormalRV/Examples/CompilerExport/CodeBasisGate.lean',
            'FormalRV/Examples/CompilerExport/RecursiveReturnChecks.lean',
            'FormalRV/Examples/CompilerExport/RecursivePortReturnChecks.lean',
            'FormalRV/Examples/CompilerExport/NativeLoweringPlanChecks.lean',
            'FormalRV/Examples/CompilerExport/NativePlanCoverageControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanReservationControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanMeasurementControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanCallControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanHeaderControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanOperandControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanRecordControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanAllocationControls.lean',
            'FormalRV/Examples/CompilerExport/NativePlanPortBoundsControls.lean')) {
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', $reviewProof)
        }
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'compiler/_scratch/review-certificates/NativeCoverageBatch.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/ExtractionFaultAudit.lean')
        foreach ($signedName in @('five', 'five_negative', 'yy', 'yy_negative', 'five_transfer')) {
            # External system/QEC text is not a Lake dependency. Refresh every imported
            # source/resource certificate before running the signed mutation controls.
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
                '-o', ".lake/build/lib/lean/FormalRV/Examples/SignedExtraction/$signedName.olean",
                "FormalRV/Examples/SignedExtraction/$signedName.lean")
        }
        foreach ($reviewProof in @(
            'FormalRV/Examples/CompilerExport/SurgeryPreparationAudit.lean',
            'FormalRV/Examples/CompilerExport/SurgeryCompletionAudit.lean',
            'FormalRV/Examples/SignedExtraction/Controls.lean')) {
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', $reviewProof)
        }
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/ContractedExtraction/Audit.lean')
        foreach ($reviewProof in @(
            'FormalRV/Examples/ContractedExtraction/MaintenanceAudit.lean',
            'FormalRV/Examples/ContractedExtraction/AddressedAudit.lean')) {
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', $reviewProof)
        }
        # Refresh the imported text certificate: Lake does not track the external QEC bytes.
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', '-s65536',
            '-o', '.lake/build/lib/lean/FormalRV/Examples/GlobalCapacity/LookupText.olean',
            'FormalRV/Examples/GlobalCapacity/LookupText.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', '-s65536',
            'FormalRV/Examples/GlobalCapacity/LookupTarget.lean')
        foreach ($reviewProof in @(
            'FormalRV/Examples/DeliveryPorts/LatencyAudit.lean',
            'FormalRV/Examples/DeliveryPorts/FactoryAudit.lean',
            'FormalRV/Examples/DeliveryPorts/ServicePortsAudit.lean',
            'FormalRV/Examples/DeliveryPorts/CanonicalContractAudit.lean',
            'FormalRV/Examples/DeliveryPorts/SourceResources.lean',
            'FormalRV/Examples/SourcePasses/Audit.lean',
            'FormalRV/Examples/CallSummaries/Audit.lean',
            'FormalRV/Examples/CallSummaries/Compact.lean',
            'FormalRV/Examples/GlobalCapacity/ReaderAliases.lean',
            'FormalRV/Examples/GlobalCapacity/LookupSource.lean',
            'FormalRV/Examples/GlobalCapacity/LookupNative.lean',
            'FormalRV/Examples/CompilerExport/TextChunks.lean',

            'FormalRV/Compile/NativePlanArtifact.lean',
            'FormalRV/Compile/ArtifactSourceText.lean',
            'FormalRV/Compile/NativePlanRecursion.lean',
            'FormalRV/Examples/RecursionAdmission/Recursive.lean',
            'FormalRV/Examples/RecursionAdmission/Helper.lean',
            'FormalRV/Examples/RecursionAdmission/Audit.lean',
            'FormalRV/Examples/GlobalCapacity/Renamed.lean',
            'FormalRV/Examples/GlobalCapacity/Audit.lean',
            'FormalRV/Examples/DataCapacity/Audit.lean',
            'FormalRV/Examples/CallRecords/Audit.lean',
            'FormalRV/Examples/ResourceComposition/Loop.lean',
            'FormalRV/Examples/ResourceComposition/Nested.lean',
            'FormalRV/Examples/ResourceComposition/Recursive.lean',
            'FormalRV/Examples/ResourceComposition/Guarded.lean',
            'FormalRV/Examples/ResourceComposition/Audit.lean',
            'FormalRV/Compile/NativePlanWindows.lean',
            'FormalRV/Compile/NativePlanLoopWindows.lean',
            'FormalRV/Examples/ResourceComposition/Uniform.lean',
            'FormalRV/Examples/ResourceComposition/Constructed.lean',
            'FormalRV/Examples/ResourceComposition/Relocated.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupScope.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupExampleScope.lean',
            'FormalRV/Examples/GlobalCapacity/Repaired.lean',
            'FormalRV/Examples/GlobalCapacity/ScopedResources.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupNativeData.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupNative.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupText.lean',
            'FormalRV/Examples/GlobalCapacity/OriginalLookupTarget.lean',
            'FormalRV/Examples/ResourceComposition/Emitted.lean',
            'FormalRV/Examples/ResourceComposition/ParameterGap.lean',
            'FormalRV/Examples/ResourceComposition/Calls.lean',
            'FormalRV/Examples/ResourceComposition/Coefficients.lean',
            'FormalRV/Examples/ResourceComposition/RepeatedSummary.lean',
            'FormalRV/Examples/ResourceComposition/RecursiveFile.lean',
            'FormalRV/Examples/ResourceComposition/RecursiveScope.lean',
            'FormalRV/Examples/ResourceComposition/RecursiveContracts.lean',
            'FormalRV/Examples/ResourceComposition/GeneratedRegions.lean',
            'FormalRV/Examples/ResourceComposition/GeneratedGraph.lean',
            'FormalRV/Examples/ResourceComposition/NestedCalls.lean',
            'FormalRV/Examples/ResourceComposition/DescendingCalls.lean',
            'FormalRV/Compile/NativeResourceGraph.lean',
            'FormalRV/Compile/NativeFamilyArtifact.lean',
            'FormalRV/Compile/NativeResourceRegions.lean',
            'FormalRV/Examples/ResourceComposition/Table.lean',
            'FormalRV/Examples/ResourceComposition/TableFile.lean',
            'FormalRV/Compile/LoopReservation.lean',
            'FormalRV/Compile/QecPhysicalCapacity.lean',
            'FormalRV/Examples/ResourceComposition/MultiLogical.lean',
            'FormalRV/Examples/ResourceComposition/Physical.lean',
            'FormalRV/Examples/ResourceComposition/System.lean',
            'FormalRV/Examples/ResourceComposition/TableReader.lean',
            'FormalRV/Examples/LocalGadgetScaling/ClockOutputs.lean',
            'FormalRV/Examples/GuardReservation/Audit.lean',
            'FormalRV/Examples/ControlScope/Rotation.lean',
            'FormalRV/Examples/ControlScope/Audit.lean',
            'FormalRV/Compile/EmittedExtraction.lean',
            'FormalRV/Examples/EmittedExtraction/Nested.lean',
            'FormalRV/Examples/EmittedExtraction/Audit.lean',
            'FormalRV/Examples/EmittedExtraction/RelocatedAlias.lean',
            'FormalRV/Examples/SourcePasses/ArtifactAudit.lean',
            'FormalRV/Examples/SourceNormalization/Shadowed.lean',
            'FormalRV/Examples/SourceNormalization/Nested.lean',
            'FormalRV/Examples/SourceNormalization/Audit.lean',
            'FormalRV/Examples/LocalProtocols/Collision.lean',
            'FormalRV/Examples/LocalProtocols/LP2.lean',
            'FormalRV/Examples/LocalProtocols/Audit.lean',
            'FormalRV/Compile/CodeSelection.lean',
            'FormalRV/Examples/CodeSelection/Audit.lean',
            'FormalRV/Examples/CodeSelection/Registry.lean')) {
            Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', $reviewProof)
        }
        # Exercise all compact-export gates, beyond the serialization-equality fixtures.
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000', '-s65536',
            'compiler/_scratch/review-certificates/CompactLoop.lean')
        # Re-read the external Lookup source even when Lake considers its proof up to date.
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M8000',
            'FormalRV/Examples/CompilerExport/RankedLookupCalls.lean')
        # The shared manifest-backed reader pass isolates large files, records their hashes
        # and can also be rerun independently without regeneration or the native suite.
        & (Join-Path $PSScriptRoot 'ReviewSystemReaders.ps1')
        # Public source/code/text/resource certificates and named fail-closed controls.
        & (Join-Path $PSScriptRoot 'TestQecPlanWorkflow.ps1')
        # Quoting the larger generated expressions needs additional elaboration stack.
        Invoke-ReviewStep 'lake' @('env', 'lean', '-M', '12000', '--tstack=131072',
            'FormalRV/Examples/SystemDemos/Proof.lean')
        Invoke-ReviewStep 'lake' @('env', 'lean',
            'FormalRV/Examples/SystemDemos/ResourceControls.lean')
    } finally { Pop-Location }
} finally { $env:LEAN_NUM_THREADS = $previousLeanThreads }
