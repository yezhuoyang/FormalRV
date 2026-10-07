[CmdletBinding()]
param()
$ErrorActionPreference = 'Stop'
$corpusRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$corpusPreviousThreads = $env:LEAN_NUM_THREADS
Push-Location $corpusRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $corpusCases = @('Pauli/90_Pauli', 'PauliSeq/91_PauliSeq', 'PauliLoop/92_PauliLoop',
        'PauliCond/93_PauliCond', 'PauliCall/94_PauliCall', 'QParamPPM/10_DJ',
        'QParamPPM/30_LoopMerge', 'QParamPPM/40_GadgetLoop')
    $corpusInputHashes = @{}
    foreach ($corpusCase in $corpusCases) {
        foreach ($corpusExtension in @('.qppm', '.machine', '.qec', '.sysprog')) {
            $corpusInput = "FormalRV/Examples/$corpusCase$corpusExtension"
            $corpusInputHashes[$corpusInput] = (Get-FileHash -LiteralPath $corpusInput).Hash
        }
    }
    & lake build FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand `
        FormalRV.Compile.System.Protocol.SystemConsumer FormalRV.Compile.Artifact.ArtifactRead `
        FormalRV.Compile.Artifact.ArtifactText FormalRV.QParamSpecPPM.Surface.FromQppm
    if ($LASTEXITCODE -ne 0) { throw 'Resource certificate framework build failed.' }
    $corpusModules = @('Pauli', 'PauliSeq', 'PauliLoop', 'PauliCond', 'PauliCall',
        'Readout', 'LoopMerge', 'GadgetLoop')
    New-Item -ItemType Directory -Force '.lake/build/lib/lean/FormalRV/Examples/SystemResources' |
        Out-Null
    foreach ($corpusModule in $corpusModules) {
        # sys_def embeds external bytes; force a fresh elaboration for every certificate.
        & lake env lean -o ".lake/build/lib/lean/FormalRV/Examples/SystemResources/$corpusModule.olean" `
            "FormalRV/Examples/SystemResources/$corpusModule.lean"
        if ($LASTEXITCODE -ne 0) { throw "Resource certificate failed: $corpusModule" }
    }
    & lake env lean -o '.lake/build/lib/lean/FormalRV/Examples/SystemResources/AdmissionControls.olean' `
        'FormalRV/Examples/SystemResources/AdmissionControls.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Resource corpus admission controls failed.' }
    & lake env lean -o '.lake/build/lib/lean/FormalRV/Examples/SystemResources/ReadoutSemanticBoundary.olean' `
        'FormalRV/Examples/SystemResources/ReadoutSemanticBoundary.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Source-linked readout semantic boundary failed.' }
    foreach ($corpusInput in $corpusInputHashes.Keys) {
        if ((Get-FileHash -LiteralPath $corpusInput).Hash -ne $corpusInputHashes[$corpusInput]) {
            throw "Resource proof input changed during checking; rerun: $corpusInput"
        }
    }
} finally {
    $env:LEAN_NUM_THREADS = $corpusPreviousThreads
    Pop-Location
}
