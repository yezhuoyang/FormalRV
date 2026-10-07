[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
$djSpecRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$djSpecPreviousThreads = $env:LEAN_NUM_THREADS
Push-Location $djSpecRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    & lake build FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
    if ($LASTEXITCODE -ne 0) { throw 'DJ system specification dependency build failed.' }
    New-Item -ItemType Directory -Force '.lake/build/lib/lean/FormalRV/Examples/DJ' | Out-Null
    # Freshly read the external sysprog; an ordinary lake cache cannot track that input.
    & lake env lean -o '.lake/build/lib/lean/FormalRV/Examples/DJ/SystemSpec.olean' `
        'FormalRV/Examples/DJ/SystemSpec.lean'
    if ($LASTEXITCODE -ne 0) { throw 'DJ system specification check failed.' }
} finally {
    $env:LEAN_NUM_THREADS = $djSpecPreviousThreads
    Pop-Location
}
