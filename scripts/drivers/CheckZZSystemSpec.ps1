[CmdletBinding()]
param()
$ErrorActionPreference = 'Stop'
$zzRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$zzPreviousThreads = $env:LEAN_NUM_THREADS
Push-Location $zzRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    & lake build FormalRV.QParamSpecSys.Certificate.ResourceReflection FormalRV.QParamSpecSys.Certificate.PoolRealization
    if ($LASTEXITCODE -ne 0) { throw 'ZZ resource framework build failed.' }
    # The external artifact must be read afresh even when Lake has cached the module.
    New-Item -ItemType Directory -Force '.lake/build/lib/lean/FormalRV/Examples/QParamPPM' | Out-Null
    & lake env lean -o '.lake/build/lib/lean/FormalRV/Examples/QParamPPM/ZZResourceCertificate.olean' `
        'FormalRV/Examples/QParamPPM/ZZResourceCertificate.lean'
    if ($LASTEXITCODE -ne 0) { throw 'ZZ resource certificate failed.' }
    & lake env lean 'FormalRV/Examples/QParamPPM/ZZPoolCertificate.lean'
    if ($LASTEXITCODE -ne 0) { throw 'ZZ physical-slot certificate failed.' }
} finally {
    $env:LEAN_NUM_THREADS = $zzPreviousThreads
    Pop-Location
}
