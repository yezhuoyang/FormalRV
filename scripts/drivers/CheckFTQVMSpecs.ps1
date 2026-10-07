[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
$ftqvmRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$ftqvmPreviousThreads = $env:LEAN_NUM_THREADS

function Invoke-FTQVMLean {
    param([string[]]$LeanArguments)
    & lake @LeanArguments
    if ($LASTEXITCODE -ne 0) {
        throw "FTQVM specification check failed: lake $($LeanArguments -join ' ')"
    }
}

Push-Location $ftqvmRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    Invoke-FTQVMLean -LeanArguments @('build', 'FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec')
    $ftqvmOutput = '.lake/build/lib/lean/FormalRV/Examples/FTQVM'
    New-Item -ItemType Directory -Force $ftqvmOutput | Out-Null
    # Fresh elaboration is required: lake's ordinary module cache does not track sysprog inputs.
    foreach ($ftqvmModule in @('MachineSpec', 'GadgetSpec', 'ProgramSpec')) {
        Invoke-FTQVMLean -LeanArguments @('env', 'lean', '-o', "$ftqvmOutput/$ftqvmModule.olean",
            "FormalRV/Examples/FTQVM/$ftqvmModule.lean")
    }
} finally {
    $env:LEAN_NUM_THREADS = $ftqvmPreviousThreads
    Pop-Location
}
