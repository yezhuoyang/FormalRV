[CmdletBinding()]
param(
    # Optional manifest source paths, for example 'Pauli/90_Pauli.qppm'.
    [string[]]$Source = @(),
    [switch]$InventoryOnly
)

# Saved syntax fidelity only. This does not regenerate artifacts or certify resources.
$ErrorActionPreference = 'Stop'
$readerRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$manifestPath = Join-Path $readerRoot 'FormalRV/Examples/CORPUS_MANIFEST.tsv'
$registered = @(Import-Csv -Delimiter "`t" -LiteralPath $manifestPath | Where-Object {
    $_.expected -eq 'compile' -and $_.stage -in @('system', 'fixture')
})
if ($Source.Count -gt 0) {
    foreach ($requested in $Source) {
        if ($requested -cnotin $registered.source) {
            throw "Not a registered saved-system source: $requested"
        }
    }
    $registered = @($registered | Where-Object { $_.source -cin $Source })
}
$inventory = @($registered | ForEach-Object {
    $relative = [IO.Path]::ChangeExtension('FormalRV/Examples/' + $_.source, '.sysprog')
    $path = Join-Path $readerRoot $relative
    if (-not (Test-Path -LiteralPath $path -PathType Leaf)) {
        throw "Registered system artifact is missing: $relative"
    }
    [pscustomobject]@{ source = $_.source; path = $relative; bytes = (Get-Item -LiteralPath $path).Length }
} | Sort-Object bytes, path)
if ($InventoryOnly) {
    $inventory
    return
}

$readerScratchRoot = Join-Path $readerRoot 'compiler/_scratch/system-reader-review'
# Concurrent reviews must not overwrite another run's Lean input or attribute its verdict
# to a different source file. Each report remains attached to its own run's paths.
$readerScratch = Join-Path $readerScratchRoot ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Force -Path $readerScratch | Out-Null
$reportPath = Join-Path $readerScratch 'results.json'
$report = [ordered]@{
    scope = 'saved significant program text; not freshness or resource certification'
    manifestSha256 = (Get-FileHash -LiteralPath $manifestPath -Algorithm SHA256).Hash
    complete = $false
    selected = $inventory.Count
    results = @()
}
$report | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath $reportPath -Encoding utf8NoBOM
$previousReaderThreads = $env:LEAN_NUM_THREADS
Push-Location $readerRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    # The standalone command must not silently use a stale reader implementation.
    & lake build FormalRV.QParamSys.FromSys
    if ($LASTEXITCODE -ne 0) { throw 'Building the system reader failed' }
    # Loading Lean's dependencies dominates tiny examples. Batch small files once;
    # isolate the large files that motivated this pass's bounded-memory design.
    $groups = [Collections.Generic.List[object]]::new()
    $small = @($inventory | Where-Object { $_.bytes -le 16000000 })
    if ($small.Count -gt 0) { $groups.Add($small) }
    foreach ($entry in @($inventory | Where-Object { $_.bytes -gt 16000000 })) {
        $groups.Add(@($entry))
    }
    $index = 0
    foreach ($group in $groups) {
        $index++
        $hashes = @{}
        $inputPath = Join-Path $readerScratch ("reader-{0:D3}.lean" -f $index)
        $logPath = Join-Path $readerScratch ("reader-{0:D3}.log" -f $index)
        $commands = @('import FormalRV.QParamSys.FromSys')
        foreach ($entry in $group) {
            $hashes[$entry.path] = (Get-FileHash -LiteralPath (Join-Path $readerRoot $entry.path) -Algorithm SHA256).Hash
            $leanPath = $entry.path.Replace('\', '/').Replace('"', '\"')
            $commands += '#sys_roundtrip "{0}"' -f $leanPath
            Write-Host ("[batch {0}/{1}] Checking {2} ({3} bytes)" -f $index, $groups.Count, $entry.path, $entry.bytes)
        }
        $commands | Set-Content -LiteralPath $inputPath -Encoding utf8NoBOM
        $watch = [Diagnostics.Stopwatch]::StartNew()
        # A separate process releases each large AST and publishes each completed batch.
        & lake env lean -M8000 --tstack=131072 $inputPath *> $logPath
        $code = $LASTEXITCODE
        $watch.Stop()
        $batchAccepted = $code -eq 0
        foreach ($entry in $group) {
            $before = $hashes[$entry.path]
            $after = (Get-FileHash -LiteralPath (Join-Path $readerRoot $entry.path) -Algorithm SHA256).Hash
            $accepted = $code -eq 0 -and $before -ceq $after
            $batchAccepted = $batchAccepted -and $accepted
            $report.results += [ordered]@{
                source = $entry.source
                path = $entry.path
                bytes = $entry.bytes
                sha256 = $before
                unchangedDuringCheck = ($before -ceq $after)
                accepted = $accepted
                exitCode = $code
                batch = $index
                batchSeconds = [math]::Round($watch.Elapsed.TotalSeconds, 2)
                log = [IO.Path]::GetRelativePath($readerRoot, $logPath).Replace('\', '/')
            }
        }
        $report | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath $reportPath -Encoding utf8NoBOM
        Get-Content -LiteralPath $logPath
        if (-not $batchAccepted) { throw "System reader batch $index failed; see $reportPath" }
    }
    if ((Get-FileHash -LiteralPath $manifestPath -Algorithm SHA256).Hash -cne $report.manifestSha256) {
        throw 'The release manifest changed during the reader review'
    }
    $report.complete = $true
    $report | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath $reportPath -Encoding utf8NoBOM
    Write-Host ("All {0} selected saved-system reader checks passed. Report: {1}" -f $inventory.Count, $reportPath)
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $previousReaderThreads
}
