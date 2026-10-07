[CmdletBinding()]
param(
    [string]$BuildDirectory = '_build',
    [string]$OutputDirectory = 'compiler/_scratch/qec-release',
    [string[]]$Source = @()
)

# Fixed positive release matrix, using the public verifier without a weaker fallback.
# Native freshness/refusals, historical controls and system regressions are separate gates.
$ErrorActionPreference = 'Stop'
$releaseRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
$outputRoot = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputDirectory)
$runDirectory = Join-Path $outputRoot ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Force -Path $runDirectory | Out-Null
$manifestPath = Join-Path $releaseRoot 'FormalRV/Examples/CORPUS_MANIFEST.tsv'
$rows = @(Import-Csv -Delimiter "`t" -LiteralPath $manifestPath)
$positive = @($rows | Where-Object expected -eq 'compile')
if ($rows.Count -ne 51 -or $positive.Count -ne 36 -or
    @($rows | Where-Object expected -eq 'control').Count -ne 9 -or
    @($rows | Where-Object expected -eq 'refuse').Count -ne 6 -or
    @($positive | Where-Object stage -eq 'system').Count -ne 27) {
    throw 'The fixed D5 release inventory changed; review the manifest explicitly'
}
if ($Source.Count) {
    foreach ($requested in $Source) {
        if ($requested -cnotin $positive.source) { throw "Not a release positive: $requested" }
    }
    $positive = @($positive | Where-Object { $_.source -cin $Source })
}
$reportPath = Join-Path $runDirectory 'results.json'
$report = [ordered]@{
    status = 'running'
    scope = '36 positive native QPPM-to-QEC family resource certificates; no system theorem'
    manifestSha256 = (Get-FileHash -LiteralPath $manifestPath).Hash
    selected = $positive.Count
    required = 36
    startedUtc = [DateTime]::UtcNow.ToString('o')
    checks = @()
}
function Save-ReleaseReport {
    $report | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $reportPath -Encoding utf8NoBOM
}
Save-ReleaseReport
Write-Host "Release report: $reportPath"
$previousThreads = $env:LEAN_NUM_THREADS
Push-Location $releaseRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $index = 0
    foreach ($entry in $positive) {
        $index++
        $sourcePath = Join-Path $releaseRoot ('FormalRV/Examples/' + $entry.source)
        $stem = '{0:D2}-{1}' -f $index, ([IO.Path]::GetFileNameWithoutExtension($entry.source))
        $proofPath = Join-Path $runDirectory ($stem + '.lean')
        $logPath = Join-Path $runDirectory ($stem + '.log')
        $before = (Get-FileHash -LiteralPath $sourcePath).Hash
        $watch = [Diagnostics.Stopwatch]::StartNew()
        $failure = $null
        Write-Host "[$index/$($positive.Count)] Family certificate: $($entry.source)"
        try {
            & "$PSScriptRoot/CheckQecPlan.ps1" -Source $sourcePath -Output $proofPath `
                -BuildDirectory $BuildDirectory -ResourceMode Family *> $logPath
            if (-not $?) { throw 'Public certificate driver failed' }
        } catch {
            $failure = $_.ToString()
            Add-Content -LiteralPath $logPath -Value $failure
        }
        $watch.Stop()
        $unchanged = $before -ceq (Get-FileHash -LiteralPath $sourcePath).Hash
        $report.checks += [ordered]@{
            source = $entry.source
            stage = $entry.stage
            mode = 'Family'
            sourceSha256 = $before
            qecSha256 = $(if (Test-Path -LiteralPath ([IO.Path]::ChangeExtension($proofPath, '.qec'))) {
                (Get-FileHash -LiteralPath ([IO.Path]::ChangeExtension($proofPath, '.qec'))).Hash
            } else { $null })
            proofSha256 = $(if (Test-Path -LiteralPath $proofPath) {
                (Get-FileHash -LiteralPath $proofPath).Hash
            } else { $null })
            unchangedDuringCheck = $unchanged
            passed = ($null -eq $failure -and $unchanged)
            seconds = [math]::Round($watch.Elapsed.TotalSeconds, 2)
            proof = [IO.Path]::GetRelativePath($releaseRoot, $proofPath).Replace('\', '/')
            log = [IO.Path]::GetRelativePath($releaseRoot, $logPath).Replace('\', '/')
            failure = $failure
        }
        Save-ReleaseReport
        Write-Host ("  {0} ({1}s)" -f $(if ($report.checks[-1].passed) { 'PASS' } else { 'FAIL' }),
            $report.checks[-1].seconds)
    }
    if ((Get-FileHash -LiteralPath $manifestPath).Hash -cne $report.manifestSha256) {
        throw 'The manifest changed during certification'
    }
    $failed = @($report.checks | Where-Object { -not $_.passed })
    $report.status = if ($failed.Count) { 'failed' } else { 'passed' }
    $report.finishedUtc = [DateTime]::UtcNow.ToString('o')
    Save-ReleaseReport
    if ($failed.Count) {
        throw "$($failed.Count)/$($positive.Count) selected certificates failed; see $reportPath"
    }
    Write-Host "All $($positive.Count) selected family certificates passed. Report: $reportPath"
} catch {
    $report.status = 'failed'
    Save-ReleaseReport
    throw
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $previousThreads
}
