[CmdletBinding()]
param([string]$BuildDirectory = '_build', [string]$OutputDirectory)

# Bounded D4 integration regression; CheckQecPlan.ps1 remains the only certificate driver.
$ErrorActionPreference = 'Stop'
$workflowRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..'))
if (-not $OutputDirectory) { $OutputDirectory = Join-Path $workflowRoot 'compiler/_scratch/qec-workflow' }
$workflowOutput = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputDirectory)
New-Item -ItemType Directory -Force -Path $workflowOutput | Out-Null
$workflowReport = Join-Path $workflowOutput 'results.json'
[IO.File]::WriteAllText($workflowReport, '{"status":"running","checks":[]}')
$workflowResults = [Collections.Generic.List[object]]::new()
$workflowDriver = Join-Path $PSScriptRoot 'CheckQecPlan.ps1'

function Invoke-WorkflowCase([string]$Name, [hashtable]$Options, [string]$RejectPattern = '') {
    $caseLog = Join-Path $workflowOutput "$Name.log"
    $caseArgs = @{
        BuildDirectory = $BuildDirectory
        Output = Join-Path $workflowOutput "$Name.lean"
    }
    foreach ($key in $Options.Keys) { $caseArgs[$key] = $Options[$key] }
    $caseFailed = $false
    try { & $workflowDriver @caseArgs *> $caseLog }
    catch { $caseFailed = $true; ($_ | Out-String) | Add-Content -LiteralPath $caseLog }
    $caseText = [IO.File]::ReadAllText($caseLog)
    if ($RejectPattern) {
        if (-not $caseFailed -or $caseText -notmatch $RejectPattern) {
            throw "Expected named rejection for $Name; inspect $caseLog"
        }
    } else {
        $caseMode = if ($Options.CheckResources -or $Options.ResourceMode -eq 'Instance') {
            'Instance'
        } else { 'Family' }
        if ($caseFailed -or $caseText -notmatch "Certificate mode: $caseMode;") {
            Get-Content -LiteralPath $caseLog -Tail 30
            throw "Expected $caseMode certificate for $Name; inspect $caseLog"
        }
    }
    $workflowResults.Add([pscustomobject]@{
        name = $Name; expected = $(if ($RejectPattern) { 'rejected' } else { 'accepted' })
        passed = $true; log = $caseLog
    })
    Write-Host "PASS $Name"
}

Push-Location $workflowRoot
try {
    $exactSource = 'compiler/test/fixtures/translation/ArtifactMeasurement.qppm'
    Invoke-WorkflowCase 'Exact' @{ Source = $exactSource }
    Invoke-WorkflowCase 'Renamed' @{ Source = 'FormalRV/Examples/GlobalCapacity/Renamed.qppm' }
    Invoke-WorkflowCase 'NormalizedLoops' @{ Source = 'compiler/test/fixtures/translation/NormalizationNested.qppm' }
    Invoke-WorkflowCase 'NestedDescendingCalls' @{ Source = 'compiler/test/fixtures/translation/NestedDescendingCallee.qppm' }
    Invoke-WorkflowCase 'Recursive' @{ Source = 'FormalRV/Examples/RecursionAdmission/Helper.qppm' }
    Invoke-WorkflowCase 'Tables' @{ Source = 'FormalRV/Examples/ResourceComposition/Table.qppm' }
    Invoke-WorkflowCase 'NonCSS' @{ Source = 'compiler/test/fixtures/translation/ArtifactGeneralCode.qppm' }
    Invoke-WorkflowCase 'InstanceNormalized' @{
        Source = 'compiler/test/fixtures/translation/NormalizationShadowed.qppm'
        CheckResources = $true; Parameters = @{ n = 3; qecLoop0 = 7 }
    }
    $exactQec = Join-Path $workflowOutput 'Exact.qec'
    $exactHash = (Get-FileHash -LiteralPath $exactQec).Hash
    Invoke-WorkflowCase 'ExistingQec' @{ Source = $exactSource; Qec = $exactQec }
    if ((Get-FileHash -LiteralPath $exactQec).Hash -ne $exactHash) {
        throw 'Existing QEC was overwritten'
    }
    Push-Location (Join-Path $workflowRoot 'compiler')
    try {
        $relativeOutput = Resolve-Path -LiteralPath $workflowOutput -Relative
        Invoke-WorkflowCase 'RelativePaths' @{
            Source = 'test/fixtures/translation/ArtifactMeasurement.qppm'
            Qec = (Resolve-Path -LiteralPath $exactQec -Relative)
            Output = (Join-Path $relativeOutput 'RelativePaths.lean')
        }
    } finally { Pop-Location }

    $originalText = [IO.File]::ReadAllText($exactQec)
    $mutations = @{
        WrongPreparation = $originalText.Replace('prepare |+>', 'prepare |0>')
        WrongCode = $originalText.Replace('Surface', 'WrongCode')
        WrongOperand = $originalText.Replace(' X[LogicData', ' Z[LogicData')
    }
    foreach ($name in @('WrongPreparation', 'WrongCode', 'WrongOperand')) {
        if ($mutations[$name] -ceq $originalText) { throw "Mutation did not change QEC: $name" }
        $mutationPath = Join-Path $workflowOutput "$name-input.qec"
        [IO.File]::WriteAllText($mutationPath, $mutations[$name])
        $mutationHash = (Get-FileHash -LiteralPath $mutationPath).Hash
        Invoke-WorkflowCase $name @{ Source = $exactSource; Qec = $mutationPath } 'workflow_target_fresh.*error:|error:[\s\S]*workflow_target_fresh'
        if ((Get-FileHash -LiteralPath $mutationPath).Hash -ne $mutationHash) {
            throw "Rejected QEC input was overwritten: $name"
        }
    }
    Invoke-WorkflowCase 'SourceMismatch' @{
        Source = 'compiler/test/fixtures/translation/ArtifactGeneralCode.qppm'; Qec = $exactQec
    } 'workflow_target_fresh.*error:|error:[\s\S]*workflow_target_fresh'
    Invoke-WorkflowCase 'FamilyInstanceValues' @{
        Source = $exactSource; Parameters = @{ n = 3 }
    } 'Family mode quantifies over environments'
    Invoke-WorkflowCase 'ExistingOutputAlias' @{
        Source = $exactSource; Qec = $exactQec; Output = (Join-Path $workflowOutput 'Exact.lean')
    } 'existing QEC input must differ'
    if ((Get-FileHash -LiteralPath $exactQec).Hash -ne $exactHash) {
        throw 'Alias rejection modified its input'
    }
    @{ status = 'passed'; checks = @($workflowResults.ToArray()) } | ConvertTo-Json -Depth 4 |
        Set-Content -LiteralPath $workflowReport -Encoding utf8
    Write-Output "QEC public workflow: $($workflowResults.Count) checks passed."
} catch {
    @{ status = 'failed'; checks = @($workflowResults.ToArray()); error = $_.ToString() } |
        ConvertTo-Json -Depth 4 | Set-Content -LiteralPath $workflowReport -Encoding utf8
    throw
} finally { Pop-Location }
