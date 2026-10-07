param(
    [Parameter(Mandatory = $true)][string]$Source,
    [string]$Output,
    [string]$BuildDirectory = '_build',
    [ValidateSet('Family', 'Instance')][string]$ResourceMode = 'Family',
    [string]$Qec,
    [switch]$CheckResources,
    [hashtable]$Parameters = @{},
    [hashtable]$Tables = @{},
    [ValidateRange(1, 100000)][int]$SyntaxBudget = 1000,
    [ValidateRange(1, 100000)][int]$CallFuel = 100
)
$ErrorActionPreference = 'Stop'
if ($CheckResources) {
    if ($PSBoundParameters.ContainsKey('ResourceMode') -and $ResourceMode -ne 'Instance') {
        throw '-CheckResources is the legacy alias for -ResourceMode Instance'
    }
    $ResourceMode = 'Instance'
}
$CheckResources = $ResourceMode -eq 'Instance'
if ($ResourceMode -eq 'Family' -and ($Parameters.Count -or $Tables.Count -or
    $PSBoundParameters.ContainsKey('SyntaxBudget') -or $PSBoundParameters.ContainsKey('CallFuel'))) {
    throw 'Family mode quantifies over environments and budgets; use Instance mode for explicit values'
}
$projectRoot = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
$sourcePath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Source)
if (-not (Test-Path -LiteralPath $sourcePath -PathType Leaf)) {
    throw "Source file not found: $sourcePath"
}
if (-not $Output) {
    $Output = Join-Path $projectRoot ('compiler/_scratch/checked-plans/' +
        [IO.Path]::GetFileNameWithoutExtension($sourcePath) + '.lean')
}
$proofPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Output)
if ([IO.Path]::GetExtension($proofPath) -ne '.lean') { throw 'Output must end in .lean' }
$qecPath = [IO.Path]::ChangeExtension($proofPath, '.qec')
if ($sourcePath -eq $proofPath -or $sourcePath -eq $qecPath) {
    throw 'Output must not overwrite the source'
}
$checkedQecPath = $qecPath
if ($Qec) {
    $checkedQecPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Qec)
    if (-not (Test-Path -LiteralPath $checkedQecPath -PathType Leaf)) {
        throw "QEC file not found: $checkedQecPath"
    }
    if ($checkedQecPath -eq $qecPath -or $checkedQecPath -eq $proofPath -or
        $checkedQecPath -eq $sourcePath) {
        throw 'The existing QEC input must differ from the source and generated output paths'
    }
}
function ConvertTo-LeanPath([string]$path) {
    if ($path -match '[\x00-\x1f]') { throw 'Artifact paths must not contain control characters' }
    return '"' + $path.Replace('\', '/').Replace('"', '\"') + '"'
}
New-Item -ItemType Directory -Force -Path (Split-Path -Parent $proofPath) | Out-Null
Push-Location (Join-Path $projectRoot 'compiler')
$exportMutex = $null
$exportLockHeld = $false
try {
    # Concurrent release batches share one native build directory. Serialize its
    # build/export phase; the independent Lean certificates can still run together.
    $buildPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($BuildDirectory)
    $lockKey = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData(
        [Text.Encoding]::UTF8.GetBytes($buildPath.ToLowerInvariant())))
    $exportMutex = [Threading.Mutex]::new($false, "FormalRV.QecExport.$lockKey")
    try { $exportLockHeld = $exportMutex.WaitOne() }
    catch [Threading.AbandonedMutexException] { $exportLockHeld = $true }
    # Shared data and chunked text keep large corpus proofs within the same kernel gate.
    & dune build --build-dir $BuildDirectory bin/export_plan.exe
    if ($LASTEXITCODE -ne 0) { throw 'Native plan exporter build failed' }
    $exporterPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath(
        (Join-Path $BuildDirectory 'default/bin/export_plan.exe'))
    & $exporterPath $sourcePath $proofPath FormalRV.CheckedNativeArtifact --compact
    if ($LASTEXITCODE -ne 0) { throw 'Native plan export failed' }
} finally {
    if ($exportLockHeld) { $exportMutex.ReleaseMutex() }
    if ($exportMutex) { $exportMutex.Dispose() }
    Pop-Location
}
if ($Qec -and (Get-FileHash -LiteralPath $checkedQecPath).Hash -ne
    (Get-FileHash -LiteralPath $qecPath).Hash) {
    # Rejection-only optimization. Matching hashes never replace the Lean text-identity proof.
    throw 'workflow_target_fresh preflight error: supplied QEC differs from freshly generated QEC; no certificate issued'
}
$originalProof = [IO.File]::ReadAllText($proofPath)
$loopScopedSource = $originalProof -cmatch '(?m)^theorem scoped_artifact_checked : FormalRV\.Compile\.NativeScopedArtifact\.NormalizedDataCertificate\r?$'
$scopedSource = $loopScopedSource -or ($originalProof -cmatch '(?m)^theorem scoped_artifact_checked : FormalRV\.Compile\.NativeScopedArtifact\.DataCertificate\r?$')
$resourceSource = if ($scopedSource) { 'normalizedSource' } else { 'source' }
$artifactType = if ($scopedSource) { 'NativeScopedArtifact' } else { 'NativeResourceAudit' }
$artifactCertificate = if ($loopScopedSource) { 'NormalizedArtifactCertificate' } else { 'ArtifactCertificate' }
$artifactSources = if ($scopedSource) { 'source normalizedSource' } else { 'source' }
$admissionCase = if ($loopScopedSource) { 'normalized' } elseif ($scopedSource) { 'renamed' } else { 'exact' }
$sourceLiteral = ConvertTo-LeanPath $sourcePath
$qecLiteral = ConvertTo-LeanPath $checkedQecPath
$localProof = @"

namespace FormalRV.CheckedNativeArtifact
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
artifact_proof_text_def workflowSource from $sourceLiteral
artifact_line_text_def workflowTarget from $qecLiteral
theorem workflow_source_fresh : workflowSource = actualSource := by rfl
theorem workflow_target_fresh : workflowTarget = actualTarget := by rfl
#verify_clean workflow_source_fresh
#verify_clean workflow_target_fresh
theorem local_contracts_checked : FormalRV.Compile.NativeLocalContracts.Contract
    source $resourceSource target plans := data_files_checked.local_contracts
#verify_clean local_contracts_checked
end FormalRV.CheckedNativeArtifact
"@
$originalProof = "import FormalRV.Compile.NativeLocalContracts`n" + $originalProof + $localProof
[IO.File]::WriteAllText($proofPath, $originalProof)
if ($ResourceMode -eq 'Family') {
    $familyProof = @"

namespace FormalRV.CheckedNativeArtifact
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
theorem family_admission : FormalRV.Compile.NativeFamilyArtifact.Admission
    workflowSource workflowTarget source $resourceSource target plans := by
  rw [workflow_source_fresh, workflow_target_fresh]
  exact .$admissionCase data_files_checked
theorem resource_family_checked :
    (FormalRV.Compile.NativeFamilyArtifact.certify family_admission).isSome = true := by
  decide +kernel
noncomputable def family_files_checked : FormalRV.Compile.NativeFamilyArtifact.Certificate
    workflowSource workflowTarget source $resourceSource target plans :=
  (FormalRV.Compile.NativeFamilyArtifact.certify family_admission).get resource_family_checked
#verify_clean family_admission
#verify_clean resource_family_checked
#verify_clean family_files_checked
#verify_clean FormalRV.Compile.NativeFamilyArtifact.Certificate.source_association
#verify_clean FormalRV.Compile.NativeFamilyArtifact.Certificate.local_contracts
#verify_clean FormalRV.Compile.NativeFamilyArtifact.Certificate.selected_code
#verify_clean FormalRV.Compile.NativeFamilyArtifact.Certificate.resources
#verify_clean FormalRV.Compile.NativeFamilyArtifact.Certificate.physical_storage
end FormalRV.CheckedNativeArtifact
"@
    [IO.File]::WriteAllText($proofPath,
        "import FormalRV.Compile.NativeFamilyArtifact`n" + $originalProof + $familyProof)
}
if ($CheckResources) {
    # Explicit parameter instances only; never silently fill a missing scalar with zero.
    function ConvertTo-LeanNatural($value) {
        $digits = [string]$value
        if ($digits -cnotmatch '^(0|[1-9][0-9]*)$') {
            throw "Resource parameters and table entries must be natural numbers: $digits"
        }
        return $digits
    }
    function ConvertTo-LeanName([string]$name) {
        if ($name -cnotmatch '^[A-Za-z_][A-Za-z0-9_]*$') {
            throw "Invalid resource parameter or table name: $name"
        }
        return '"' + $name + '"'
    }
    $scalarEntries = @($Parameters.Keys | Sort-Object | ForEach-Object {
        '(' + (ConvertTo-LeanName $_) + ', ' + (ConvertTo-LeanNatural $Parameters[$_]) + ')'
    }) -join ', '
    $tableEntries = @($Tables.Keys | Sort-Object | ForEach-Object {
        $entries = @($Tables[$_] | ForEach-Object { ConvertTo-LeanNatural $_ }) -join ', '
        '(' + (ConvertTo-LeanName $_) + ', (fun i => (([' + $entries +
            '] : List Nat)[i]?).getD 0))'
    }) -join ', '
    # Resource admission is proved below; compact data need not have runtime code.
    $resourceProof = @"

namespace FormalRV.CheckedNativeArtifact
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
def resourceEnvironment : FormalRV.Compile.TranslationValidation.Environment :=
  { vars := [$scalarEntries], arrays := [$tableEntries] }
theorem resource_instance_checked :
    (FormalRV.Compile.NativeResourceAudit.certify $resourceSource target resourceEnvironment
      $SyntaxBudget $CallFuel).isOk = true := by
  decide +kernel
noncomputable def resource_files_checked : FormalRV.Compile.$artifactType.$artifactCertificate
    workflowSource workflowTarget $artifactSources target plans resourceEnvironment $SyntaxBudget $CallFuel := by
  rw [workflow_source_fresh, workflow_target_fresh]
  exact ⟨data_files_checked, FormalRV.Compile.NativeResourceAudit.ofAccepted resource_instance_checked⟩
theorem physical_qubits_checked :
    FormalRV.Compile.DynamicFileScope.checkBands
      (FormalRV.Compile.QecPhysicalCapacity.reservedQubits resource_files_checked.allocation)
      (FormalRV.Compile.QecPhysicalCapacity.physicalBands resource_files_checked.allocation) = true :=
  FormalRV.Compile.QecPhysicalCapacity.physical_checked _
#verify_clean resource_instance_checked
#verify_clean resource_files_checked
#verify_clean physical_qubits_checked
#verify_clean FormalRV.Compile.NativeResourceAudit.Certificate.checked
end FormalRV.CheckedNativeArtifact
"@
    [IO.File]::WriteAllText($proofPath,
        "import FormalRV.Compile.QecPhysicalCapacity`n" + $originalProof + $resourceProof)
}
Push-Location $projectRoot
try {
    # Always run the proof directly: Lake cannot track arbitrary external file reads.
    $checkerModule = if ($scopedSource) { 'FormalRV.Compile.NativePlan.NativeScopedArtifact' }
        elseif ($CheckResources) { 'FormalRV.Compile.NativePlan.QecPhysicalCapacity' }
        else { 'FormalRV.Compile.NativePlan.NativePlanArtifact' }
    $checkerModules = @($checkerModule, 'FormalRV.Compile.NativePlan.NativeLocalContracts')
    if ($scopedSource) {
        $checkerModules += 'FormalRV.Compile.Artifact.ArtifactSourceText', 'FormalRV.Compile.Artifact.ArtifactRenderChunks',
            'FormalRV.Compile.Artifact.ArtifactData'
    }
    if ($CheckResources -and $scopedSource) {
        $checkerModules += 'FormalRV.Compile.NativePlan.QecPhysicalCapacity'
    }
    if ($ResourceMode -eq 'Family') {
        $checkerModules = @('FormalRV.Compile.NativePlan.NativeFamilyArtifact')
    }
    & lake --quiet build @checkerModules
    if ($LASTEXITCODE -ne 0) { throw 'Artifact checker build failed' }
    # Real corpus certificates contain long constructor/equality chains even when
    # their export is shared. Match the bounded stack used by the artifact readers.
    & lake env lean -M 8000 --tstack=131072 $proofPath
    if ($LASTEXITCODE -ne 0) { throw "$ResourceMode certificate rejected: source/code/QEC association, freshness, protocol or resource gate failed; inspect the named Lean error above" }
} finally { Pop-Location }
Write-Output "Checked selected code, extraction bands, recursive admission, global capacity bindings, typed data width, native plan and current source/QEC files: $proofPath"
Write-Output "Certificate mode: $ResourceMode; checked QEC: $checkedQecPath"
Write-Output 'Extraction widths use distinct final parent addresses for every parameter environment.'
Write-Output 'Local measurement, preparation, rotation, frame and extraction contracts are derived from these same accepted artifacts.'
if ($CheckResources) {
    Write-Output 'Also certified all four QEC allocation spaces for the supplied parameter/table instance, including retained calls, loops and guarded bodies.'
    Write-Output 'The derived QEC physical bound includes packed data blocks, full encoded-ancilla blocks and the explicit ordinary physical workspace.'
    Write-Output 'It excludes additional implementation-private service workspace, idle maintenance and timing; it is not a peak-live-qubit claim or universal parameter-family admission.'
    Write-Output 'The certificate records the exact environment. Finite tables are zero outside their supplied entries.'
} else {
    Write-Output 'family_files_checked joins the original source, selected signed code, actual QEC and automatic resource certificate.'
    Write-Output 'Certificate.resources and Certificate.physical_storage hold for every scalar/table environment and every certified execution, at arbitrary budgets.'
    Write-Output 'Reported QEC headers bound four allocation spaces and disjoint packed-data, encoded-ancilla and physical-helper storage.'
    Write-Output 'This is translation validation, not compiler/expander completeness, optimal live storage, private service workspace or timing.'
}
