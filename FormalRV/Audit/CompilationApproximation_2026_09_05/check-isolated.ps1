param([string]$Source, [string]$Output, [switch]$Run, [string[]]$Tail)
$env:LEAN_NUM_THREADS = '2'
$env:LEAN_PATH = 'C:\Users\yezhu\.codex\scratch\FormalRV-rotation-proof-20260905\lib\lean;' + $env:LEAN_PATH
if ($Run) {
  & lean --run $Source @Tail
} elseif ($Output) {
  & lean $Source -o $Output
} else {
  & lean $Source
}
exit $LASTEXITCODE
