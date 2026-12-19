#requires -Version 7.3
[CmdletBinding()]
param([string]$ToolchainBin, [string]$ScratchRoot = $PSScriptRoot)

# Verify the pinned sources, then use an initially empty directory. No .olean
# files or build stamps are copied, and the original project is left untouched.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$oldPath = $env:PATH
$oldThreads = $env:LEAN_NUM_THREADS
$oldLeanPath = $env:LEAN_PATH
$clock = [Diagnostics.Stopwatch]::StartNew()
$staging = $null
$pushed = $false

function Invoke-VerifiedCommand {
    param([string]$Program, [string[]]$Arguments)
    Write-Output ("$Program " + ($Arguments -join ' '))
    $lines = & $Program @Arguments 2>&1
    $code = $LASTEXITCODE
    $lines | ForEach-Object { Write-Output "$_" }
    if ($code -ne 0) { throw "$Program exited with code $code" }
    if ($lines -match 'PANIC at |^warning: |^error: |^uncaught exception:') {
        throw "$Program emitted a diagnostic"
    }
}

try {
    if ($ToolchainBin) {
        $bin = (Resolve-Path -LiteralPath $ToolchainBin).ProviderPath
        $env:PATH = $bin + [IO.Path]::PathSeparator + $env:PATH
    }
    $env:LEAN_NUM_THREADS = '2'
    $env:LEAN_PATH = $null
    Write-Output ('Verification started ' + [DateTime]::UtcNow.ToString('O'))
    Write-Output "PowerShell $($PSVersionTable.PSVersion), LEAN_NUM_THREADS=$env:LEAN_NUM_THREADS"
    $tempRoot = (Resolve-Path -LiteralPath $ScratchRoot).ProviderPath
    $token = 'pr034v9-' + [Guid]::NewGuid().ToString('N')
    $scratch = Join-Path $tempRoot $token
    $staging = New-Item -ItemType Directory -Path $scratch
    New-Item -ItemType Directory -Path (Join-Path $scratch 'PR034V9') | Out-Null
    $files = @('lean-toolchain','lakefile.toml','lake-manifest.json','PR034V9.lean',
        'Audit.lean','Replay.lean','verify.ps1')
    $files += Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'PR034V9') -File -Filter '*.lean' |
        ForEach-Object { 'PR034V9/' + $_.Name }
    $expected = @{}
    foreach ($line in Get-Content -LiteralPath (Join-Path $PSScriptRoot 'SHA256SUMS')) {
        if ($line -cnotmatch '^([0-9a-f]{64})  (.+)$') { throw 'Malformed checksum record' }
        $expected.Add($Matches[2], $Matches[1])
    }
    if ($files.Count -ne $expected.Count) { throw 'Unexpected source count' }
    foreach ($name in $files) {
        $src = Join-Path $PSScriptRoot $name
        $dst = Join-Path $scratch $name
        Copy-Item -LiteralPath $src -Destination $dst
        if ((Get-FileHash -LiteralPath $dst -Algorithm SHA256).Hash -ne $expected[$name]) {
            throw "Source hash mismatch for $name"
        }
    }
    Write-Output "$($files.Count) file hashes match SHA256SUMS"
    Push-Location -LiteralPath $scratch
    $pushed = $true
    if (Test-Path -LiteralPath '.lake') { throw 'Build directory was not clean' }
    $proof = Get-ChildItem -Path 'PR034V9/*.lean','PR034V9.lean','Audit.lean' -File
    $suspect = $proof | Select-String '\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|opaque|implemented_by|extern|run_tac)\b'
    if ($suspect) { throw "Inspect proof source $suspect" }
    Write-Output "Scanned $($proof.Count) proof and audit files for placeholders and unchecked entry points."
    if ((Get-Content -Raw 'lean-toolchain').Trim() -ne 'leanprover/lean4:v4.24.0') {
        throw 'Incorrect toolchain pin'
    }
    if ((Get-Content -Raw 'lake-manifest.json' | ConvertFrom-Json).packages.Count -ne 0) {
        throw 'Unexpected package dependency'
    }
    Invoke-VerifiedCommand lean @('--version')
    Invoke-VerifiedCommand lake @('--version')
    if ((& lean --githash) -ne '797c613eb9b6d4ec95db23e3e00af9ac6657f24b') {
        throw 'Wrong Lean commit'
    }
    Invoke-VerifiedCommand lake @('--wfail','--no-cache','--rehash','build')
    Invoke-VerifiedCommand lake @('env','lean','--trust=0','-DwarningAsError=true','-o','.lake/build/lib/lean/Audit.olean','Audit.lean')
    Invoke-VerifiedCommand lake @('env','lean','--trust=0','-DwarningAsError=true','--run','Replay.lean')
    foreach ($name in $files) {
        if ((Get-FileHash -LiteralPath $name -Algorithm SHA256).Hash -ne $expected[$name]) {
            throw "Build changed $name"
        }
    }
    Write-Output ('Verified clean build, audit, replay and unchanged inputs in {0:N1} seconds.' -f $clock.Elapsed.TotalSeconds)
} finally {
    if ($pushed) { Pop-Location }
    $env:PATH = $oldPath
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:LEAN_PATH = $oldLeanPath
    if ($null -ne $staging) {
        $actual = (Resolve-Path -LiteralPath $staging.FullName).ProviderPath
        $intended = [IO.Path]::GetFullPath((Join-Path $tempRoot $token))
        if ($actual -ne $intended -or (Split-Path -Leaf $actual) -ne $token) {
            throw 'Unexpected staging path, leaving it untouched'
        }
        Remove-Item -LiteralPath $actual -Recurse -Force
    }
}
