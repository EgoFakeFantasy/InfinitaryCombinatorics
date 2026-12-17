param([string]$YesMetaPath)
$ErrorActionPreference = 'Stop'
$icPreviousLeanPath = $env:LEAN_PATH
if ($YesMetaPath) { $YesMetaPath = (Resolve-Path -LiteralPath $YesMetaPath).Path }
Push-Location -LiteralPath $PSScriptRoot
try {
  $icPin = 'cce4b9748698ad67a1250d1e823a7f2bcf89574d'
  if ($YesMetaPath) {
    $icRoot = (Resolve-Path -LiteralPath $YesMetaPath).Path
    if ((git -C $icRoot rev-parse HEAD) -ne $icPin) { throw 'Unexpected YesMetaZFC revision' }
    if (git -C $icRoot status --porcelain -- YesMetaZFC) { throw 'Modified YesMetaZFC sources' }
    $icDependency = (Resolve-Path -LiteralPath (Join-Path $icRoot '.lake/build/lib/lean')).Path
    $icLocal = (New-Item -ItemType Directory -Force -Path '.lake/build/lib/lean').FullName
    $env:LEAN_PATH = $icDependency + [IO.Path]::PathSeparator + $icLocal
    & lean -o .lake/build/lib/lean/Jensen.olean Jensen.lean
    if ($LASTEXITCODE -ne 0) { throw 'Jensen build failed' }
    & lean -o .lake/build/lib/lean/Thinning.olean Thinning.lean
    if ($LASTEXITCODE -ne 0) { throw 'Thinning build failed' }
    & lean -o .lake/build/lib/lean/Transitions.olean Transitions.lean
    if ($LASTEXITCODE -ne 0) { throw 'Transitions build failed' }
    & lean -o .lake/build/lib/lean/System.olean System.lean
    if ($LASTEXITCODE -ne 0) { throw 'System build failed' }
    & lean -o .lake/build/lib/lean/CollapseLevels.olean CollapseLevels.lean
    if ($LASTEXITCODE -ne 0) { throw 'CollapseLevels build failed' }
    & lean -o .lake/build/lib/lean/Width.olean Width.lean
    if ($LASTEXITCODE -ne 0) { throw 'Width build failed' }
    $icAudit = & lean Audit.lean 2>&1
  } else {
    & lake build Jensen Thinning Transitions System CollapseLevels Width
    if ($LASTEXITCODE -ne 0) { throw 'Jensen build failed' }
    $icAudit = & lake env lean Audit.lean 2>&1
  }
  $icResult = $LASTEXITCODE
  $icAudit
  if ($icResult -ne 0 -or -not ($icAudit -match 'Checked 112 Jensen theorems with standard axioms only')) {
    throw 'Jensen audit failed'
  }
  $icFiles = @('Audit.lean','Jensen.lean','Thinning.lean','Transitions.lean','System.lean','CollapseLevels.lean','Width.lean','lakefile.toml','lake-manifest.json','lean-toolchain','verify.ps1')
  [ordered]@{
    revision = $icPin
    checked_at_utc = [DateTime]::UtcNow.ToString('o')
    files = @($icFiles | ForEach-Object { [ordered]@{ path = $_; sha256 = (Get-FileHash -LiteralPath $_).Hash } })
    report = @($icAudit | ForEach-Object { $_.ToString() })
  } | ConvertTo-Json -Depth 4 | Set-Content -Encoding utf8 -LiteralPath verification.json
} finally {
  $env:LEAN_PATH = $icPreviousLeanPath
  Pop-Location
}
