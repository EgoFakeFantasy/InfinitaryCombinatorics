param([string]$YesMetaPath)
$ErrorActionPreference = 'Stop'
$icPreviousLeanPath = $env:LEAN_PATH
if ($YesMetaPath) { $YesMetaPath = (Resolve-Path -LiteralPath $YesMetaPath).Path }
Push-Location -LiteralPath $PSScriptRoot
try {
  $icPin = '7c3c00a3e12d30cc6026a53c7613f764ed708cc8'
  $line = (Select-String -Path lakefile.toml -Pattern '^defaultTargets = ').Line
  $targets = @((ConvertFrom-Json ($line -replace '^defaultTargets = ', '')))
  $modules = @($targets | ForEach-Object { "$_.lean" })
  $expected = @('Audit.lean') + $modules
  $actual = @(Get-ChildItem -File -Filter '*.lean' | ForEach-Object { $_.Name })
  if (Compare-Object $expected $actual) { throw 'Jensen source coverage mismatch' }
  if ($YesMetaPath) {
    $icRoot = (Resolve-Path -LiteralPath $YesMetaPath).Path
    if ((git -C $icRoot rev-parse HEAD) -ne $icPin) { throw 'Unexpected YesMetaZFC revision' }
    if (git -C $icRoot status --porcelain -- YesMetaZFC) { throw 'Modified YesMetaZFC sources' }
    # Resolve direct imports against the pinned checkout, including modules
    # outside the CI cache's dependency closure.
    $icImports = @(Select-String -Path $expected -Pattern '^import (YesMetaZFC\.[A-Za-z0-9_.]+)' |
      ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
    if (-not $icImports.Count) { throw 'Missing Jensen imports' }
    Push-Location -LiteralPath $icRoot
    try {
      & lake build @icImports
      if ($LASTEXITCODE -ne 0) { throw 'Jensen dependency build failed' }
    } finally {
      Pop-Location
    }
    $icDependency = (Resolve-Path -LiteralPath (Join-Path $icRoot '.lake/build/lib/lean')).Path
    $icLocal = (New-Item -ItemType Directory -Force -Path '.lake/build/lib/lean').FullName
    $env:LEAN_PATH = $icDependency + [IO.Path]::PathSeparator + $icLocal
    # Lake resolves imports for a normal build. Direct Lean invocations
    # need that dependency order even when defaultTargets lists peers first.
    $icPending = [Collections.Generic.HashSet[string]]::new([string[]]$targets)
    $icActive = [Collections.Generic.HashSet[string]]::new()
    $icOrder = [Collections.Generic.List[string]]::new()
    function Add-JensenTarget([string]$name) {
      if (-not $icPending.Contains($name)) { return }
      if (-not $icActive.Add($name)) { throw "Cyclic Jensen import at $name" }
      $imports = Select-String -LiteralPath "$name.lean" -Pattern '^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.]+)'
      foreach ($hit in $imports) { Add-JensenTarget $hit.Matches[0].Groups[1].Value }
      [void]$icActive.Remove($name)
      [void]$icPending.Remove($name)
      $icOrder.Add($name)
    }
    foreach ($name in $targets) { Add-JensenTarget $name }
    foreach ($name in $icOrder) {
      & lean -o "$icLocal/$name.olean" "$name.lean"
      if ($LASTEXITCODE -ne 0) { throw "$name build failed" }
    }
    $icAudit = & lean Audit.lean 2>&1
  } else {
    & lake build @targets
    if ($LASTEXITCODE -ne 0) { throw 'Jensen build failed' }
    $icAudit = & lake env lean Audit.lean 2>&1
  }
  $icResult = $LASTEXITCODE
  $icAudit
  if ($icResult -ne 0 -or -not ($icAudit -match 'Checked 1376 Jensen theorems with standard axioms only') -or
      -not ($icAudit -match 'Audited [0-9]+ Jensen declarations including [0-9]+ theorem constants')) {
    throw 'Jensen audit failed'
  }
  $icFiles = $expected + @('lakefile.toml','lake-manifest.json','lean-toolchain','verify.ps1')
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
