param(
  [string]$DependencyRoot = '',
  [string]$LeanExe = 'lean',
  [string]$OutputDir = ''
)
$ErrorActionPreference = 'Stop'
$original = Get-Location
$originalLeanPath = $env:LEAN_PATH
try {
  $root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
  Set-Location -LiteralPath $root
  if (-not $DependencyRoot) { $DependencyRoot = Join-Path $root '.lake/packages' }
  $DependencyRoot = (Resolve-Path -LiteralPath $DependencyRoot).Path
  if (-not $OutputDir) {
    $OutputDir = Join-Path $root ('.lake/pullback-cold-' + [Guid]::NewGuid().ToString('N'))
  }
  $OutputDir = [IO.Path]::GetFullPath($OutputDir)
  if (Test-Path -LiteralPath $OutputDir) {
    throw 'Specify a fresh output directory; no previously compiled project objects are reused.'
  }
  $manifest = Get-Content -LiteralPath (Join-Path $root 'lake-manifest.json') -Raw | ConvertFrom-Json
  $paths = @($OutputDir)
  $pins = @()
  foreach ($pkg in $manifest.packages | Where-Object type -eq 'git') {
    $pkgPath = Join-Path $DependencyRoot $pkg.name
    if (-not (Test-Path -LiteralPath $pkgPath)) { throw "Missing dependency $($pkg.name)" }
    $rev = (& git -C $pkgPath rev-parse HEAD).Trim()
    if ($LASTEXITCODE -ne 0 -or $rev -ne $pkg.rev) {
      throw "Dependency revision mismatch: $($pkg.name)"
    }
    $pins += [ordered]@{name=$pkg.name;rev=$rev}
    $lib = Join-Path $pkgPath '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $lib) { $paths += $lib }
  }
  $version = (& $LeanExe --version).Trim()
  if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.1,') { throw 'Wrong Lean version' }
  $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
  New-Item -ItemType Directory -Force -Path (Join-Path $OutputDir 'Formalizations/PullbackSpectrumMAD') | Out-Null
  $logs = Join-Path $OutputDir 'logs'
  New-Item -ItemType Directory -Force -Path $logs | Out-Null
  $modules = @(
    'Foundations','Distinguished','Transversals','RowGeometry','RowCompletion',
    'HeightGeometry','HeightCompletion','InnerFamilies','TransitionGeometry','InnerData',
    'Horizontal','OuterGeometry','OuterMaps','OuterData','Profiles','Index','Support',
    'IndexCompression','IndexTable','IndexGlobal','SupportIteration','IndexADS',
    'CardinalBridge','Theorems','Separated','External','Boundaries','Endpoints','Checks'
  ) | ForEach-Object { "Formalizations/PullbackSpectrumMAD/$_" }
  $modules += 'Formalizations/PullbackSpectrumMAD'
  $files = @()
  foreach ($module in $modules) {
    $src = "Papers/$module.lean"
    $dest = Join-Path $OutputDir "$module.olean"
    $log = Join-Path $logs (($module -replace '/', '_') + '.log')
    Write-Output "BUILD $module"
    & $LeanExe --root=Papers -o $dest $src *> $log
    if ($LASTEXITCODE -ne 0) {
      Get-Content -LiteralPath $log
      throw "Lean failed at $module"
    }
    $files += [ordered]@{source=$src;sha256=(Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant()}
  }
  $audit = Join-Path $logs 'Formalizations_PullbackSpectrumMAD_Checks.log'
  $auditText = Get-Content -LiteralPath $audit -Raw
  if ($auditText -notmatch 'Pullback spectrum kernel audit passed:') {
    throw 'Missing kernel audit pass marker'
  }
  $result = [ordered]@{lean=$version;pins=$pins;sourceFiles=$files;moduleCount=$modules.Count;audit='passed'}
  $result | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath (Join-Path $OutputDir 'manifest.json') -Encoding UTF8
  Write-Output "COMPLETE $($modules.Count)"
  Write-Output $OutputDir
} finally {
  $env:LEAN_PATH = $originalLeanPath
  Set-Location -LiteralPath $original
}
