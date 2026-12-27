param(
  [Parameter(Mandatory=$true)]
  [string[]]$DependencyOleanPaths,
  [string]$OutputDirectory
)
# One Lean process at a time; no upstream recompilation or cache deletion.
# Run from the checkout containing lean-toolchain and Papers/.
$ErrorActionPreference = 'Stop'
$root = (Get-Location).Path
if (!(Test-Path -LiteralPath (Join-Path $root 'lean-toolchain'))) {
  throw 'Run from the pinned repository root.'
}
if (!(Test-Path -LiteralPath (Join-Path $root 'Papers\Formalizations'))) {
  throw 'Papers/Formalizations is missing.'
}
$toolchain = ([IO.File]::ReadAllText((Join-Path $root 'lean-toolchain'))).Trim()
if ($toolchain -ne 'leanprover/lean4:v4.37.1') {
  throw "Unexpected toolchain: $toolchain"
}
if (!$OutputDirectory) {
  $OutputDirectory = Join-Path $root (".lake\meeting-mad-verify-" + (Get-Date -Format 'yyyyMMdd-HHmmss'))
}
$OutputDirectory = [IO.Path]::GetFullPath($OutputDirectory)
if (Test-Path -LiteralPath $OutputDirectory) {
  throw 'Use a new output directory; this script does not overwrite existing caches.'
}
New-Item -ItemType Directory -Path $OutputDirectory | Out-Null
foreach ($p in $DependencyOleanPaths) {
  if (!(Test-Path -LiteralPath $p)) { throw "Missing dependency object path $p" }
}
$env:LEAN_PATH = (@($OutputDirectory) + $DependencyOleanPaths) -join [IO.Path]::PathSeparator
$env:LEAN_NUM_THREADS = '2'
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
$log = Join-Path $OutputDirectory 'strict-source-replay.txt'
$base = Join-Path $root 'Papers'
$namespace = Join-Path $base 'Formalizations'
$dirs = @(Get-ChildItem -LiteralPath $namespace -Directory | Where-Object Name -like 'MeetingMAD*')
$sources = @(Get-ChildItem -LiteralPath $namespace -File -Filter 'MeetingMAD*.lean')
foreach ($dir in $dirs) {
  $sources += @(Get-ChildItem -LiteralPath $dir.FullName -Recurse -File -Filter '*.lean')
}
$files = @{}
$deps = @{}
foreach ($src in $sources) {
  $rel = [IO.Path]::GetRelativePath($base, $src.FullName)
  $m = $rel.Substring(0, $rel.Length - 5).Replace('\', '.').Replace('/', '.')
  $files[$m] = $src.FullName
  $deps[$m] = @([IO.File]::ReadAllLines($src.FullName) | ForEach-Object {
    if ($_ -match '^import\s+(Formalizations\.MeetingMAD\S*)') {$Matches[1]}
  })
}
foreach ($m in $files.Keys) {
  foreach ($d in $deps[$m]) {
    if (!$files.ContainsKey($d)) { throw "Missing local dependency: $m -> $d" }
  }
}
$done = @{}
"Strict replay $toolchain, $($files.Count) sources, $(Get-Date -Format o)" | Set-Content -LiteralPath $log -Encoding utf8
while ($done.Count -lt $files.Count) {
  $ready = @($files.Keys | Sort-Object | Where-Object {
    !$done.ContainsKey($_) -and @($deps[$_] | Where-Object {!$done.ContainsKey($_)}).Count -eq 0
  })
  if (!$ready.Count) { throw 'Circular local source dependency.' }
  foreach ($m in $ready) {
    $dest = Join-Path $OutputDirectory ($m.Replace('.', [IO.Path]::DirectorySeparatorChar) + '.olean')
    $dir = Split-Path -Parent $dest
    New-Item -ItemType Directory -Path $dir -Force | Out-Null
    "[$($done.Count+1)/$($files.Count)] $m" | Tee-Object -FilePath $log -Append
    $result = & lean +$toolchain -j 1 --root Papers -o $dest $files[$m] 2>&1
    $status = $LASTEXITCODE
    $result | Out-File -LiteralPath $log -Append -Encoding utf8
    if ($status -ne 0) {
      $result | Write-Output
      throw "Strict Lean source replay failed at $m."
    }
    $done[$m]=$true
  }
}
$logText = [IO.File]::ReadAllText($log)
if ($logText -match '\bsorryAx\b') { throw 'A sorryAx dependency was printed.' }
$axioms = [regex]::Matches($logText, 'depends on axioms:\s*\[([^\]]*)\]')
foreach ($record in $axioms) {
  foreach ($a in ($record.Groups[1].Value -split ',')) {
    $name=$a.Trim()
    if ($name -and $name -notin @('propext','Classical.choice','Quot.sound')) {
      throw "Unexpected printed axiom: $name"
    }
  }
}
"ALL STRICT $($done.Count) sources; $($axioms.Count) standard-axiom audits" | Tee-Object -FilePath $log -Append
