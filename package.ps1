param([string]$OutputPath = (Join-Path (Split-Path $PSScriptRoot -Parent) 'infinitary-combinatorics-v0.5.0.zip'))
$ErrorActionPreference = 'Stop'
$icReport = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'verification/manifest.json') -Raw | ConvertFrom-Json
foreach ($icGate in @('build','consumer_examples','boolean_examples','constructible_examples','inner_model_examples','unfolded_R0_statements','formalization_statements','axiom_audit','module_coverage','base_import_isolation','historic_imports','documentation_links','R0_frozen_replay','forbidden_construct_scan','whitespace_scan')) {
  if ($icReport.$icGate -ne 'passed') { throw "Missing verification: $icGate" }
}
$icChecked = [Collections.Generic.HashSet[string]]::new()
foreach ($icSource in $icReport.source_hashes) {
  [void]$icChecked.Add($icSource.path)
  $icHash = (Get-FileHash -LiteralPath (Join-Path $PSScriptRoot $icSource.path) -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($icHash -ne $icSource.sha256) { throw "Source changed since verification: $($icSource.path)" }
}
foreach ($icSource in (Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'InfinitaryCombinatorics'),(Join-Path $PSScriptRoot 'Papers'),(Join-Path $PSScriptRoot 'Formalizations'),(Join-Path $PSScriptRoot 'Checks') -Filter '*.lean' -Recurse)) {
  $icRelative = $icSource.FullName.Substring($PSScriptRoot.Length + 1).Replace('\','/')
  if (-not $icChecked.Contains($icRelative)) { throw "New unaudited module: $icRelative" }
}
$icPaths = @($icReport.source_hashes.path) + @(
  'LICENSE','NOTICE','README.md','README.en.md','docs/SquareCichon.md','AGENTS.md','.gitignore','.gitattributes','lean-toolchain','lakefile.toml','lake-manifest.json',
  'verify.sh','verify.ps1','package.ps1','verification/README.md','verification/manifest.json','verification/build.log',
  'verification/examples.log','verification/r0-statements.log','verification/axiom-audit.log',
  'verification/architecture.log','verification/compatibility.log','verification/r0-frozen.log','verification/boolean.log','verification/constructible.log','verification/inner-model.log',
  'verification/formalizations-statements.log','verification/fimad-release.json',
  'docs/Principles.md','docs/Filters.md','docs/Invariants.md','docs/Partition.md','docs/Atlas-LICENSE','docs/MAD.md','docs/PCF.md','docs/PCF.en.md','docs/PCF-LICENSE','docs/PROVENANCE.md','docs/ROADMAP.md','docs/SEMANTIC_REVIEW.md','docs/r0-source-hashes.json')
$icPaths += @('Papers/Formalizations/CHBracket/README.md',
  'Papers/Formalizations/CHBracket/Manuscript/bracket-en.tex','Papers/Formalizations/CHBracket/Manuscript/bracket-en.pdf',
  'Papers/Formalizations/CHBracket/Manuscript/bracket-zh.tex','Papers/Formalizations/CHBracket/Manuscript/bracket-zh.pdf',
  'Formalizations/README.md','Papers/Formalizations/R0/README.md','Formalizations/A1/README.md',
  'Formalizations/A2/README.md','Papers/Formalizations/FIMAD/README.md','Papers/Formalizations/FIMAD/MODEL_INTERFACE.md',
  'Papers/Formalizations/R0/PAPER_COVERAGE.md','Formalizations/A2/PAPER_COVERAGE.md','Formalizations/A2/SOURCE_REVIEW.md','Formalizations/A2/input-source-hashes.json')
$icPaths += @('docs/ARCHITECTURE.md','docs/Trees.md','docs/BooleanBridge.md','docs/InvariantForcing.md',
  'Papers/Research/Sh805/README.md','Forcing/CountableSupport/README.md','Principles/Suslin/README.md',
  'Forcing/CountableSupport/verify.sh','Principles/Suslin/verify.sh','.github/workflows/lean.yml')
$icPaths += @('Papers/README.md',
  'Papers/Formalizations/UniversalNull/README.md',
  'Papers/Formalizations/UniversalNull/GOAL_AND_GAPS.md',
  'Papers/Formalizations/UniversalNull/MATHLIB_SEPARATION.md',
  'Papers/Formalizations/UniversalNull/SPECTRUM.md',
  'Papers/Formalizations/UniversalNull/PRODUCT.md',
  'Papers/Formalizations/UniversalNull/Manuscript/separation-en.tex',
  'Papers/Formalizations/UniversalNull/Manuscript/separation-zh.tex',
  'Papers/Formalizations/UniversalNull/Manuscript/separation-en.pdf',
  'Papers/Formalizations/UniversalNull/Manuscript/separation-zh.pdf',
  'Papers/Formalizations/FIMAD/Manuscript/README.md',
  'Papers/Formalizations/FIMAD/Manuscript/main.tex',
  'Papers/Formalizations/FIMAD/Manuscript/FI_MAD_independence.pdf')
$icJensen = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Jensen/verification.json') -Raw | ConvertFrom-Json
$icJensenSources = @(Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'Jensen') -File -Filter '*.lean' |
  ForEach-Object { $_.Name })
$icJensenSources += @('lakefile.toml','lake-manifest.json','lean-toolchain','verify.ps1')
if (Compare-Object @($icJensenSources | Sort-Object) @($icJensen.files.path | Sort-Object)) {
  throw 'Missing or stale Jensen verification inventory (rerun Jensen/verify.ps1)'
}
foreach ($icFile in $icJensenSources) {
  $icExpected = @($icJensen.files | Where-Object { $_.path -eq $icFile })
  if ($icExpected.Count -ne 1 -or (Get-FileHash -LiteralPath (Join-Path $PSScriptRoot "Jensen/$icFile")).Hash -ne $icExpected[0].sha256) {
    throw "Missing or stale Jensen verification for $icFile"
  }
  $icPaths += "Jensen/$icFile"
}
$icPaths += @('Jensen/README.md','Jensen/verification.json','Formalizations/Classics/README.md',
  'Formalizations/Roitman/README.md',
  'docs/TopologyByExample.md','tools/Check-TopologyByExample.ps1')
$icPaths = @($icPaths | Sort-Object -Unique)
Add-Type -AssemblyName System.IO.Compression
Add-Type -AssemblyName System.IO.Compression.FileSystem
$icStream = [IO.File]::Open($OutputPath, [IO.FileMode]::Create)
$icZip = [IO.Compression.ZipArchive]::new($icStream, [IO.Compression.ZipArchiveMode]::Create)
try {
  foreach ($icRelative in $icPaths) {
    [IO.Compression.ZipFileExtensions]::CreateEntryFromFile($icZip,
      (Join-Path $PSScriptRoot $icRelative), 'infinitary-combinatorics/' + $icRelative) | Out-Null
  }
} finally {
  $icZip.Dispose()
  $icStream.Dispose()
}
$icReadback = [IO.Compression.ZipFile]::OpenRead($OutputPath)
try {
  if ($icReadback.Entries.Count -ne $icPaths.Count) { throw 'Archive entry count mismatch' }
  foreach ($icRelative in $icPaths) {
    $icEntry = $icReadback.GetEntry('infinitary-combinatorics/' + $icRelative)
    if ($null -eq $icEntry) { throw "Missing archive entry: $icRelative" }
    $icEntryStream = $icEntry.Open()
    $icHasher = [Security.Cryptography.SHA256]::Create()
    try {
      $icArchivedHash = [BitConverter]::ToString($icHasher.ComputeHash($icEntryStream)).Replace('-','')
      $icSourceHash = (Get-FileHash -LiteralPath (Join-Path $PSScriptRoot $icRelative) -Algorithm SHA256).Hash
      if ($icArchivedHash -ne $icSourceHash) { throw "Archive hash mismatch: $icRelative" }
    } finally { $icEntryStream.Dispose(); $icHasher.Dispose() }
  }
} finally { $icReadback.Dispose() }
$icArchiveHash = (Get-FileHash -LiteralPath $OutputPath -Algorithm SHA256).Hash.ToLowerInvariant()
"$icArchiveHash  $([IO.Path]::GetFileName($OutputPath))" | Set-Content -LiteralPath ($OutputPath + '.sha256') -Encoding utf8
Write-Output "Packaged and checked $($icPaths.Count) files: $OutputPath"
