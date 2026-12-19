$ErrorActionPreference = 'Stop'
$icOriginalLocation = Get-Location
try {
  Set-Location -LiteralPath $PSScriptRoot
  New-Item -ItemType Directory -Path 'verification' -Force | Out-Null
  # All four Lake roots must agree before the expensive build starts.
  $icToolchain = (Get-Content lean-toolchain -Raw).Trim()
  $icManifest = Get-Content lake-manifest.json -Raw | ConvertFrom-Json
  $icYesMeta = $icManifest.packages | Where-Object name -eq 'YesMetaZFC'
  $icMathlib = $icManifest.packages | Where-Object name -eq 'mathlib'
  if ($icToolchain -ne "leanprover/lean4:$($icMathlib.inputRev)") { throw 'Mathlib toolchain mismatch' }
  $icLockFiles = @()
  foreach ($icProject in @('.', 'Jensen', 'Forcing/CountableSupport', 'Principles/Suslin')) {
    $icLockFiles += @('lean-toolchain','lakefile.toml','lake-manifest.json') |
      ForEach-Object { if ($icProject -eq '.') { $_ } else { "$icProject/$_" } }
    $icLocked = Get-Content "$icProject/lake-manifest.json" -Raw | ConvertFrom-Json
    $icDependency = @($icLocked.packages | Where-Object name -eq 'YesMetaZFC')
    $icConfig = Get-Content "$icProject/lakefile.toml" -Raw
    if ((Get-Content "$icProject/lean-toolchain" -Raw).Trim() -ne $icToolchain -or
        $icDependency.Count -ne 1 -or $icDependency[0].rev -ne $icYesMeta.rev -or
        $icDependency[0].url -ne $icYesMeta.url -or
        -not $icConfig.Contains($icYesMeta.rev) -or -not $icConfig.Contains($icYesMeta.url)) {
      throw "Inconsistent toolchain or YesMetaZFC pin in $icProject"
    }
  }
  $icPaperRoot = 'Papers/'
  $icSnapshotRoot = $icPaperRoot + 'Formalizations/R0/Snapshot/'
  $icRoots = @('InfinitaryCombinatorics', 'Formalizations', $icPaperRoot)
  $icR0Check = $icPaperRoot + 'Formalizations/R0/CheckR0.lean'
  function Get-IcLibrarySources {
    Get-ChildItem -LiteralPath $icRoots -Filter '*.lean' -Recurse |
      ForEach-Object { $_.FullName.Substring($PSScriptRoot.Length + 1).Replace('\','/') } |
      Where-Object { $_ -ne $icR0Check }
  }
  $icLibraryFiles = @('InfinitaryCombinatorics.lean', 'Formalizations.lean') +
    @(Get-IcLibrarySources)
  $icFiles = $icLibraryFiles + @('Examples.lean','CheckBoolean.lean','CheckConstructible.lean',$icR0Check,'CheckFormalizations.lean','Audit.lean')
  $icForbidden = '\b(sorry|admit|sorryAx|native_decide|unsafe)\b|(?m)^\s*(axiom|constant)\s'
  foreach ($icFile in $icFiles) {
    $icText = Get-Content -LiteralPath $icFile -Raw -Encoding utf8
    if ($icText -match $icForbidden) { throw "Forbidden construct in $icFile" }
    if ($icText -match '(?m)[ \t]+$|^(<<<<<<<|=======|>>>>>>>)') {
      throw "Whitespace or merge marker in $icFile"
    }
  }
  # The three object-language projects are flat Lake roots. Include their
  # entry points and audits without descending into package caches.
  foreach ($icProject in @('Jensen', 'Forcing/CountableSupport', 'Principles/Suslin')) {
    $icFiles += @(Get-ChildItem -LiteralPath $icProject -File -Filter '*.lean' |
      ForEach-Object { "$icProject/$($_.Name)" })
  }
  $icFiles += $icLockFiles
  $icInitialHashes = @{}
  foreach ($icFile in $icFiles) {
    $icInitialHashes[$icFile] = (Get-FileHash -LiteralPath $icFile -Algorithm SHA256).Hash
  }
  # Fail when a new mathematical module is omitted from the umbrella import and audit.
  $icModules = @{}
  foreach ($icFile in $icLibraryFiles) {
    # Mirror Lake's two additional source roots without changing public import names.
    $icName = $icFile
    foreach ($icRoot in @($icSnapshotRoot, $icPaperRoot)) {
      if ($icFile.StartsWith($icRoot)) { $icName = $icFile.Substring($icRoot.Length); break }
    }
    $icName = $icName.Replace('/','.').Replace('.lean','')
    if ($icModules.ContainsKey($icName)) { throw "Duplicate Lean module: $icName" }
    $icModules[$icName] = $icFile
  }
  $icQueue = [Collections.Generic.Queue[string]]::new()
  $icSeen = [Collections.Generic.HashSet[string]]::new()
  $icQueue.Enqueue('InfinitaryCombinatorics')
  $icBaseChecked = $false
  while ($icQueue.Count -gt 0 -or -not $icBaseChecked) {
    if ($icQueue.Count -eq 0) {
      foreach ($icName in $icSeen) {
        if ($icName -match '^(Formalizations(\.|$)|R0$|R0\.(Main|TreeConstruction)$)') {
          throw "Base module imports paper code: $icName"
        }
      }
      $icBaseCount = $icSeen.Count
      $icBaseChecked = $true
      $icQueue.Enqueue('InfinitaryCombinatorics.Forcing.Boolean')
      $icQueue.Enqueue('InfinitaryCombinatorics.Constructible')
      $icQueue.Enqueue('Formalizations')
    }
    $icModule = $icQueue.Dequeue()
    if (-not $icSeen.Add($icModule)) { continue }
    $icText = Get-Content -LiteralPath $icModules[$icModule] -Raw
    foreach ($icMatch in [regex]::Matches($icText, '(?m)^import\s+([A-Za-z0-9_.]+)\s*$')) {
      $icImport = $icMatch.Groups[1].Value
      if ($icModules.ContainsKey($icImport)) { $icQueue.Enqueue($icImport) }
    }
  }
  foreach ($icModule in $icModules.Keys) {
    if (-not $icSeen.Contains($icModule)) { throw "Unaudited module: $icModule" }
  }
  $icSnapshot = Get-Content -LiteralPath 'docs/r0-source-hashes.json' -Raw | ConvertFrom-Json
  foreach ($icSource in $icSnapshot) {
    $icHash = (Get-FileHash -LiteralPath $icSource.path -Algorithm SHA256).Hash.ToLowerInvariant()
    # Reverse only the documented import and elaboration changes. The original
    # hashes remain independent of the current source hashes in the build report.
    if ($icSource.path -eq ($icSnapshotRoot + 'R0/Basic.lean') -or
        $icSource.path -eq 'Papers/Formalizations/R0/SnapshotMain.lean' -or
        $icSource.path -eq ($icSnapshotRoot + 'R0/SplittingNumber.lean')) {
      $icText = [Text.Encoding]::UTF8.GetString([IO.File]::ReadAllBytes((Resolve-Path $icSource.path)))
      $icText = $icText.Replace('import Mathlib.Basic.Denumerable', 'import Mathlib.Logic.Denumerable')
      $icText = $icText.Replace('show j \ s ⊆ i \ s from fun _ hx', 'fun _ hx')
      $icText = $icText.Replace("apply hsp.2.mono`n    exact fun _ hx => hx.2", 'exact hsp.2.mono (fun _ hx => hx.2)')
      $icHash = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($icText)))
    }
    if ($icHash -ne $icSource.sha256) { throw "Bundled R0 changed: $($icSource.path)" }
  }
  & lake build 2>&1 | Tee-Object -FilePath 'verification/build.log'
  if ($LASTEXITCODE -ne 0) { throw 'Library build failed' }
  foreach ($icPackage in @($icMathlib, $icYesMeta)) {
    $icPackageDir = Join-Path $icManifest.packagesDir $icPackage.name
    $icActual = git -C $icPackageDir rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $icActual -ne $icPackage.rev) {
      throw "Resolved revision mismatch for $($icPackage.name)"
    }
  }
  & lake env lean Examples.lean 2>&1 | Tee-Object -FilePath 'verification/examples.log'
  if ($LASTEXITCODE -ne 0) { throw 'Consumer examples failed' }
  if (-not (Select-String -LiteralPath 'verification/examples.log' -Pattern 'Base import isolation passed' -Quiet)) {
    throw 'Base import isolation check missing'
  }
  & lake env lean CheckBoolean.lean 2>&1 | Tee-Object -FilePath 'verification/boolean.log'
  if ($LASTEXITCODE -ne 0) { throw 'Boolean bridge examples failed' }
  & lake env lean CheckConstructible.lean 2>&1 | Tee-Object -FilePath 'verification/constructible.log'
  if ($LASTEXITCODE -ne 0) { throw 'Constructibility bridge examples failed' }
  & lake env lean $icR0Check 2>&1 | Tee-Object -FilePath 'verification/r0-statements.log'
  if ($LASTEXITCODE -ne 0) { throw 'Unfolded R0 statements failed' }
  & lake env lean CheckFormalizations.lean 2>&1 | Tee-Object -FilePath 'verification/formalizations-statements.log'
  if ($LASTEXITCODE -ne 0) { throw 'Formalization statement checks failed' }
  & lake env lean Audit.lean 2>&1 | Tee-Object -FilePath 'verification/axiom-audit.log'
  if ($LASTEXITCODE -ne 0) { throw 'Axiom audit failed' }
  $icAudit = Get-Content -LiteralPath 'verification/axiom-audit.log' -Raw
  if ($icAudit -notmatch 'Kernel audit passed: (\d+) declarations, (\d+) theorem constants') {
    throw 'Missing successful audit summary'
  }
  $icDeclarations = [int]$Matches[1]
  $icTheorems = [int]$Matches[2]
  $icManifest = Get-Content -LiteralPath 'lake-manifest.json' -Raw | ConvertFrom-Json
  foreach ($icFile in $icFiles) {
    if ((Get-FileHash -LiteralPath $icFile -Algorithm SHA256).Hash -ne $icInitialHashes[$icFile]) {
      throw "Source changed during verification; rerun: $icFile"
    }
  }
  $icFinalLibraryCount = 2 + @(Get-IcLibrarySources).Count
  if ($icFinalLibraryCount -ne $icLibraryFiles.Count) { throw 'Module set changed during verification' }
  $icReport = [ordered]@{
    checked_at_utc = [DateTime]::UtcNow.ToString('o')
    workflow_revision = $env:GITHUB_SHA
    lean_version = (& lean --version)
    lake_version = (& lake --version)
    yesmeta_revision = $icYesMeta.rev
    lean_toolchain = (Get-Content -LiteralPath 'lean-toolchain' -Raw).Trim()
    mathlib_revision = ($icManifest.packages | Where-Object name -eq 'mathlib').rev
    build = 'passed'
    consumer_examples = 'passed'
    boolean_examples = 'passed'
    constructible_examples = 'passed'
    unfolded_R0_statements = 'passed'
    formalization_statements = 'passed'
    axiom_audit = 'passed'
    declarations = $icDeclarations
    theorem_constants = $icTheorems
    library_modules = $icLibraryFiles.Count
    permitted_axioms = @('propext','Classical.choice','Quot.sound')
    forbidden_construct_scan = 'passed'
    whitespace_scan = 'passed'
    module_coverage = 'passed'
    base_import_isolation = 'passed'
    base_modules = $icBaseCount
    R0_snapshot_hashes = 'verified after reversing documented compatibility edits'
    source_hashes = @($icFiles | Sort-Object | ForEach-Object {
      @{path=$_; sha256=(Get-FileHash -LiteralPath $_ -Algorithm SHA256).Hash.ToLowerInvariant()}
    })
  }
  $icReport | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath 'verification/manifest.json' -Encoding utf8
  Write-Output "Verified $icDeclarations declarations, $icTheorems theorem constants."
} finally {
  Set-Location -LiteralPath $icOriginalLocation
}
