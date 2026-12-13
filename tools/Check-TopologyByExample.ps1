param([Parameter(Mandatory=$true)][string]$Root, [switch]$SourceOnly)
$ErrorActionPreference = 'Stop'
$icRoot = (Resolve-Path -LiteralPath $Root).Path
$icPin = '8250ebac0e4db4ca3422f12315ae3654041d5ff5'
$icLean = Join-Path $icRoot 'lean'
$icNames = [ordered]@{
  'Theorems/AlmostDisjointFamily' = @('IsAlmostDisjointFamily','IsMaximalAlmostDisjointFamily')
  'Theorems/MADSlicing' = @('exists_slicing')
  'Theorems/SplittingNumber' = @('IsSplitting','splittingNumber')
  'Spaces/PsiSpace' = @('PsiSpace','isOpen_iff','t2Space','isCompact_basic','isClopen_basic','isClosed_image_point')
  'Theorems/CompactHausdorffBatch13WatsonFleissner' = @('IsStationarySystem','DiamondForStationarySystemsAt')
  'Axioms/BinarySouslinTree' = @('BinarySouslinTree')
  'Forcing/Constructible/Condensation' = @('satisfies_axL_constructibleClass')
  'Forcing/Constructible/Axioms' = @('diamondStarIn_of_satisfies_axL','diamondIn_of_satisfies_axL')
  'Forcing/Constructible/DiamondStat' = @('diamondStatIn_of_satisfies_axL','satisfies_diamondStatSentence_of_satisfies_axL')
  'Forcing/Internal/SouslinTree' = @('diamondIn_implies_existsBinarySouslinTreeIn')
  'Axioms/Independence/BinarySouslinTree' = @('binarySouslinTreeIndependentOfZFC')
  'Axioms/Independence/DiamondStat' = @('satisfies_diamondStatSentence_univ_iff')
}
foreach ($icItem in $icNames.GetEnumerator()) {
  $icSource = Get-Content -Raw -Encoding utf8 -LiteralPath (Join-Path $icLean ("TopologyByExample/" + $icItem.Key + '.lean'))
  foreach ($icName in $icItem.Value) {
    if ($icSource -cnotmatch ('(?m)^(?:noncomputable )?(?:def|theorem|structure|inductive) ' + $icName + '\b')) {
      throw "Upstream declaration missing in $($icItem.Key) - $icName"
    }
  }
}
if ($SourceOnly) {
  Write-Output "Located declarations in $($icNames.Count) source modules. No Lean check requested."
  return
}
if ((git -C $icRoot rev-parse HEAD) -ne $icPin) { throw 'Unexpected topology-by-example revision' }
if (git -C $icRoot status --porcelain -- lean/TopologyByExample) { throw 'Modified upstream Lean sources' }
Push-Location -LiteralPath $icLean
try {
  $icModules = @('TopologyByExample.Axioms.Independence.DiamondStat',
                 'TopologyByExample.Axioms.Independence.BinarySouslinTree')
  & lake build @icModules
  if ($LASTEXITCODE -ne 0) { throw 'External dependency build failed' }
  $icConsumer = @"
import TopologyByExample.Axioms.Independence.DiamondStat
import TopologyByExample.Axioms.Independence.BinarySouslinTree
open TopologyByExample.Forcing

theorem icConstructible :
    DiamondStarIn constructibleClass.{0} ∧ DiamondIn constructibleClass.{0} ∧
    DiamondStatIn constructibleClass.{0} ∧ ExistsBinarySouslinTreeIn constructibleClass.{0} := by
  have h := satisfies_axL_constructibleClass.{0}
  have hd := diamondIn_of_satisfies_axL h
  exact ⟨diamondStarIn_of_satisfies_axL h, hd, diamondStatIn_of_satisfies_axL h,
    diamondIn_implies_existsBinarySouslinTreeIn hd⟩

#print axioms icConstructible
#print axioms TopologyByExample.Forcing.binarySouslinTreeIndependentOfZFC
#check TopologyByExample.Forcing.binarySouslinTreeIndependentOfZFC.model
#check TopologyByExample.Forcing.binarySouslinTreeIndependentOfZFC.model_not
"@
  $icConsumer | & lake env lean --stdin
  if ($LASTEXITCODE -ne 0) { throw 'External Lean check failed' }
} finally { Pop-Location }
