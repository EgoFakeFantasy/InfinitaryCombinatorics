import InfinitaryCombinatorics.InnerModel

/-! Public consumers of the optional inner-model bridge. -/

open Set Cardinal YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Constructible.Universe InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.TBE
open InfinitaryCombinatorics.TBE.PsiSpace.Stars
open PcfProject
universe u

example : Derives ZFC (implication (negated schSentence) innerMeasurable) :=
  sch_failure_derives

example (no : ¬ HasInnerMeasurable.{u}) (μ : Cardinal.{u}) (hm : μ.IsSingular) :
    pseudopower μ = Order.succ μ :=
  covering_ssh_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) covering_derives) μ hm

example (no : ¬ HasInnerMeasurable.{u}) :
    strictCov (Point (ℵ_ Ordinal.omega0.{u})) (ℵ_ Ordinal.omega0)
      (ℵ_ Ordinal.omega0) 2 = Order.succ (ℵ_ Ordinal.omega0) :=
  full_single_cover no isSingular_aleph_omega0

example (no : ¬ HasInnerMeasurable.{u}) (X : Type u) (κ : Cardinal.{u}) (hs : ℵ₀ ≤ κ)
    (lt : κ < #X) (high : κ < (#X).ord.cof) :
    Order.cof (FixedSets X κ) = #X := by
  exact (inclusion_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) inclusion_derives)
    X κ hs lt).trans (ite_eq_right high.not_ge)

example (h : ShelahStrong.{u}) :
    V.{u}.SatisfiesSentence covering ∧ V.{u}.SatisfiesSentence strictCovering ∧
      V.{u}.SatisfiesSentence inclusion ∧ V.{u}.SatisfiesSentence schSentence :=
  ⟨covering_ssh_iff.mpr h, strictCovering_ssh_iff.mpr h, inclusion_ssh_iff.mpr h,
    sch_native_iff.mpr h.sch⟩

example (no : ¬ HasInnerMeasurable.{u}) (I : Type u) (a : I → Cardinal.{u})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    SpectralSystem a a (fun j => {i | a i ≤ a j}) :=
  initial_systems_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) covering_derives) I a hr hp I a hr

example {I : Type u} {a : I → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (larger : #(range a) < #{τ // Possible a τ}) : HasInnerMeasurable.{u} :=
  innerMeasurable_of_pcf_counterexample hr hp larger.ne'

example : Derives noMeasurableTheory (implication bdSentence separatedSentence) :=
  bd_separation_derives

example : Derives ZFC (implication separatedSentence bdSentence) := separation_bd_derives

example (no : ¬ HasInnerMeasurable.{0}) {A : Set (Set ℕ)} (h : ADFamily A)
    (hc : ℵ₀ < (#A).ord.cof) : Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber :=
  (psi_stars no h hc).1

example (h : boundingNumber < dominatingNumber) : V.{0}.SatisfiesSentence bdSentence :=
  bd_native_iff.mpr h

example (no : ¬ HasInnerMeasurable.{0}) :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber :=
  tsaban_from_derivations no

example : Derives ZFC (implication inclusion powers) := inclusion_powers_derives

example (no : ¬ HasInnerMeasurable.{u}) {κ μ : Cardinal.{u}} (hm : ℵ₀ ≤ μ) (mk : μ < κ) :
    κ ^ μ = max (if κ.ord.cof ≤ μ then Order.succ κ else κ) (2 ^ μ) :=
  power_from_derivation no hm mk

example : Derives ZFC (implication Products.tails Products.pseudopowers) :=
  Products.tails_pp_derives

example : Derives ZFC (implication (negated Products.pseudopowers) innerMeasurable) :=
  Products.pp_failure_derives

example {μ ρ τ : Cardinal.{u}} (no : ¬ HasInnerMeasurable.{u})
    (hm : μ.IsSingular) (hr : ρ < μ) :
    Represented μ ρ τ ↔ μ.ord.cof ≤ ρ ∧ τ = Order.succ μ :=
  Products.exactLengths (FirstOrderSemantics.sound_l (nativeModels no) Products.pp_derives) hm hr

example (no : ¬ HasInnerMeasurable.{u}) {μ : Cardinal.{u}} {X : Type u}
    {a : X → Cardinal.{u}} {J : PcfProject.Ideal X}
    (hm : μ.IsSingular) (hi : #X < μ) (hr : ∀ i, (a i).IsRegular)
    (below : ∀ i, a i < μ) (proper : J.IsProper)
    (sees : ∀ ξ < μ, J.Eventually fun i => ξ < a i) :
    HasTrueCofinality (frame a J) (length (Order.succ μ)) :=
  Products.tcfOfSentence (FirstOrderSemantics.sound_l (nativeModels no) Products.tails_derives)
    hm hi hr below proper sees

example (h : ShelahStrong.{u}) :
    V.{u}.SatisfiesSentence Products.tails ∧ V.{u}.SatisfiesSentence Products.pseudopowers ∧
      V.{u}.SatisfiesSentence powers :=
  ⟨Products.tails_native_iff.mpr h, Products.pp_native_iff.mpr h,
    powers_of_inclusion (inclusion_ssh_iff.mpr h)⟩

#print axioms InfinitaryCombinatorics.DoddJensen.Products.pp_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Products.pp_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Products.tails_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.powers_derives
#print axioms InfinitaryCombinatorics.DoddJensen.powers_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.stars_from_derivation
#print axioms InfinitaryCombinatorics.DoddJensen.tsaban_from_derivations
#print axioms InfinitaryCombinatorics.DoddJensen.covering_derives
#print axioms InfinitaryCombinatorics.DoddJensen.strictCovering_derives
#print axioms InfinitaryCombinatorics.DoddJensen.inclusion_derives
#print axioms InfinitaryCombinatorics.DoddJensen.ssh
#print axioms InfinitaryCombinatorics.DoddJensen.stars_derives
#print axioms InfinitaryCombinatorics.DoddJensen.bd_separation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.innerMeasurable_of_pcf_counterexample

example : Derives ZFC (implication Products.pseudopowers Spectrum.spectra) :=
  Spectrum.pp_spectra_derives

example : Derives ZFC (implication Spectrum.spectra Products.pseudopowers) :=
  Spectrum.spectra_pp_derives

example : Derives ZFC (implication Products.pseudopowers Spectrum.generators) :=
  Spectrum.pp_generators_derives

example : Derives ZFC (implication Spectrum.generators Products.pseudopowers) :=
  Spectrum.generators_pp_derives

example : Derives ZFC (implication Products.pseudopowers Spectrum.systems) :=
  Spectrum.pp_systems_derives

example : Derives ZFC (implication Spectrum.systems Products.pseudopowers) :=
  Spectrum.systems_pp_derives

/-- The equivalence also applies in an arbitrary ZFC model. -/
example (M : Structure.{u}) (C : M.Models ZFC) :
    M.SatisfiesSentence Products.pseudopowers ↔ M.SatisfiesSentence Spectrum.systems :=
  ⟨(implication_iff _ _).mp (FirstOrderSemantics.sound_l C Spectrum.pp_systems_derives),
   (implication_iff _ _).mp (FirstOrderSemantics.sound_l C Spectrum.systems_pp_derives)⟩

/-- Read the two implications through the opposite native interfaces. -/
example : ShelahStrong.{u} ↔ V.{u}.SatisfiesSentence Spectrum.spectra := by
  have C := YesMetaZFC.Model.SmallGraph.sg_project_zfc.{u}
  constructor
  · intro h
    exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C Spectrum.pp_spectra_derives)
      (Products.pp_native_iff.mpr h)
  · intro h
    exact Products.pp_native_iff.mp ((implication_iff _ _).mp
      (FirstOrderSemantics.sound_l C Spectrum.spectra_pp_derives) h)

#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.ultraLength
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.scaleFromPP
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.pp_systems_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.systems_pp_derives

example : Derives ZFC (implication Products.tails Spectrum.spectra) :=
  Spectrum.tails_spectra_derives

example : Derives ZFC (implication Spectrum.spectra Spectrum.pcfConjecture) :=
  Spectrum.spectrum_size_derives

example : Derives ZFC (implication (negated Spectrum.pcfConjecture) innerMeasurable) :=
  Spectrum.pcf_failure_derives

example (no : ¬ HasInnerMeasurable.{u}) (X : Type u) (a : X → Cardinal.{u})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i) :
    #{τ // Possible a τ} = #(range a) :=
  Spectrum.pcf_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) Spectrum.pcf_derives) X a hr hp

example {X : Type u} {a : X → Cardinal.{u}} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #X < a i) (bad : #{ν // Possible a ν} ≠ #(range a)) :
    HasInnerMeasurable.{u} := Spectrum.measurableOfCounterexample hr hp bad

example (no : ¬ HasInnerMeasurable.{u}) {X : Type u} {a : X → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i) (σ τ : Cardinal.{u}) :
    CompletePossible a σ τ ↔
      τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ σ ≤ μ.ord.cof ∧ τ = Order.succ μ :=
  Spectrum.completeValues (FirstOrderSemantics.sound_l (nativeModels no) Spectrum.complete_derives)
    hr hp

example (no : ¬ HasInnerMeasurable.{u}) {X : Type u} {a : X → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    {Y : Type*} {b : Y → Cardinal.{u}} (hb : ∀ y, (b y).IsRegular) :
    SpectralSystem a b (fun y => {i | a i ≤ b y}) :=
  Spectrum.initialSystem
    (Spectrum.systems_pointwise_iff.mp
      (FirstOrderSemantics.sound_l (nativeModels no) Spectrum.systems_derives)) hr hp hb

example (no : ¬ HasInnerMeasurable.{u}) {μ θ σ : Cardinal.{u}} (hm : μ.IsSingular)
    (hs : 1 < σ) (le : σ ≤ μ.ord.cof) (lo : μ.ord.cof < θ) (ht : θ ≤ μ) :
    strictCov (Point μ) μ θ σ = ppGammaStrict μ θ σ ∧
      ppGammaStrict μ θ σ = Order.succ μ ∧ GammaRepresentable μ θ σ (Order.succ μ) :=
  Spectrum.covPP_from_derivation no hm hs le lo ht

example (ssh : ShelahStrong.{u}) :
    V.{u}.SatisfiesSentence Spectrum.generators ∧ V.{u}.SatisfiesSentence Spectrum.spectra ∧
      V.{u}.SatisfiesSentence Spectrum.completeSpectra ∧ V.{u}.SatisfiesSentence Spectrum.covPP :=
  ⟨Spectrum.generators_native_iff.mpr ssh, Spectrum.spectra_native_iff.mpr ssh,
    Spectrum.complete_native_iff.mpr ssh, Spectrum.covPP_native_iff.mpr ssh⟩

#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.pcf_failure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.pcf_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.generators_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.covPP_from_derivation
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.complete_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Spectrum.complete_derives

example : Derives ZFC Tables.factorization := Tables.factor_derives

example : Derives noMeasurableTheory Tables.belowDominating := Tables.small_derives

example : V.{0}.SatisfiesSentence Tables.factorization :=
  Tables.factor_native_iff.mpr fun X _ => table_cof X

example (no : ¬ HasInnerMeasurable.{0}) {X : Type} [Infinite X] (le : #X ≤ dominatingNumber) :
    Order.cof (Table X) = dominatingNumber :=
  Tables.table_below_from_derivation no le

example (no : ¬ HasInnerMeasurable.{0}) :
    V.{0}.SatisfiesSentence Tables.belowDominating :=
  Tables.small_native_iff.mpr fun _ _ h => table_cof_below_d (ssh no) h

example : Derives ZFC Tables.boundCof := Tables.boundCof_derives

example : Derives ZFC (implication Tables.tableProduct Tables.finiteGap) :=
  Tables.product_gap_derives

example : Derives noMeasurableTheory (implication Tables.finiteGap Tables.tableProduct) :=
  Tables.gap_product_derives

example : boundingNumber ≤ dominatingNumber.ord.cof :=
  Tables.boundCof_native_iff.mp (FirstOrderSemantics.sound_l YesMetaZFC.Model.SmallGraph.sg_project_zfc Tables.boundCof_derives)

example (no : ¬ HasInnerMeasurable.{0}) :
    (∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X) ↔
      ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber :=
  Tables.tsaban_3_2_from_derivations no

#print axioms InfinitaryCombinatorics.DoddJensen.Tables.boundCof_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.product_gap_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.gap_product_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.tsaban_3_2_from_derivations


#print axioms InfinitaryCombinatorics.DoddJensen.Tables.factor_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.factor_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.small_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Tables.small_native_iff

/-! Cofinalities, charts and the local obstruction at a singular cardinal. -/

example : Derives noMeasurableTheory coreBounds := coreBounds_derives
example : Derives ZFC (implication (negated coreSuccessors) innerMeasurable) :=
  coreSuccessors_failure_derives
example : Derives noMeasurableTheory successorCharts := successorCharts_derives
example : Derives ZFC powerAgreement := powerAgreement_derives
example : Derives ZFC comparisonCapture := comparisonCapture_derives
example : Derives noMeasurableTheory squareFailure := squareFailure_derives
example : Derives noMeasurableTheory (implication (inK singularSquares) singularSquares) :=
  singularSquares_transfer_derives

example (no : ¬ HasInnerMeasurable.{u}) {α : Ordinal.{u}}
    (reg : CofinalityInCore α α) (big : ℵ₁ < α.card) : α.cof = α.card :=
  core_regular_cof no reg big

example (no : ¬ HasInnerMeasurable.{u}) {κ : Cardinal.{u}}
    (sing : κ.IsSingular) (agree : SameSubsets κ) : JensenSquare κ :=
  agree.square no sing

example (no : ¬ HasInnerMeasurable.{u}) {κ : Cardinal.{u}}
    (sing : κ.IsSingular) (fail : ¬ JensenSquare κ) :
    SquareDrop κ (Order.succ κ).ord :=
  singularSquareDrop no κ sing fail

#print axioms InfinitaryCombinatorics.DoddJensen.coreBounds_derives
#print axioms InfinitaryCombinatorics.DoddJensen.coreSuccessors_failure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.core_regular_cof
#print axioms InfinitaryCombinatorics.DoddJensen.successorCharts_derives
#print axioms InfinitaryCombinatorics.DoddJensen.successorCharts_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.powerAgreement_derives
#print axioms InfinitaryCombinatorics.DoddJensen.powerAgreement_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.comparisonCapture_derives
#print axioms InfinitaryCombinatorics.DoddJensen.comparisonCapture_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.singularSquares_transfer_derives
#print axioms InfinitaryCombinatorics.DoddJensen.singularSquares_transfer
#print axioms InfinitaryCombinatorics.DoddJensen.SameSubsets.square
#print axioms InfinitaryCombinatorics.DoddJensen.squareFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.squareFailure_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.newSubset_of_failure

/-! Size correctness compares actual sets and the graph of each injection. -/

example : Derives ZFC sizeCriterion := sizeCriterion_derives
example : Derives noMeasurableTheory singularSizes := singularSizes_derives
example : Derives ZF Guessing.weakLists := Guessing.weakLists_derives
example : Derives noMeasurableTheory
    (implication (inK Guessing.singularWeakSquares) Guessing.singularCoreWeakSquares) :=
  Guessing.singularCoreWeakSquares_derives

example (no : ¬ HasInnerMeasurable.{u}) (internal : Guessing.CoreSingularWeakSquares.{u})
    {κ : Cardinal.{u}} (h : κ.IsSingular) : WeakSquare κ :=
  Guessing.singularWeakSquares_transfer no internal κ h

-- The ambient derivation has no core-square premise. Both statements use
-- the same closed formula as the transfer theorem above.
example : Derives noMeasurableTheory Guessing.singularWeakSquares :=
  Guessing.singularWeakSquares_derives

example : Derives ZFC (implication (negated Guessing.singularWeakSquares) innerMeasurable) :=
  Guessing.singularWeakSquares_lower_bound

example (no : ¬ HasInnerMeasurable.{u}) {κ : Cardinal.{u}}
    (h : κ.IsSingular) : WeakSquare κ :=
  Guessing.singular_weak_squares_of_no_inner_measurable no κ h

-- Exercise the native PCF interface with an arbitrary index order.
example {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}} {κ : Cardinal.{u}}
    (h : κ.IsSingular) (ha : Factors a κ) (F : TailScale a (PCF.Point (Order.succ κ)))
    (bad : BadScale F.seq) : HasInnerMeasurable.{u} :=
  Guessing.inner_measurable_of_singular_weak_square_failure h
    (F.bad_not_weakSquare ha h.aleph0_le bad)

#print axioms InfinitaryCombinatorics.DoddJensen.sizeCriterion_derives
#print axioms InfinitaryCombinatorics.DoddJensen.singularSizes_derives
#print axioms InfinitaryCombinatorics.DoddJensen.sizeCriterion_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.singularSizes_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.core_injection_of_small
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakLists_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakGraph_iff_image
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakAt_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.coreWeakAt_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.coreWeakAt_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakInCore_of_correct
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularCoreWeakSquares_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularWeakSquares_transfer_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inK_singularWeakSquares_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularCoreWeakSquares_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularWeakSquares_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularWeakSquares_transfer

section GuessingExamples
open InfinitaryCombinatorics.DoddJensen.Guessing InfinitaryCombinatorics.ShelahGuessing

example (ssh : PCF.ShelahStrong.{u}) {κ μ : Cardinal.{u}}
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : Pr μ κ :=
  above_of_ssh_from_derivation ssh κ μ hk hm hc

example (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)
    {χ : Cardinal.{u}} (hc : ℵ₁ ≤ χ) :
    ¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ :=
  ladder_equivalence_from_derivation gch hc

example : Derives ZFC (implication countableFormula CCC.forcesNotPr) :=
  CCC.countable_not_pr_preservation_derives

example {P : Type u} [Preorder P] (h : InfinitaryCombinatorics.Forcing.CCC P) :
    CCC.Preserves P :=
  CCC.ccc_preservation h

example (h : Derives ZFC inaccessibleFailure)
    (con : Consistent (SetTheory.Theory.insert failsWithMeeting ZFC)) :
    Consistent (SetTheory.Theory.insert hasInaccessible ZFC) :=
  failure_strength h (.inr con)

#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.global_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inclusion_above_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.countable_above_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.above_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.local_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inclusion_local_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.countable_local_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.regularLists_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.delayedMeeting_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.localFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.localFailure_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorLocal_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ladder_equivalence_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ladder_equivalence_from_derivation
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weak_with_meeting_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weak_of_late_from_derivation
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakDichotomy_of_levels_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.meetingDichotomy_of_weak_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.activeFailure_of_dichotomy_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ExactOn.uniform
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ListTraces.cut
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.prune
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ExactOn.prune
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ExactOn.weak
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singular_weak_from_charts
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularWeakSquares_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singularWeakSquares_lower_bound
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singular_weak_squares_of_no_inner_measurable
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inner_measurable_of_singular_weak_square_failure
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.trace_width_of_basis
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.AdjacentGrades.windowMap_of_embedding
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.power_regular
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.power_cover
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.zero
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.window
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.power_board
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.grade_down
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.grades
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerCopy.below
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerCopy.register
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.predicate
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.thin
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.adjacent
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PowerSite.exact
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.power_exact
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.exact_from_charts
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singular_board
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successor_lists
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorLists_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorLists_lower_bound
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorLists_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successor_lists_of_no_inner_measurable
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inner_measurable_of_not_successor_lists
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.generated_image
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinGraph.not_fill
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinGraph.down
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.bounded_small
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.small_expand
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinCopy.club
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinCopy.compare
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinGraph.comm
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinPair.control
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinGraph.collapse
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinCopy.fixed
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinCopy.segment
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.thin_table
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinPair.windowMap
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.thin_number_map
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.thin_pair
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ThinCopy.register
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.thin_traces
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.small_first_injections
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.thin_short
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.small_thin_step
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.simultaneous_threshold
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.FirstReaching.exact
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CatalogueAt.exact
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.exact_board
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.PulledRow.small
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ShortClub.preimage
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ExactOn.lists
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.active_lists
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.activeLists_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowFrame.minimal
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowFrame.zero
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.InverseCopy.unique
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Drawing.collapse
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Drawing.source
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.base_tracks
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ClubCollapse.register_program
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Guard.no_cover
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Guard.extend
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.compose
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.minimum
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.quantifier
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.returning
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.adjoin
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.control
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.no_program
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.lookup
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.regular
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Guard.draw_below
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.bounded_subset
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ProgramCase.early
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.TerminalAt.impossible
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.singular_w
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorW_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorPr_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorW_lower_bound
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorPr_lower_bound
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successorW_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successor_w_of_no_inner_measurable
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successor_pr_of_no_inner_measurable
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.successor_g_of_no_inner_measurable
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inner_measurable_of_not_successor_pr
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.finite_column
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.compress_column
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.countable_seeds
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.hull_size
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.countable_hull
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.pack_prefix
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.prefixes_cover
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.one_parameter
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.zero_input
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.first_grade
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.FirstReaching.no_flag
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.FirstReaching.no_grades
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.resistance_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.MovingSeeds.low_return
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.stable_tail
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.StableTail.trace
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.club_collapse
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.AdjacentGrades.store
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ClubCollapse.windowMap
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ClubCollapse.project
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ClubCollapse.below
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ClubCollapse.accept
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.least_uniform
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.traces
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowSite.short
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.gradeClubs_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowHull.limit
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.least_window
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.window_club
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowRow.trace
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowMap.trace
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.WindowMap.clubTrace
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.TraceCode.pull
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.trace_basis
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.trace_width
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.trace_board
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.traceFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.RegularCut.generated
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.FirstReaching.short
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.FirstReaching.regular_below
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.LastRegular.terminal
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.terminalFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.predicateLevels_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.boundedLevels_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weakDichotomy_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.meetingDichotomy_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inaccessibleFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.weak_failure_consistency
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.meeting_failure_consistency
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.activeFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.catalogueFailure_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.terminalComparison_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.Numbers.mouse_with
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ArchiveTable.root_table
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.LowerRows.register
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.earlyCatalogue_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.RootTable.late
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.catalogueFailure_of_weak_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.activeFailure_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.ActiveRegion.joint
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.inaccessibleFailure_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.InaccessibleAt.model
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.failure_strength
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.capture_small
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.RankSection.models
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.boundedStrong_native_iff
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.inclusion_preservation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.countable_preservation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.not_g_preservation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.local_not_pr_preservation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.countable_not_pr_preservation_derives
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.forces_not_pr_of_meeting
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.ccc_preservation
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.boolean_preservation
#print axioms InfinitaryCombinatorics.DoddJensen.Guessing.CCC.random_preservation

end GuessingExamples

section
open InfinitaryCombinatorics.DoddJensen.Guessing InfinitaryCombinatorics.ShelahGuessing

example : Derives ZFC (implication countableFormula smallContinuumLadders) :=
  countable_ladders_derives

example : Derives ZFC (implication (negated noHighLadders) innerMeasurable) :=
  high_ladders_lower_bound

example (ssh : PCF.ShelahStrong.{u}) {χ : Cardinal.{u}} (hc : ℵ₁ ≤ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) :
    ¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ :=
  ladders_of_ssh_from_derivation ssh χ hc small

example {χ : Cardinal.{u}} (hc : ℵ₁ < χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) (ad : StrongADLadders χ) :
    HasInnerMeasurable.{u} :=
  inner_measurable_of_ladders hc small ad

example : Derives ZFC Guessing.CCC.forcesLadderFailure :=
  Guessing.CCC.forces_ladder_failure_derives

-- One random forcing presentation for both failures at every relevant predecessor.
example {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] :
    ∃ a : Presents (InfinitaryCombinatorics.Forcing.Random.Poset μ)
        (ordinals.val (#(InfinitaryCombinatorics.Forcing.Random.Poset μ)).ord),
      ∀ χ : Cardinal.{0}, ℵ₁ ≤ χ → 2 ^ (ℵ₀ : Cardinal.{0}) < Order.succ χ →
        StrongADLadders χ → ∀ p, Guessing.CCC.ForcesBoth a p χ χ.ord.cof :=
  Guessing.CCC.ccc_ladder_obstructions (InfinitaryCombinatorics.Forcing.Random.ccc μ)

end

section
open InfinitaryCombinatorics.DoddJensen.Guessing InfinitaryCombinatorics.ShelahGuessing

example : Derives ZFC (implication countableFormula Guessing.CCC.forcesExclusions) :=
  Guessing.CCC.countable_exclusions_derives

example : Derives ZFC (implication inclusion Guessing.CCC.forcesExclusions) :=
  Guessing.CCC.inclusion_exclusions_derives

-- One presentation works for all conditions and all eligible predecessors.
example {P : Type u} [Preorder P] (ccc : InfinitaryCombinatorics.Forcing.CCC P)
    (cov : PCF.CountableCoverFormula.{u}) :
    ∃ a : Presents P (ordinals.val (#P).ord), ∀ p, ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ →
      ¬ Pr (Order.succ χ) ℵ₁ → Guessing.CCC.ForcesJoint a p χ χ.ord.cof := by
  obtain ⟨a,applyCov,_⟩ := Guessing.CCC.ccc_joint_preservation ccc
  exact ⟨a,applyCov cov⟩

example {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] :
    Guessing.CCC.JointPreservation (InfinitaryCombinatorics.Forcing.Random.Poset μ) :=
  Guessing.CCC.random_joint_preservation μ

end
