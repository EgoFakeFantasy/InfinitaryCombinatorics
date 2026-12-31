import InfinitaryCombinatorics
import Formalizations.UniversalNull

/-! 逐项检查零测集分离论文的对象语句、名字与语义。 -/

open Set Cardinal R0

namespace InfinitaryCombinatorics.Formalizations.UniversalNull

section
open MeasureTheory MeasurableSpace Filter

-- The key space in the manuscript, with category on the base.
example : CountablyGenerated (ℕ × (ℕ → Bool)) := inferInstance
example {X G : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (T : G → X → X) (h : ∀ g, Continuous (T g)) (o : ∀ g, IsOpenMap (T g))
    (ν : Measure (ℕ × (ℕ → Bool))) [IsProbabilityMeasure ν]
    {E : Set (X × (ℕ × (ℕ → Bool)))} (he : MeasurableSet E) :
    (∀ g, ∀ᶠ x in residual X, Prod.mk (T g x) ⁻¹' E =ᵐ[ν] Prod.mk x ⁻¹' E) ↔
    ∃ B, MeasurableSet[(FixedSections.fixed (residual X) T).prod inferInstance] B ∧
      ∀ᶠ x in residual X, Prod.mk x ⁻¹' B =ᵐ[ν] Prod.mk x ⁻¹' E :=
  FixedSections.fixed_fibres ν (residual X) T
    (fun g => tendsto_residual_of_isOpenMap (h g) (o g)) he
end

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean

example : Derives ZFC reduction := derives_reduction
example : Derives ZFC hullLaw := derives_hullLaw
example : Derives ZFC Laws.allProbabilities := Laws.derives_allProbabilities
example : Derives ZFC Laws.borelIsomorphism := Laws.derives_borelIsomorphism
example : Derives ZFC Samples.representation := Samples.derives_representation
example : Derives ZFC Samples.denseProbability := Samples.derives_denseProbability
example : Derives ZFC Prefix.emptyInput := Prefix.derives_emptyInput
example : Derives ZFC endgameStep := derives_endgameStep
example : Derives ZFC RandomInput.exhaustiveProbability := RandomInput.derives_exhaustiveProbability
example : Derives ZFC RandomInput.fairProbability := RandomInput.derives_fairProbability
example : Derives ZFC finalTestStep := derives_finalTestStep
example : Derives ZFC Forest.finiteFixed := Forest.derives_finiteFixed
example : Derives ZFC Prefix.finiteSample := Prefix.derives_finiteSample
example : Derives ZFC Samples.Disintegration.disintegrate := Samples.Disintegration.derives_disintegrate
example : Derives ZFC Samples.commonFamily := Samples.derives_commonFamily
example : Derives ZFC Forest.injectiveSampler := Forest.derives_injectiveSampler
example : Derives ZFC Prefix.laterTest := Prefix.derives_laterTest
example : Derives ZFC Prefix.lanes := Prefix.derives_lanes
example : Derives ZFC RandomInput.localBounds := RandomInput.derives_localBounds
example : Derives ZFC Prefix.forestDiagonal := Prefix.derives_forestDiagonal
example : Derives ZFC Samples.Pricing.liftProbability := Samples.Pricing.derives_liftProbability
example : Derives ZFC measureEndgameStep := derives_measureEndgameStep
example : Derives ZFC Compression.extension := Compression.derives_extension
example : Derives ZFC Samples.Average.integration := Samples.Average.derives_integration
example : Derives ZFC Samples.Pricing.quotientExtension := Samples.Pricing.derives_quotientExtension
example : Derives ZFC RandomInput.randomSquare := RandomInput.derives_randomSquare
example : Derives ZFC Preparation.cohenCut := Preparation.derives_cohenCut
example : Derives ZFC Preparation.cohenSymmetric := Preparation.derives_cohenSymmetric
example : Derives ZFC Preparation.randomFast := Preparation.derives_randomFast
example : Derives ZFC Preparation.relativePrices := Preparation.derives_relativePrices
example : Derives ZFC Preparation.mountedCompression := Preparation.derives_mountedCompression
example : Derives ZFC Preparation.forestFixed := Preparation.derives_forestFixed
example : Derives ZFC Preparation.forestInstallation := Preparation.derives_forestInstallation
example : Derives ZFC Preparation.sharedForwardTruth := Preparation.derives_sharedForwardTruth
example : Derives ZFC Preparation.sharedRandomTruth := Preparation.derives_sharedRandomTruth
example : Derives ZFC Preparation.averageLift := Preparation.derives_averageLift
example : Derives ZFC Preparation.mixedLift := Preparation.derives_mixedLift
example : Derives ZFC Preparation.doubleLift := Preparation.derives_doubleLift
example : Derives ZFC Preparation.sampledTower := Preparation.derives_sampledTower
example : Derives ZFC Preparation.compatiblePrices := Preparation.derives_compatiblePrices
example : Derives ZFC Preparation.liftComparison := Preparation.derives_liftComparison
example : Derives ZFC Preparation.futureSwap := Preparation.derives_futureSwap
example : Derives ZFC Preparation.randomLift := Preparation.derives_randomLift
example : Derives ZFC Preparation.cellQuotients := Preparation.derives_cellQuotients
example : Derives ZFC Preparation.readingLimit := Preparation.derives_readingLimit
example : Derives ZFC Preparation.reverseOverPrefix := Preparation.derives_reverseOverPrefix
example : Derives ZFC Preparation.ambientSize := Preparation.derives_ambientSize
example : Derives ZFC Preparation.smallRoom := Preparation.derives_smallRoom
example : Derives ZFC Preparation.ambientProduct := Preparation.derives_ambientProduct
example : Derives ZFC Preparation.ambientRandom := Preparation.derives_ambientRandom
example : Derives ZFC Preparation.ambientCohen := Preparation.derives_ambientCohen
example : Derives ZFC Preparation.ambientPaths := Preparation.derives_ambientPaths
example : Derives ZFC Preparation.pathReduction := Preparation.derives_pathReduction
example : Derives ZFC Preparation.diagramOrigin := Preparation.derives_diagramOrigin
example : Derives ZFC Preparation.cohenAppend := Preparation.derives_cohenAppend
example : Derives ZFC Preparation.truncation := Preparation.derives_truncation
example : Derives ZFC Preparation.pairReduction := Preparation.derives_pairReduction
example : Derives ZFC Preparation.printExtensions := Preparation.derives_printExtensions
example : Derives ZFC Preparation.diagramClosure := Preparation.derives_diagramClosure
example : Derives ZFC Preparation.changeUniqueness := Preparation.derives_changeUniqueness
example : Derives ZFC Preparation.maskSeparation := Preparation.derives_maskSeparation
example : Derives ZFC Preparation.sectionSqueeze := Preparation.derives_sectionSqueeze
example : Derives ZFC Preparation.naturalIntegrals := Preparation.derives_naturalIntegrals
example : Derives ZFC Preparation.sectionFubini := Preparation.derives_sectionFubini
example : Derives ZFC Preparation.sectionIteration := Preparation.derives_sectionIteration
example : Derives ZFC Preparation.boundedTower := Preparation.derives_boundedTower
example : Derives ZFC Preparation.inputPrices := Preparation.derives_inputPrices
example : Derives ZFC Preparation.tableCoverage := Preparation.derives_tableCoverage
example : Derives ZFC Preparation.tablePositivity := Preparation.derives_tablePositivity
example : Derives ZFC Preparation.tableChange := Preparation.derives_tableChange
example : Derives ZFC Preparation.tableRadonNikodym := Preparation.derives_tableRadonNikodym
example : Derives ZFC Preparation.finiteContinuity := Preparation.derives_finiteContinuity
example : Derives ZFC Preparation.finiteLocal := Preparation.derives_finiteLocal
example : Derives ZFC Preparation.finitePacking := Preparation.derives_finitePacking
example : Derives ZFC Preparation.keyProduct := Preparation.derives_keyProduct
example : Derives ZFC Preparation.keyStep := Preparation.derives_keyStep
example : Derives ZFC Preparation.keyContinuity := Preparation.derives_keyContinuity
example : Derives ZFC Preparation.compressionFixed := Preparation.derives_compressionFixed
example : Derives ZFC Preparation.diagonalStage := Preparation.derives_diagonalStage
example : Derives ZFC Preparation.spatialInputs := Preparation.derives_spatialInputs
example : Derives ZFC Preparation.fibreDescent := Preparation.derives_fibreDescent
example : Derives ZFC Preparation.compressionIdle := Preparation.derives_compressionIdle
example : Derives ZFC Preparation.compressionDiagonal := Preparation.derives_compressionDiagonal
example : Derives ZFC Preparation.localDensity := Preparation.derives_localDensity
example : Derives ZFC Preparation.forestCompression := Preparation.derives_forestCompression
example : Derives ZFC Preparation.compressionProduct := Preparation.derives_compressionProduct
example : Derives ZFC Preparation.compressionLimit := Preparation.derives_compressionLimit
example : Derives ZFC Preparation.gridAvoid := Preparation.derives_gridAvoid
example : Derives ZFC Preparation.randomFubini := Preparation.derives_randomFubini
example : Derives ZFC Preparation.coordinateAvoid := Preparation.derives_coordinateAvoid
example : Derives ZFC Preparation.sharedProjection := Preparation.derives_sharedProjection
example : Derives ZFC Preparation.maskedIntegrals := Preparation.derives_maskedIntegrals
example : Derives ZFC Preparation.randomPersistence := Preparation.derives_randomPersistence
example : Derives ZFC Preparation.randomConditioning := Preparation.derives_randomConditioning
example : Derives ZFC Preparation.weakDisintegration := Preparation.derives_weakDisintegration
example : Derives ZFC Preparation.jointDisintegration := Preparation.derives_jointDisintegration
example : Derives ZFC Preparation.fixedProduct := Preparation.derives_fixedProduct
example : Derives ZFC Preparation.finiteRectangles := Preparation.derives_finiteRectangles
example : Derives ZFC Preparation.tiledProduct := Preparation.derives_tiledProduct
example : Derives ZFC Preparation.orbitProduct := Preparation.derives_orbitProduct
example : Derives ZFC Preparation.weakExtension := Preparation.derives_weakExtension
example : Derives ZFC Preparation.guidedCharge := Preparation.derives_guidedCharge
example : Derives ZFC Preparation.productCharge := Preparation.derives_productCharge
example : Derives ZFC Preparation.averageState := Preparation.derives_averageState
example : Derives ZFC Preparation.samplerPrices := Preparation.derives_samplerPrices
example : Derives ZFC Preparation.bothCharges := Preparation.derives_bothCharges
example : Derives ZFC Preparation.limitActions := Preparation.derives_limitActions
example : Derives ZFC Preparation.cardinalLimits := Preparation.derives_cardinalLimits
example : Derives ZFC Preparation.booleanLimits := Preparation.derives_booleanLimits
example : Derives ZFC Preparation.directLimits := Preparation.derives_directLimits
example : Derives ZFC Preparation.productPaths := Preparation.derives_productPaths
example : Derives ZFC Preparation.inputPaths := Preparation.derives_inputPaths
example : Derives ZFC Preparation.fixedRandomRule := Preparation.derives_fixedRandomRule
example : Derives ZFC Preparation.stableRandomRule := Preparation.derives_stableRandomRule
example : Derives ZFC Preparation.fixedInput := Preparation.derives_fixedInput
example : Derives ZFC Preparation.changeBase := Preparation.derives_changeBase
example : Derives ZFC Preparation.directedState := Preparation.derives_directedState
example : Derives ZFC Preparation.limitRule := Preparation.derives_limitRule
example : Derives ZFC Preparation.stateContinuity := Preparation.derives_stateContinuity
example : Derives ZFC Preparation.stateSquares := Preparation.derives_stateSquares
example : Derives ZFC Preparation.sharedRandomRule := Preparation.derives_sharedRandomRule
example : Derives ZFC Preparation.descentRule := Preparation.derives_descentRule
example : Derives ZFC Preparation.commonRandomRule := Preparation.derives_commonRandomRule
example : Derives ZFC Preparation.fastPreservation := Preparation.derives_fastPreservation
example : Derives ZFC Preparation.petalDelta := Preparation.derives_petalDelta
example : Derives ZFC Prefix.relativeDensity := Prefix.derives_relativeDensity
example : Derives ZFC RandomInput.sampleChart := RandomInput.derives_sampleChart
example : Derives ZFC Forest.sampleEvaluation := Forest.derives_sampleEvaluation
example : Derives ZFC Forest.singleInput := Forest.derives_singleInput
example : Derives ZFC Samples.Disintegration.stateDisintegration := Samples.Disintegration.derives_stateDisintegration
example : Derives ZFC Prefix.unaryRealization := Prefix.derives_unaryRealization
example : Derives ZFC Prefix.unaryDiagonal := Prefix.derives_unaryDiagonal
example : Derives ZFC Prefix.inputZeroOne := Prefix.derives_inputZeroOne
example : Derives ZFC Forest.unaryFixed := Forest.derives_unaryFixed
example : Consistent (Values.withSentence separation) →
    Consistent (Values.withSentence measureSeparation) := measure_consistency
example : Derives ZFC calculation := derives_calculation
example : Derives ZFC forcingStep := derives_forcingStep
example : Derives ZFC Compression.recurrence := Compression.derives_recurrence
example : Derives ZFC Compression.density := Compression.derives_density
example : Derives ZFC Compression.preservation := Compression.derives_preservation
example : Derives ZFC Compression.limit := Compression.derives_limit
example : Derives ZFC Support.supportsLaw := Support.derives_supportsLaw
example : Derives ZFC Support.familyLaw := Support.derives_familyLaw
example : Derives ZFC Birth.joint := Birth.derives_joint
example : Derives ZFC Birth.reverseLaw := Birth.derives_reverseLaw
example : Derives ZFC Birth.names := Birth.derives_names
example : Derives ZFC Birth.truth := Birth.derives_truth
example : Derives ZFC RandomInput.diagonalLift := RandomInput.derives_diagonalLift
example : Derives ZFC RandomInput.spatialLift := RandomInput.derives_spatialLift
example : Derives ZFC RandomInput.diagonalEvents := RandomInput.derives_diagonalEvents
example : Derives ZFC RandomInput.randomProbability := RandomInput.derives_randomProbability
example : Derives ZFC RandomInput.randomQuotient := RandomInput.derives_randomQuotient
example : Derives ZFC Insertion.equivariantInsertion := Insertion.derives_equivariantInsertion
example : Derives ZFC Samples.countableBlend := Samples.derives_countableBlend
example : Derives ZFC Forest.forestProbability := Forest.derives_forestProbability
example : Derives ZFC Forest.samplingChain := Forest.derives_samplingChain
example : Derives ZFC RandomInput.sampling := RandomInput.derives_sampling
example : Derives ZFC Prefix.sampledForest := Prefix.derives_sampledForest
example : Derives ZFC RandomInput.randomStep := RandomInput.derives_randomStep
example : Derives ZFC RandomInput.forcedTrace := RandomInput.derives_forcedTrace
example : Derives ZFC Prefix.uniformForest := Prefix.derives_uniformForest
example : Derives ZFC Prefix.randomBoxes := Prefix.derives_randomBoxes
example : Derives ZFC Prefix.forestRuns := Prefix.derives_forestRuns
example : Derives ZFC Prefix.stabilizer := Prefix.derives_stabilizer
example : Derives ZFC Prefix.placement := Prefix.derives_placement
example : Derives ZFC Prefix.boxCompression := Prefix.derives_boxCompression
example : Derives ZFC Prefix.nonsingular := Prefix.derives_nonsingular
example : Derives ZFC Prefix.replacement := Prefix.derives_replacement
example : Derives ZFC Prefix.localAction := Prefix.derives_localAction
example : Derives ZFC Prefix.countablePieces := Prefix.derives_countablePieces
example : Derives ZFC Samples.denseExtension := Samples.derives_denseExtension
example : Derives ZFC Forest.fibreState := Forest.derives_fibreState
example : Derives ZFC Forest.quotientTransfer := Forest.derives_quotientTransfer
example : Derives ZFC Forest.panelToGrid := Forest.derives_panelToGrid
example : Derives ZFC Samples.averaging := Samples.derives_averaging
example : Derives ZFC Forest.reverseQuotient := Forest.derives_reverseQuotient
example : Derives ZFC Support.detection := Support.derives_detection
example : Derives ZFC Forest.keyCount := Forest.derives_keyCount
example : Derives ZFC Samples.chain := Samples.derives_chain
example : Derives ZFC Samples.extension := Samples.derives_extension
example : Derives ZFC Samples.tensor := Samples.derives_tensor
example : Derives ZFC Samples.mixture := Samples.derives_mixture
example : Derives ZFC Insertion.correctInsertion := Insertion.derives_correctInsertion
example : Derives ZFC Insertion.fibreCompletion := Insertion.derives_fibreCompletion
example : Derives ZFC Compression.fixedList := Compression.derives_fixedList
example : Derives ZFC Compression.restrictedList := Compression.derives_restrictedList
example : Derives ZFC Compression.projectionTest := Compression.derives_projectionTest
example : Derives ZFC RandomInput.compactValue := RandomInput.derives_compactValue
example : Derives ZFC Compression.sectionApprox := Compression.derives_sectionApprox
example : Derives ZFC Birth.evaluate := Birth.derives_evaluate
example : Derives ZFC Birth.realization := Birth.derives_realization
example : Derives ZFC Birth.productFixed := Birth.derives_productFixed
example : Derives ZFC Forest.homogeneous := Forest.derives_homogeneous
example : Derives ZFC Forest.fronts := Forest.derives_fronts
example : Derives ZFC Forest.completion := Forest.derives_completion
example : Derives ZFC Forest.atBirth := Forest.derives_atBirth
example : Derives ZFC Insertion.cylinder := Insertion.derives_cylinder
example : Derives ZFC Insertion.square := Insertion.derives_square
example : Derives ZFC Insertion.ordinaryProduct := Insertion.derives_ordinaryProduct
example : Derives ZFC Insertion.completedInsertion := Insertion.derives_completedInsertion
example : Derives ZFC Compression.simultaneous := Compression.derives_simultaneous
example : Derives ZFC RandomInput.fullRandom := RandomInput.derives_fullRandom
example : Derives ZFC RandomInput.namedPoint := RandomInput.derives_namedPoint
example : Derives ZFC Insertion.fixedProjection := Insertion.derives_fixedProjection
example : Derives ZFC Insertion.insertion := Insertion.derives_insertion
example : Derives ZFC Insertion.amalgam := Insertion.derives_amalgam
example : Derives (ZFC_GCH kpair_convention_l) Ground.start := Ground.derives_start

example : Consistent ZFC → ∃ G : Structure.{0}, G.Models (ZFC_GCH kpair_convention_l) ∧
    G.SatisfiesSentence Ground.start ∧ ∃ e : Nat → G.Domain, Function.Surjective e :=
  Ground.countable_ground

example : Derives (ZFC_GCH kpair_convention_l) witness → Consistent ZFC →
    Consistent (Values.withSentence separation) := Ground.relative_over_gch

example {M : Structure.{1}} (Z : M.Models ZFC)
    (H R U T p : M.Domain) :
    let I := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
    Insertion.Projection_d I H R U T p ↔
    M.IsSetFunctionFromTo I p H U ∧
    (∀ i, M.mem i U → ∃ h, M.mem h H ∧ M.PairMember I h i p) ∧
    (∀ h k i j, M.PairMember I h i p → M.PairMember I k j p →
      M.PairMember I h k R → M.PairMember I i j T) ∧
    ∀ h i, M.PairMember I h i p → ∀ u, M.mem u U → M.PairMember I u i T →
      ∃ k, M.mem k H ∧ M.PairMember I k h R ∧ M.PairMember I k u p := Iff.rfl

section
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

example (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] (A : Set Y) :
    (∀ ν : Measure Y, IsProbabilityMeasure ν → NoAtoms ν → ν A = 0) ↔
      ∀ (D : Set X) (f : X → Y), MeasurableSet D → μ Dᶜ = 0 → Measurable f →
        D.InjOn f → (∀ B : Set X, MeasurableSet B → MeasurableSet (f '' (D ∩ B))) →
        μ (D ∩ f ⁻¹' A) = 0 := Transport.universal_iff_charts μ A
end

example {M : Structure.{1}} (J : kpair_convention_l.Interpretation M) :
    Separation_d J ↔ ∃ w P a k c, (M.IsOmega w ∧ M.IsPowerSetOf P w ∧
      M.IsCardinalSuccessor J a w ∧ M.IsCardinalSuccessor J k a ∧
      M.IsCardinalSuccessor J c k ∧ M.IsCardinalOf J c P) ∧
      (CantorMass.Add_d J w P a ∧ Add_d J w P k ∧ CantorMass.Non_d J w P k ∧
        Cov_d J w P c ∧ M.mem a k ∧ M.mem k c) ∧
      CantorMass.Cof_d J w P c ∧ DomAt_d J w c := Iff.rfl

example {M : Structure.{1}} (J : kpair_convention_l.Interpretation M) (w P X : M.Domain) :
    Outer_d J w P X ↔ M.MemberSubset X P ∧ ∀ D f, Chart_d J w P D f →
      ∃ B T, M.MemberSubset X B ∧ Borel_d J w P B ∧ Pre_d M D f B T ∧
        CantorMass.Null_d J w P T := Iff.rfl

example : Consistent (Values.withSentence configuration) →
    Consistent (Values.withSentence separation) := consistency_transfer
example : Derives ZFC witness → Consistent ZFC →
    Consistent (Values.withSentence separation) := relative_of_witness

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open scoped InfinitaryCombinatorics.Forcing
open MeasureTheory

example (X : Set (ℕ → Bool)) :
    universalIdeal.Small (· ∈ X) ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → μ X = 0 :=
  Iff.rfl

example :
    Boolean.sentence Prop cardinalGap = ⊤ ↔
      additivity haarIdeal < additivity universalIdeal :=
  classical_cardinalGap_iff

example : ∃ (P : Type) (r : Preorder P),
    (⊤ : @Completion P r) ≠ ⊥ ∧
    Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
    Boolean.sentence (@Completion P r) strictAdditivity = ⊤ :=
  set_forces_both

example : Consistent (YesMetaZFC.SetTheory.Theory.insert cardinalGap ZFC) :=
  set_consistency
end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing

example : sg_structure.{0}.SatisfiesSentence cardinalGap ↔
    additivity haarIdeal < additivity universalIdeal := ground_cardinalGap_iff

example : sg_structure.{0}.SatisfiesSentence gapWitness := ground_witness

example : Consistent combinedTheory := generic_consistency

example (h : Consistent witnessTheory) : Consistent combinedTheory :=
  relative_to_gapWitness h

example (M : Structure) (h : M.Models ZFC) (wf : _root_.WellFounded M.mem) :
    measureGap M ↔ M.SatisfiesSentence cardinalGap := measureGap_iff h wf

example (V : StandardWorld) (X : Set (ℕ → Bool)) :
    V.nullForAll X ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        (⨅ O : {O : Set (ℕ → Bool) // V.codedOpen O ∧ X ⊆ O}, μ O.val) = 0 := Iff.rfl

example (V : StandardWorld) (a : V.model.Domain) :
    V.addsAt V.haarNull a ↔ CantorMass.Add_d V.pairing V.w V.P a := (V.library_add a).symm

example (V : StandardWorld) (a : V.model.Domain) :
    V.addsAt V.nullForAll a ↔
      V.model.IsCardinal V.pairing a ∧
      (∃ F, V.model.CardinalLessOrEqual V.pairing F a ∧
        (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
        ¬ V.nullForAll (⋃ i : {X // V.model.mem X F}, V.traceBits i.val)) ∧
      ∀ i, V.model.mem i a → ∀ F, V.model.CardinalLessOrEqual V.pairing F i →
        ¬ ((∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
          ¬ V.nullForAll (⋃ j : {X // V.model.mem X F}, V.traceBits j.val)) := Iff.rfl

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧ V.model = G.extension U ∧ V.model.Models combinedTheory ∧
      ∃ a b, CantorMass.Add_d V.pairing V.w V.P a ∧ V.addsAt V.nullForAll b ∧
        V.model.mem a b := library_extension

example (V : StandardWorld) (r : Ruler V) (X : V.model.Domain) (s : V.model.MemberSubset X V.P) :
    V.nullForAll (V.traceBits X) ↔
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0 := r.all_hulls s

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models ZFC ∧ V.hasMeasure cantorHaar ∧
      (∀ X, V.model.MemberSubset X V.P →
        (V.nullForAll (V.traceBits X) ↔
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0)) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ V.addsAt V.nullForAll b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ →
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) →
          V.nullForAll (V.unionOf F) := separation_extension

example (V : StandardWorld) (r : Ruler V) (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    (NoAtoms μ ∧ V.hasMeasure μ) ↔
      ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L := r.law_equivalence

example (V : StandardWorld) (r : Ruler V) (L : V.model.Domain) (l : Laws.Law_d V.pairing V.w V.P L) :
    ∃! μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ V.agrees μ L := r.unique_borel_law l

example (V : StandardWorld) (r : Ruler V) (X : V.model.Domain) :
    Laws.OuterZero_d V.pairing V.w V.P X ↔ V.model.MemberSubset X V.P ∧
      ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
        V.outer μ (V.traceBits X) = 0 := r.outerZero_iff X

example (V : StandardWorld) (r : Ruler V) (b : V.model.Domain) :
    MeasureAdd_d V.pairing V.w V.P b ↔ V.addsAt V.nullForAll b := r.measure_add_iff b

example :
    Boolean.sentence Prop projectGap = ⊤ ↔ additivity haarIdeal < additivity universalIdeal :=
  classical_projectGap_iff

example : Boolean.sentence SetAlgebra projectGap = ⊤ := set_project_top

example : Consistent (YesMetaZFC.SetTheory.Theory.insert projectGap ZFC) := project_consistency

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.hasMeasure cantorHaar ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          V.nullForAll (V.unionOf F) := project_extension

open Cardinal

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Boolean.sentence SetAlgebra firstGap = ⊤ := set_first_top ch

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ V.model.Models projectTheory ∧
      ∃ κ δ b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.mem κ b ∧ V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := first_extension ch
end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing
open Cardinal
open InfinitaryCombinatorics.CountableSupport.Values

example : #CoverIndex = 2 ^ (𝔠 : Cardinal.{0}) := cover_size

example : ExcludesCover SetAlgebra CoverIndex := cover_excluded

example : NoDom SetAlgebra CoverIndex := set_no_dom

example : PositiveArray SetAlgebra GuardIndex := set_positive_array

example : Boolean.sentence SetAlgebra highGap = ⊤ := set_high_top

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence highGap ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η a b n c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧ V.model.MemberSubset η c ∧
        ((𝔠 : Cardinal.{0}) = ℵ₁ → a = κ) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := high_extension

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.mem κ δ ∧ V.model.MemberSubset η c ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := second_extension ch

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (step : (2 : Cardinal.{0}) ^ 𝔠 = Order.succ (𝔠 : Cardinal.{0}))
include ch step

example : Boolean.sentence SetAlgebra minimumSpectrum = ⊤ := set_spectrum_top ch step

example : Boolean.sentence SetAlgebra measureSeparation = ⊤ := set_measure_separation ch step

example : Boolean.sentence SetAlgebra separation = ⊤ := set_chart_separation ch step

example :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := paper_extension ch step

example : Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := joint_paper_consistency ch step

end

section
open ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.Forcing
open YesMetaZFC.Model.SmallGraph
open MeasureTheory
open scoped InfinitaryCombinatorics.Forcing
open Cardinal
open InfinitaryCombinatorics.CountableSupport.Values

example : spectrumBoxes.Uniform := spectrum_uniform

example : IndexedSeparation SpectrumAlgebra (Set ℕ) := spectrum_indexed

example : PositiveArray SpectrumAlgebra GuardIndex := spectrum_positive

example : ExcludesCover SpectrumAlgebra CoverIndex := spectrum_excludes

example : NoDom SpectrumAlgebra CoverIndex := spectrum_no_dom

example : Boolean.sentence SpectrumAlgebra projectGap = ⊤ := product_project_top

example : Boolean.sentence SpectrumAlgebra measureSeparation = ⊤ := product_measure_top

example : Boolean.sentence SpectrumAlgebra sliceWindow = ⊤ := spectrum_slice_top

example : Boolean.sentence SpectrumAlgebra separation = ⊤ := product_chart_top

example :
    ∃ (P : Type) (r : Preorder P), (⊤ : @Completion P r) ≠ ⊥ ∧
      Boolean.sentence (@Completion P r) projectGap = ⊤ ∧
      Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
      Boolean.sentence (@Completion P r) strictAdditivity = ⊤ ∧
      Boolean.sentence (@Completion P r) minimumSpectrum = ⊤ ∧
      Boolean.sentence (@Completion P r) measureSeparation = ⊤ ∧
      Boolean.sentence (@Completion P r) separation = ⊤ := spectrum_forcing

example : sg_structure.{0}.SatisfiesSentence spectrumAnchor := ground_spectrum_anchor

example (h : Consistent spectrumGroundTheory) :
    Consistent spectrumTheory := relative_to_spectrum_anchor h

example :
    Derives ZFC spectrumAnchor ↔ ∀ M : Structure.{0}, M.Models ZFC →
      ∀ e : ℕ → M.Domain, Function.Surjective e → M.SatisfiesSentence spectrumAnchor := spectrum_anchor_iff

example :
    ∃ (G : ReflectedGround SpectrumAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{1}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.quotientWorld U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models spectrumTheory ∧ V.model.Models projectTheory ∧
      V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      G.M.SatisfiesSentence spectrumAnchor ∧ (G.extension U).Models spectrumTheory ∧
      (∃ i : V.model.Domain ≃ (G.extension U).Domain,
        ∀ x y, V.model.mem x y ↔ (G.extension U).mem (i x) (i y)) ∧
      V.hasMeasure cantorHaar ∧
      (∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ →
        ((NoAtoms μ ∧ V.hasMeasure μ) ↔
          ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L)) ∧
      (∀ L, Laws.Law_d V.pairing V.w V.P L →
        ∃! μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ V.agrees μ L) ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        CantorMass.Cof_d V.pairing V.w V.P η ∧ Boolean.DomAt_d V.pairing V.w η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧ V.smallTrace κ δ ∧
        (∃ F, V.atMost F κ ∧
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.outer cantorHaar (V.traceBits X) = 0) ∧
          0 < V.outer cantorHaar (V.unionOf F)) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := full_spectrum_extension

example : Consistent spectrumGroundTheory := spectrum_ground_consistency

example : Consistent spectrumTheory := full_spectrum_consistency

example :
    Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := full_paper_consistency

end

end InfinitaryCombinatorics.Formalizations.UniversalNull
