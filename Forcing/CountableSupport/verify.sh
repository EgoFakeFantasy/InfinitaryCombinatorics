#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
upstream=${YESMETA_ROOT:-.lake/packages/YesMetaZFC}
if [[ ! -d "$upstream" ]]; then
  if [[ -n "${YESMETA_ROOT:-}" ]]; then echo "Missing $upstream" >&2; exit 1; fi
  lake build CountableSupport
fi
pin=$(awk -F'"' '/^rev = / {print $2}' lakefile.toml)
[[ $(git -C "$upstream" rev-parse HEAD) == "$pin" ]] || { echo "Unexpected YesMetaZFC revision" >&2; exit 1; }
lib="$upstream/.lake/build/lib/lean"
if [[ ! -f "$lib/YesMetaZFC/Model/Forcing/Iteration/Proper/Extension.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/Cofinality/OmegaAddition.olean" || \
      ! -f "$lib/YesMetaZFC/SetTheory/Card/Cofinality/RangeBound.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/Cofinality/Countable.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Boolean/Trivial.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Check/BoundedName.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Boolean/QuotientProjection.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/TwoStep/Generic/Composition.olean" ||
      ! -f "$lib/YesMetaZFC/Model/SetTheory/ProjectBounded.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Ord/FirstCrossing.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/TwoStep/Generic/Recovery.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/TwoStep/FactorExtension.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Ground/OrderCongruence.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Truth/Isomorphism.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Pmax/Prep/LevyChainCond.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Applications/Continuum/CH.olean" ||
      ! -f "$lib/YesMetaZFC/Model/SetTheory/ProjectCompleteness.olean" || \
      ! -f "$lib/YesMetaZFC/Model/SetTheory/ProjectSoundness.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/CumulativeOmega.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Continuum.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/PowerFunction.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/PowerBound.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/CountableUnion.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Combinatorics/Splitting.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Combinatorics/PseudointersectionNumber.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Combinatorics/IntervalGrowth.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Combinatorics/IntervalWindow.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/ChoiceCardinality.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Combinatorics/Mildenberger.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/Cofinality/Existence.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Filter/AlmostChain.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Filter/FiniteBase.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/FiniteFiber.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Descriptive/Topology/Completion.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/FiniteOrdinal.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Ground/CheckPool.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Ground/TreeShift.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/SmallEnumeration.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/FiniteFamilySpace.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/Card/BoundedComparison.olean" ||
      ! -f "$lib/YesMetaZFC/Tactic/Witness/Standard.olean" ||
      ! -f "$lib/YesMetaZFC/Model/Forcing/Iteration/FiniteSupport/RecursionCCC.olean" ||
      ! -f "$lib/YesMetaZFC/SetTheory/BinaryWitnessClub.olean" ]]; then
  (cd "$upstream" && python3 scripts/lean_cache.py get --repo lanxinge/YesMetaZFC)
fi
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out"/*.olean.* "$out"/*.ir; rmdir "$out"' EXIT
export LEAN_PATH="$lib:$out"
for module in SupportBound NamedStep RealTrace Reading CountableSupport CohenCheck \
    CanonicalNames DefinableFactor Presentation DefinableCohen ClassicalIteration StemIteration SlotOrders StemChain FiniteChain \
    Mathias Miller Intermediate LabelledClub MathiasSteps MathiasProper \
    MillerCone MillerFront MillerRun MillerFusion MillerProper RealTables FamilyReading \
    SuccessorGeneric FactorAt MathiasReal MathiasSplitting MathiasSparse CofinalBounds DominatingRows MathiasValues \
    SplittingUpper MathiasExact MillerBranch MillerLower PrefixContinuum DenseCodes DensePrefixes \
    ReflectRow PrefixChain HartogsPreservation OmegaTwo Separative TwoSeparative RowSeparative \
    SmallBasis BasisUnion TraceMaster LimitBasis TwoBasis SuccessorBasis DensityInduction Density LongIterations \
    LongModels TreeFactor LaverIteration BinaryIterations RandomIteration ChainSentence LocalizationRoom LocalizationFill \
    LocalizationMerge LocalizationChain ClassicalModels \
    ValueSentences LocalizationDense LocalizationGeneric LocalizationValues LocalizationSentence FiniteDensity LocalizationContinuum \
    NaturalFill NaturalDense NaturalGeneric NaturalPrefix HechlerSentence EventuallyDifferentValues EventuallyDifferentSentence \
    Reaping MathiasReaping ReapingSentence CountableBounds SmallSentences \
    SplitTransport SplitLimit MillerLimits MillerTasks MillerOptions MillerSplit MillerSplitter \
    MillerBounds MillerUnbounded SuccessorOver MillerSuccessor UnboundedLimit MillerCuts \
    OmegaSplit MillerRowMarks MillerRowFusion MillerOmegaSplit OmegaSplitLimit \
    MillerThinFusion MillerPrediction MillerFan MillerPreference MillerSpacing MillerHomogeneous MillerReaping \
    MillerBase MillerPPoint CountableTower CHTower CHPPoint PPointSentence \
    CheckedTable CheckedInduction CheckedZero CheckedIteration MillerIterationValues \
    PPointDiagonal PPointLevels PPointReflection PPointLift PPointMaster \
    RowQuotient QuotientBits QuotientTransfer QuotientApproximation QuotientSides \
    QuotientDenial QuotientStability QuotientCandidates QuotientAdvance \
    QuotientGeneric ContinuationTruth ContinuationTable ContinuationRelation \
    ContinuationWindows ContinuationStep ContinuationTail \
    HullChoice HullMaximum HullWitness HullRaw HullTables \
    HullFit HullContext HullSchemas HullWindows HullDecode \
    HullAdvance HullFinite HullPreparation UniformMoves \
    InitialMaster UniformStart RequestAcceptance RequestFusion \
    RequestRecursion RequestDensity RequestGraph RequestObstruction \
    SplitRequests SplitSerial BaseRequests BaseSerial \
    MillerSerialValues \
    SplitHull SplitSelectors SplitOptions SplitColours \
    SplitAdvance UniformSplit QuotientSelection QuotientStep \
    SplitMaster SplitInvariant SplitInterval SplitZero \
    SplitStart SplitThread SplitPreservation \
    BaseSplice BaseLive BaseCommit BaseInvariant \
    BaseRefine BaseAdvance BaseStart BaseThread \
    BasePreservation AllGenerics MillerAllBases MillerReapingValues \
    TraceRequests TraceSeed TraceProject TraceCut \
    TraceSchedule TraceState EnrichedThread ThreadFusion IntervalInduction \
    TraceThread TraceLimit \
    TraceCompose TraceInduction TraceZero TraceSplitting \
    TracePreservation \
    TraceGuide TraceGuideFusion TraceLabels TraceNames \
    TraceRow TraceDenseStep TraceExtension TraceForce \
    TraceCommon TraceBack TraceSuccessor \
    MillerTraceData MillerTraceSeed MillerTrace MillerFullValues \
    MillerSentence MillerForcingSentence MillerDerivations MillerArbitraryGround \
    MillerOmegaTwoExact MillerPBaseForced \
    MadLower MadUpper MathiasMad MathiasMadForced \
    MadPositive MadDiagonal MadChoice MadTightCH \
    MadIndexed MadTraceOptions MadRequests MadTrace \
    MadPreservation MillerMad MillerMadPreservation MillerMadValues MillerJointBases MadIdealRows MadIdealTrace MillerTightMad MillerTightMadForced MadSharedTheory \
    MadDominatingImage MathiasMadPrefix MathiasMadNames MathiasMadAny MadNamedMinimum MadCommonGround \
    LaverStem LaverJoin LaverPure LaverClub LaverRun LaverFusion LaverProper \
    LaverCone LaverFast LaverDomination LaverValues \
    BinaryLevels BinaryUniform BinaryCone BinaryPatch BinaryGraft \
    BinaryFront BinaryClub BinaryRun BinaryFusion BinaryMaster \
    ProperHistory BinaryProper \
    PointwiseBounds BoundTable BoundReading FiniteCapture BoundFactor \
    BoundPrefix \
    BoundPrediction BoundQuotient BoundLive BoundOptions BoundAbsoluteness \
    BoundSelectors BoundHull BoundDiagonal BoundPreparation GuidedRequests BoundState \
    BoundSerial BoundIteration BoundSentence \
    BinaryReal FreshRows BinaryValues BinaryTerminal \
    FiniteCharacter ChainResult HechlerContinuum \
    StemHigh StemHit StemPair AntiHigh FiniteReading \
    StemBounds AntiSize StemValues \
    StemAgreement AntiPromise AntiDifferent StemDifference \
    InternalTukey WidthRows WidthTests WidthRead WidthSupport \
    WidthMaps \
    SplittingNumbers DenseMinima DenseSpectrum DenseRegular EventualNumbers \
    DominatingCofinality SparseRefinement DenseBounding \
    LocalBlocks LocalPrefixes LocalDigits LocalReduction LocalCountable \
    RelationalMinima \
    DifferenceFamily FiniteThreshold NarrowSlots LocalLiminf ContinuumCover \
    FiniteLocalValues \
    BoundCutoff BoundWitnesses BoundRows BoundSelection WeakLimit \
    WeakIteration WeakSentence FrechetLinked FrechetGood FrechetPreservation \
    WeakValue \
    PromiseFilter PromiseRanks PromiseTrace PromiseED PromiseAnti \
    PromiseSide PromiseMeet PromiseLinked PromiseCover PromiseSentence \
    PromiseValues \
    CheckedLaw CheckedFinite BlockTests BlockCutters BlockGround \
    BlockRows BlockName BlockPreservation BlockPrefix BlockTrace \
    BlockRowBound BlockLimit BlockIteration BlockSentence BlockValue \
    BlockModels \
    MadBlockTest MadBlockRows MadBlockSeed MadBlockChoice MadBlockHistory \
    MadBlockGround MadBlockImage MadBlockCode MadBlockLimit MadBlockCone \
    MadBlockLinked MadBlockIteration MadBlockFamilies MadBlockSentence MadBlockModels \
    JointResults CategoryCodes CategoryWords CategoryFamily CategoryFusion \
    CategoryBaire CategoryMinima CategoryProjection CategoryCohen CategoryLimit \
    CategoryModels \
    CategoryUnion CategoryBox CategoryAdvance CategoryEstimate CategoryAvoidBox \
    CategoryOrder CategoryMembership CategoryBase CategoryExistence CategoryLaws \
    CategoryFour \
    CategorySplice CategoryReady CategorySchedule CategoryPatterns CategoryCosts \
    CategoryResponse CategoryAdditivity CategoryCofinality CategoryIdentities CategoryHechler \
    CategoryMoves CategoryEnvelope CategoryPrediction CategoryBranch CategoryMatching \
    CategoryCapture CategoryEstimates \
    CategoryBudgets CategoryPositive CategoryHitReduction \
    CategoryProposals CategoryFresh CategoryPartial CategoryCrossing CategoryTrials \
    CategoryTimed CategoryChallenges CategoryDoubleMatch CategoryDoublePositive CategoryDifference \
    CategoryEquality \
    CategorySplitting CategoryReaping CategorySimultaneous \
    TraceMeeting CategoryOffers CategoryTrace CategoryWitness CategoryReading \
    CategoryPreservation CategoryMiller OldReals CategoryUniformity \
    SlalomBudget SlalomTests SlalomPacking SlalomDiagonal SlalomCodes \
    SlalomDecode SlalomImage SlalomAbsorption SlalomCompose SlalomPrefix \
    SlalomTable SlalomReading SlalomQuotient SlalomLive SlalomOptions \
    SlalomAbsolute SlalomSelectors SlalomEnvelope SlalomHull SlalomHullBound \
    SlalomPreparation SlalomLimit SlalomIteration SlalomSentence \
    BinaryBudget SacksFront SacksThinning SilverFront SilverThinning \
    BinaryAnswers BinarySchedule SlalomCandidates SlalomPadding BinaryCandidates \
    BinaryCrossing BinarySlaloms SlalomSacks SacksProperty \
    SlalomSize OldSlaloms \
    PureLetters PureCover PureWindows LaverLetters LaverFiniteCover \
    LaverLists LaverAmend LaverVisit LaverPlay LaverSlowFusion \
    LaverCapture LaverProperty \
    SlalomAvoid SlalomDifference SlalomNoCohen CategorySmallCover \
    MathiasRefinement MathiasStage MathiasAdvance MathiasFusion MathiasCompatibility \
    MathiasChildren MathiasRejection MathiasDecision MathiasBlocks MathiasCapture \
    MathiasProperty \
    MatchCodes MatchTails MatchPseudo PseudoCategory \
    LaverPaving LaverColumns LaverPaint LaverPalette LaverPavedFusion \
    LaverRequests LaverGuard LaverGuardClub LaverSplitBase LaverSplitRows \
    LaverSplitSentence \
    SplitPadding SplitReading SplitIndex SplitReaders SplitReply \
    SplitReadSeed SplitSchedule GuardedAdvance GuardedThread GuardedFusion \
    GuardedInduction GuardedPreservation \
    ChartName ChartValue ChartSelection LaverLiftedClub GuardedName \
    GuardedForce ChartGeneric ChartAnswers ChartCrossing GuardedTransfer \
    LaverGuardedStep LaverGuardedSeed LaverSplitIteration \
    LaverSmall \
    TraceTags TraceTransport TracePreimage TraceDecisions TraceLocalTables \
    TraceRestriction TraceStages TraceReports TraceApproximation TraceContinuity \
    TraceAnswers TraceBatch TraceClosed TraceReflection \
    DenseCone DensePull DenseDiagonal MathiasDenseTrace MathiasDenseReal \
    MathiasDistributivity MathiasDenseValue \
    Groupwise GroupwiseRoom GroupwisePackets GroupwisePairs GroupwiseGaps \
    GroupwiseCofinality GroupwiseUnion GroupwisePull GroupwiseMeet GroupwiseRegular \
    GroupwiseLaws \
    RecordTree RecordDigits RecordSteps RecordIntervals RecordPrune \
    RecordWitness RecordReal RecordTrace RecordValue RecordIteration \
    RecordModels \
    SilverParity SilverToggle SilverDigits SilverDecisions SilverSplitter \
    SilverLower SilverReaping \
    PPointBatches PPointSchedule PPointStrategy PPointPlay SacksSide \
    SacksMenu SacksUnion SacksFrames SacksMoves SacksDecisions \
    SacksPPoint SacksReaping \
    BinaryTraceGraft BinaryTraceFront BinaryTrace MadGuides MadTraceValue \
    BinaryPreservation \
    FiniteMass MassCancel MassPieces MassSlices MassBounds \
    CantorClopen CantorPatch CantorBlocks CantorCost CantorThreshold \
    CantorSum CantorDyadic CantorCoding CantorCompact CantorSweep \
    CantorNull CantorTail CantorSeries CantorUnion CantorIdeal \
    CantorPacking CantorApprox CantorResidual CantorHits CantorTests \
    CantorBook CantorAllowance CantorBatch CantorLocal CantorCharacterization \
    CantorColumns CantorExclusive CantorPositive CantorExceptions CantorSchedules \
    CantorTarget CantorNested CantorEscape InternalComposition CantorReduction \
    CantorNumbers CantorIncidence CantorMiddle CantorMatches CantorCross \
    CantorClosed CantorAtlas CantorTable CantorAlphabet CantorImage \
    CantorNet CantorLaver \
    CantorFixed CantorUnsplit CantorSplitting \
    CenteredPieces CenteredGuess CenteredTest CenteredReading CenteredLimit \
    CenteredLaw CenteredValue \
    FiniteSeparation FinitePatterns StemDecision StemReading StemJointName \
    StemPieces StemSuccessor StemInduction StemCentered StemNullCover \
    CantorMeasurable CantorThickening CantorConvergence CantorSupremum CantorAlgebra \
    CantorIntersection CantorFatou \
    RandomReply RandomProfile RandomBudget RandomSaturation RandomMenu \
    RandomGame RandomHull RandomStack RandomMoves RandomResponse \
    RandomFinite RandomAlphabet RandomLetters RandomAbsolute RandomColumns \
    RandomTests RandomOver RandomComparison RandomCoding RandomDecisions \
    RandomReaders RandomReadback \
    RandomFlags RandomStates RandomBarrier RandomReplies RandomBoard \
    RandomTolls RandomTollGame RandomChoice RandomSurvivors RandomFront \
    RandomDemand RandomThin RandomHistory RandomProjection RandomFrontMeet \
    RandomDensities RandomMaster RandomProtection RandomSafe RandomInitial \
    RandomSingle RandomTreeLaw \
    RandomEscape RandomPositive RandomPositiveStep RandomLift RandomHullRead \
    RandomReadSeed RandomZero \
    RandomColumn RandomApproximations RandomLive RandomSelection RandomPlan \
    RandomWindow RandomRealizations RandomShift RandomReindex RandomTransport \
    RandomShiftSeed RandomTrialImage \
    RandomList RandomInput RandomEligible RandomSuccess RandomReindexName \
    RandomProjectionName RandomMatching RandomRelay RandomTrialTrace RandomCarry \
    RandomContinuation RandomJoin RandomUniform RandomRelayLift RandomAdvance \
    RandomComposition RandomStrict RandomInduction \
    RandomPivot RandomPivotName RandomPivotMove RandomSchedule RandomFrame \
    RandomFrameStep RandomSerial RandomThread RandomAnchors RandomLate \
    RandomPassage RandomBackward RandomWhole RandomFusion \
    RandomSuffix RandomFactor RandomChartTable RandomSent RandomMirrors \
    RandomFactorReply RandomFactorLaw RandomToolName RandomToolSelector RandomReplyName \
    RandomForceReply RandomReplyRead RandomReplyTransfer RandomAdjacent RandomStageSeed \
    RandomStart RandomCone RandomIterationLaw RandomUniformity \
    MatrixSuborder MatrixRows MatrixLimit MatrixFilters MatrixRelative \
    MatrixFactorTest MatrixFactorRead MatrixFactorOrder MatrixSuccessor MatrixRecode \
    MatrixSyntax MatrixCoherence MatrixShared MatrixIterand MatrixLift \
    MatrixPlan MatrixRule MatrixRun MatrixGrid MatrixChain \
    MatrixLinked MatrixColor MatrixSources MatrixChecked MatrixConstant \
    MatrixProducts \
    VerticalEntry VerticalSystem VerticalDensity VerticalSmall VerticalVotes \
    VerticalName VerticalAccess VerticalTag VerticalUniform VerticalFunctions \
    VerticalRange VerticalSets VerticalSupports VerticalMaps VerticalCardinal \
    VerticalCohen \
    MatrixRectangle RectangleAppend RectangleSystem RectangleAdvance RectangleLimit \
    RectangleLaw RectangleDense RectangleTest RectangleGeneric RectangleSlot \
    RectangleEmbedding RectanglePull RectangleOutside RectangleAxis RectangleProducts \
    RectangleNames RectangleFamily RectangleSupports RectangleCapture \
    MatrixBits MatrixUnary MatrixLetters MatrixLetterImage MatrixReadings \
    MatrixMatches MatrixStrong MatrixTail MatrixLCU MatrixWitness \
    MatrixForces MatrixCohenLCU MatrixPure MatrixDensity MatrixExponent \
    MatrixContinuum MatrixCardinality MatrixOutcome MatrixPowers MatrixCH \
    MatrixBuild MatrixSmallFamily \
    ConeSystems ConeMaps ConeDual ConeCofinal ConeBounds \
    ConeLine ConeSequence ConeLaws ConeBaire ConeCover \
    ConePreservation ConeAntichain ConeUpset ConeChoice \
    SuborderClosure SuborderComplete NiceNames NiceRows NicePacking \
    NiceDecisions NiceValues SubmatrixRules SubmatrixChoice SubmatrixOrder \
    SubmatrixPoints NiceSupport NiceTrace SubmatrixTrace SubmatrixAbsolute \
    SubmatrixForces SubmatrixTest SubmatrixRestriction SubmatrixList SubmatrixEvaluation \
    SubmatrixTarget SubmatrixRealization SubmatrixSentence SubmatrixChoiceName SubmatrixWitness \
    SubmatrixRecord SubmatrixRow SubmatrixRecords SubmatrixCutoffs SubmatrixFix \
    SubmatrixExtract SubmatrixEquivalence SubmatrixPreservation SubmatrixOpposite \
    HullSubsets HullCounting HullGrowth HullTower HullCapture \
    HullClosure HullPromotion HullOrders HullChain HullIndex \
    HullReflection HullOperations HullThinning HullPieces HullRectangles \
    HullRefine HullCofinal HullLevel HullRequirements HullCoverBounds \
    HullRounds HullIntersection HullRetain HullSplit HullPosition \
    HullGeometry HullSchedule HullSimultaneous HullOneRound HullLarger \
    HullTargets \
    ConeStock ConeControl ConeTriple ConeReadout ConeValues \
    ConeChain ConeSeed ConeContinuum ConeAssertion ConeFour \
    ConeReduction ConeReductionLaw DiagramGraphs DiagramBaire DiagramSlots \
    DiagramNull DiagramRelations DiagramAbsolute DiagramPadding DiagramTransport \
    DiagramFunctions DiagramLocalization DiagramAvoidance DiagramLayout DiagramIdentities \
    DiagramReadout DiagramExtension DiagramAssertion DiagramSuborder \
    PreliminaryOrder PreliminaryBounds PreliminaryCover PreliminaryLift PreliminaryBand \
    PreliminarySupply PreliminaryForcing PreliminaryLevels GuardrailSize MaximumTargets \
    MaximumReduction MaximumExtension MaximumModel GuardrailSeparate GuardrailTraces \
    GuardrailDecode GuardrailFamily GuardrailLaw GuardrailCofinal GuardrailPetals \
    GuardrailSparse GuardrailPacking GuardrailBound GuardrailDelta GuardrailColors \
    GuardrailAgreement GuardrailFollow GuardrailPullback GuardrailPattern GuardrailCluster \
    GuardrailKnaster GuardrailObstacle GuardrailTails GuardrailPreservation \
    GuardrailFilter GuardrailDirected GuardrailRequests GuardrailMarks GuardrailCharged \
    GuardrailGeneric GuardrailCommon GuardrailTruth GuardrailLetters GuardrailPress \
    GuardrailCoordinate GuardrailAdvance GuardrailCorrect GuardrailStamps GuardrailProject \
    GuardrailFair GuardrailSuccessor GuardrailBounded GuardrailCarry GuardrailLimit \
    GuardrailInduction GuardrailExact GuardrailDisplay GuardrailStart GuardrailPrepared \
    GuardrailPool GuardrailTint GuardrailLists GuardrailTrial GuardrailExtract \
    GuardrailAssembly GuardrailConclusion \
    GuardrailLine GuardrailDichotomy GuardrailResponses GuardrailGrading GuardrailImage \
    GuardrailSettling GuardrailAmalgam MatrixInitial MatrixTerminal MatrixDecisions \
    MatrixSchedule MatrixAdaptive GuardrailBooks GuardrailSchedule GuardrailHistory \
    GuardrailLedger GuardrailBank GuardrailRespects GuardrailInstall GuardrailDemand \
    GuardrailMaximum GuardrailChoice GuardrailRecord GuardrailContinuation GuardrailAdaptive \
    GuardrailOffer GuardrailRealization GuardrailChoiceLaw \
    EDAllocation EDIndices EDPromiseLimit EDPromiseStep EDPromiseClosure \
    EDPromiseTransfer EDLabels EDPalette EDColumns EDSelector \
    EDAbsolute EDOrder EDSide EDMerge EDAmalgam \
    EDLarge EDHandles EDCentered EDDense EDCells \
    EDGeneric EDKit EDForcing EDLaw EDTransport \
    EDStage EDStageLaw \
    SmallLabels SmallPullback SmallChain SmallHandles SmallGeneric \
    SmallCentered SmallOffer SmallReading SmallAbsolute SmallSchema \
    SmallStage SmallChecked SmallLetters SmallCohen \
    EscapeAxis EscapeEdit EscapeDigit EscapeIndices EscapeDrift \
    EscapeObstacle EscapeRead EscapeGain EscapeBlock EscapeLaw \
    PredictionTests PredictionAntichain PredictionProject PredictionLimit PredictionInitial \
    PredictionActive PredictionChoice PredictionValue PredictionRead PredictionTrail \
    PredictionJoint PredictionRespond PredictionSuccessor PredictionIteration PredictionVictory \
    PredictionRow PredictionForced PredictionLaw PredictionDefeat PredictionDense \
    PredictionPieces PredictionGood \
    PredictionTransfer PredictionMatch PredictionCompact PredictionImage PredictionPrefix \
    PredictionNull PredictionRows PredictionWidthImage PredictionLocal PredictionSystems \
    PredictionDiagram PredictionIncidence PredictionCount PredictionOverlap PredictionPartition \
    PredictionMass PredictionSample PredictionMeasured PredictionEstimate PredictionRandom \
    PredictionPositive PredictionFamily \
    RestrictedRandomTail RestrictedRandomBase RestrictedRandomClosure RestrictedRandomOrder RestrictedRandomDense \
    RestrictedRandomRead RestrictedRandomPoint RestrictedRandomOffer RestrictedRandomGeneric RestrictedRandomLaw \
    RestrictedStem RestrictedTrim RestrictedDemands RestrictedCentered RestrictedDomination \
    RestrictedCapture RestrictedOffer RestrictedSolution RestrictedGeneric RestrictedLaw \
    BookkeepingBlock BookkeepingLength BookkeepingCofinality BookkeepingNames BookkeepingSchedule \
    BookkeepingTasks BookkeepingPrefix BookkeepingDecode BookkeepingSections BookkeepingLaw \
    MixedSeed MixedTag MixedInput MixedAction MixedRecipe \
    MixedContinuation MixedHistory MixedFrame MixedBuild MixedLaw \
    MixedValue MixedRegular MixedModes MixedEstimates MixedVictory \
    MixedFactor MixedCohen MixedChoice MixedColumn MixedSections \
    MixedAnswers MixedSlots MixedBounds MixedTails MixedBands \
    MixedInputs MaximumAleph MaximumTransport MaximumBuild CichonMaximum \
    StrictTower TowerRecursion TowerAlong TowerCodes TowerProjection \
    TowerSelection TowerDiagram TowerHistory TowerFusion TowerMarkers \
    TowerDecisions TowerRequests TowerTables TowerTableStep TowerRead \
    TowerPaths TowerEndpoints TowerBounds TowerGap \
    TowerComparison TowerCoinitial TowerBalanced TowerColor TowerPairStates \
    TowerPairRaise TowerPairData TowerPairColumn TowerPairExtension TowerPairFusion \
    TowerPairBounds TowerAsymmetric TowerEquality; do
  lean -o "$out/$module.olean" "$module.lean"
done
lean Audit.lean
