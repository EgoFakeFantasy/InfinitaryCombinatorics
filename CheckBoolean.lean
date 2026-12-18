import InfinitaryCombinatorics.Forcing.Boolean

open Set Cardinal InfinitaryCombinatorics

open scoped InfinitaryCombinatorics.Forcing.Boolean.Below in
open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example {B : Type*} [CompleteBooleanAlgebra B] {s : Sentence} (h : sentence B s ≠ ⊥) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert s YesMetaZFC.SetTheory.ZFC) ∧
    Nontrivial (Set.Iic (sentence B s)) ∧
    ∀ t, YesMetaZFC.SetTheory.Theory.insert s YesMetaZFC.SetTheory.ZFC t →
      sentence (Set.Iic (sentence B s)) t = ⊤ :=
  ⟨zfc_consistent_insert h, Below.realize h⟩

open Forcing Forcing.Boolean Invariants.Relational MeasureTheory in
example {Ω X Y I J : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NeZero μ] (U : Point (Completion (Forcing.Random.Poset μ)))
    {R : X → Y → Prop} {f : I → X} (hf : Strong R ℵ₁ f) (small : #J < #I)
    {w : J → Y → Completion (Forcing.Random.Poset μ)} (hw : PartitionName w) :
    U.model.Models YesMetaZFC.SetTheory.ZFC ∧
    ¬ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
      (U.env (coverArgs fun j i => event (w j) (R (f i)))) cover :=
  ⟨U.models_zfc, U.random_not_satisfies_cover μ hf small hw⟩

open Forcing Forcing.Boolean MeasureTheory in
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NeZero μ]
    {v : ℕ → ℕ → Completion (Forcing.Random.Poset μ)} (hv : PartitionName v) :
    ∃ g : ℕ → ℕ, ∀ U : Point (Completion (Forcing.Random.Poset μ)),
      U.model.Models YesMetaZFC.SetTheory.ZFC ∧
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
        (U.env (Eventually.params v (checkName _ g))) Eventually.formula :=
  random_ground_bound μ hv

open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example : Consistent (YesMetaZFC.SetTheory.Theory.insert splitGap YesMetaZFC.SetTheory.ZFC) :=
  random_split_gap

#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_split_gap

open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomValues YesMetaZFC.SetTheory.ZFC) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenValues YesMetaZFC.SetTheory.ZFC) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert hechlerValues YesMetaZFC.SetTheory.ZFC) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert edValues YesMetaZFC.SetTheory.ZFC) :=
  ⟨random_exact, cohen_exact, hechler_exact, ed_exact.1⟩

open Forcing.Boolean in
example {B : Type} [CompleteBooleanAlgebra B] (U : Point B) {κ : Cardinal}
    (h : Forcing.BoundingValue Forcing.PartitionName Forcing.PartitionName
      (Forcing.leStar (B := B)) κ) :
    BoundAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) :=
  U.bound_at h

#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_exact
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_exact
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_exact
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_exact
#print axioms InfinitaryCombinatorics.Forcing.Boolean.single_step_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.long_consistent

open Forcing.Boolean in
example {B : Type} [CompleteBooleanAlgebra B] (U : Point B) {κ : Cardinal}
    (h : Forcing.MADValue B κ) :
    ADAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) :=
  U.ad_at h

#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_families_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_families
#print axioms InfinitaryCombinatorics.Forcing.Boolean.small_families_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_families_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.family_steps_consistent

open Forcing.Boolean in
example {B : Type} [CompleteBooleanAlgebra B] (U : Point B)
    {κ μ : Cardinal} {h : ℕ → ℕ} (v : Forcing.TailPair B (Forcing.caught h) κ μ) :
    LocBound_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName κ.ord)) ∧
    LocDom_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (ordName μ.ord)) :=
  U.caught_at v

#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_difference
#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_difference
#print axioms InfinitaryCombinatorics.Forcing.Boolean.iterated_difference
#print axioms InfinitaryCombinatorics.Forcing.Boolean.proper_difference_consistent

open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example : Consistent (YesMetaZFC.SetTheory.Theory.insert edGap YesMetaZFC.SetTheory.ZFC) :=
  ed_coordinates.2

#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_coordinates
#print axioms InfinitaryCombinatorics.Forcing.Boolean.large_indep_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.omega_gap_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.omega_ch_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.long_slalom_consistent

open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example : Consistent (YesMetaZFC.SetTheory.Theory.insert randomPredict YesMetaZFC.SetTheory.ZFC) :=
  random_prediction

#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_prediction
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_prediction
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mixed_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.single_ed_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.single_miller_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_long
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_long
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_two_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_two_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localizer_two_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mixed_loc_consistent

open Forcing.Boolean YesMetaZFC.SetTheory.Definitional.Project in
example : Consistent (YesMetaZFC.SetTheory.Theory.insert randomPredict groundBD) :=
  random_prediction_preserved

#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_bd_top
#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_bdc_consistent
#print axioms InfinitaryCombinatorics.Forcing.Boolean.random_prediction_preserved
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_joint
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_prediction_mad
#print axioms InfinitaryCombinatorics.Forcing.Boolean.step_consistent

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Consistent (YesMetaZFC.SetTheory.Theory.insert millerTwo ZFC) :=
  miller_concrete.1

example : Consistent (YesMetaZFC.SetTheory.Theory.insert mathiasTwo ZFC) :=
  mathias_concrete.1

#print axioms InfinitaryCombinatorics.CountableSupport.Values.derives_millerKeepsPBase
#print axioms InfinitaryCombinatorics.CountableSupport.Values.derives_millerJointForced
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildMiller := derives_buildMiller
example : Derives ZFC buildMathias := derives_buildMathias

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMiller
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathias
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildLocalization := derives_buildLocalization
example : Consistent (YesMetaZFC.SetTheory.Theory.insert localizerTwo ZFC) :=
  localization_concrete.1
example : Consistent (YesMetaZFC.SetTheory.Theory.insert longSlalom ZFC) :=
  localization_concrete.2

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalization
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildLaver := derives_buildLaver
example : Consistent (YesMetaZFC.SetTheory.Theory.insert laverTwo ZFC) :=
  laver_concrete.1
example : Consistent (YesMetaZFC.SetTheory.Theory.insert longBD ZFC) :=
  laver_concrete.2

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaver
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildSacks := derives_buildSacks
example : Derives ZFC buildSilver := derives_buildSilver
example : Consistent (YesMetaZFC.SetTheory.Theory.insert perfectTwo ZFC) := sacks_concrete.1
example : Consistent (YesMetaZFC.SetTheory.Theory.insert strictDC ZFC) := sacks_concrete.2
example : Consistent (YesMetaZFC.SetTheory.Theory.insert perfectTwo ZFC) := silver_concrete.1
example : Consistent (YesMetaZFC.SetTheory.Theory.insert strictDC ZFC) := silver_concrete.2

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacks
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilver
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC independentBounds := derives_independentBounds
example : Derives ZFC highBound := derives_highBound
example : Derives ZFC highReaping := derives_highReaping
example : Derives ZFC buildHechler := derives_buildHechler
example : Derives ZFC buildLaverFamilies := derives_buildLaverFamilies
example : Derives ZFC buildLocalizationFamilies := derives_buildLocalizationFamilies
example : Consistent familyTheory := hechler_concrete
example : Consistent familyTheory := laver_families_concrete
example : Consistent (YesMetaZFC.SetTheory.Theory.insert largeLocalizer familyTheory) :=
  localization_families_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_independentBounds
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_highReaping
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_highBound
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildHechler
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverFamilies
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalizationFamilies
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_families_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_families_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildED := derives_buildED
example : Derives ZFC buildAntiLocalization := derives_buildAntiLocalization
example : ∃ M : Structure.{1}, M.Models stemTheory := ed_model
example : ∃ M : Structure.{1}, M.Models stemTheory := antiLocalization_model
example : Consistent stemTheory := ed_concrete
example : Consistent stemTheory := antiLocalization_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildED
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiLocalization
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.antiLocalization_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.antiLocalization_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDDifference := derives_buildEDDifference
example : Derives ZFC buildAntiDifference := derives_buildAntiDifference
example : Consistent differenceTheory := ed_difference_concrete
example : Consistent differenceTheory := anti_difference_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.different_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.difference_at
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDDifference
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiDifference
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_difference_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_difference_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC antiClassification := derives_antiClassification
example : Derives ZFC buildEDWidths := derives_buildEDWidths
example : Derives ZFC buildAntiWidths := derives_buildAntiWidths
example : Consistent antiTheory := ed_widths_concrete
example : Consistent antiTheory := anti_widths_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.anti_to_diff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.diff_to_anti
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.anti_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_antiClassification
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.anti_identity
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.anti_successor
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDWidths
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiWidths
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_widths_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_widths_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC cofinalityLaws := derives_cofinalityLaws
example : Derives ZFC buildMillerDense := derives_buildMillerDense
example : Derives ZFC buildSacksDense := derives_buildSacksDense
example : Derives ZFC buildSilverDense := derives_buildSilverDense
example : Consistent millerDenseTheory := miller_dense_concrete
example : Consistent perfectDenseTheory := sacks_dense_concrete
example : Consistent perfectDenseTheory := silver_dense_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.read_bound
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.read_dom
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.read_split
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.ph_of_bound
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.ph_of_split
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_cofinalityLaws
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMillerDense
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksDense
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverDense
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_dense_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_dense_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_dense_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC localLaws := derives_localLaws
example : Derives ZFC buildLocalizationWidths := derives_buildLocalizationWidths
example : Consistent localWidthsTheory := localization_widths_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.local_to_local
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.loc_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.countable_localization
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.loc_spectrum
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_localLaws
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalizationWidths
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_widths_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_widths_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC finiteLaws := derives_finiteLaws
example : Derives ZFC buildLocalizationAll := derives_buildLocalizationAll
example : Consistent allLocalTheory := localization_all_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.finite_loc_bound
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.positive_loc_dom
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.zero_loc_dom
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_finiteLaws
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalizationAll
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_all_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_all_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDSeparated := derives_buildEDSeparated
example : Derives ZFC buildAntiSeparated := derives_buildAntiSeparated
example : Consistent separatedTheory := ed_separated_concrete
example : Consistent separatedTheory := anti_separated_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDSeparated
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiSeparated
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_separated_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_separated_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDSplit := derives_buildEDSplit
example : Derives ZFC buildAntiSplit := derives_buildAntiSplit
example : Consistent stemSplitTheory := ed_split_concrete
example : Consistent stemSplitTheory := anti_split_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.stem_split_read
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.stem_split_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDSplit
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiSplit
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_split_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_split_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDTight := derives_buildEDTight
example : Derives ZFC buildAntiTight := derives_buildAntiTight
example : Consistent stemTightTheory := ed_tight_concrete
example : Consistent stemTightTheory := anti_tight_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.stem_tight_read
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.stem_tight_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDTight
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiTight
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_tight_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_tight_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDCategory := derives_buildEDCategory
example : Derives ZFC buildAntiCategory := derives_buildAntiCategory
example : Consistent stemCategoryTheory := ed_category_concrete
example : Consistent stemCategoryTheory := anti_category_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.extend_result
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDCategory
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiCategory
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_category_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_category_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_category_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_category_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC InfinitaryCombinatorics.CountableSupport.BaireCategory.laws :=
  InfinitaryCombinatorics.CountableSupport.BaireCategory.derives_laws
example : Derives ZFC buildEDFour := derives_buildEDFour
example : Derives ZFC buildAntiFour := derives_buildAntiFour
example : Consistent stemFourTheory := ed_four_concrete
example : Consistent stemFourTheory := anti_four_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.category_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.realize_four
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_four_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_four_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC InfinitaryCombinatorics.CountableSupport.BaireCategory.identities :=
  InfinitaryCombinatorics.CountableSupport.BaireCategory.derives_identities
example : Derives ZFC buildHechlerCategory := derives_buildHechlerCategory
example : Consistent highCategoryTheory := hechler_category_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildHechlerCategory
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_category_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_category_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC localAdd := derives_localAdd
example : Derives ZFC buildLocalCategory := derives_buildLocalCategory
example : Consistent localCategoryTheory := localization_category_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.local_matches
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.loc_le_diff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_localAdd
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.to_base
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.local_category
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalCategory
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_category_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_category_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC localCof := derives_localCof

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.diff_to_local
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.hitting_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.cof_of_hits
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.cof_le_loc
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.loc_dom_exists_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_localCof
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC categoryEd := derives_categoryEd

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.difference_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.difference_values
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_categoryEd
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC categorySplitting := derives_categorySplitting
example : Derives ZFC buildMillerCategory := derives_buildMillerCategory
example : Derives ZFC buildSacksLower := derives_buildSacksLower
example : Derives ZFC buildSilverLower := derives_buildSilverLower
example : Derives ZFC buildLaverUpper := derives_buildLaverUpper
example : Derives ZFC buildMathiasUpper := derives_buildMathiasUpper
example : Derives ZFC buildEDMixed := derives_buildEDMixed
example : Derives ZFC buildAntiMixed := derives_buildAntiMixed
example : Derives ZFC buildHechlerWidths := derives_buildHechlerWidths

example : Consistent millerCategoryTheory := miller_category_concrete
example : Consistent perfectLowerTheory := sacks_lower_concrete
example : Consistent perfectLowerTheory := silver_lower_concrete
example : Consistent laverUpperTheory := laver_upper_concrete
example : Consistent mathiasUpperTheory := mathias_upper_concrete
example : Consistent mixedTheory := ed_mixed_concrete
example : Consistent mixedTheory := anti_mixed_concrete
example : Consistent hechlerWidthsTheory := hechler_widths_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_categorySplitting
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMillerCategory
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksLower
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverLower
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverUpper
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasUpper
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDMixed
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiMixed
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildHechlerWidths
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_category_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_lower_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_lower_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_upper_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_upper_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_mixed_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_mixed_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_widths_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC (CountableSupport.BaireCategory.keepsNonmeager CountableSupport.Miller.formula) :=
  CountableSupport.BaireCategory.derives_millerNonmeager
example : Derives ZFC buildMillerFour := derives_buildMillerFour
example : Consistent millerFourTheory := miller_four_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMillerFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_four_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC (CountableSupport.Narrow.sacks CountableSupport.Sacks.formula) :=
  CountableSupport.Sacks.derives_sacks_iteration
example : Derives ZFC buildSacksFour := derives_buildSacksFour
example : Consistent perfectFourTheory := sacks_four_concrete
example : Derives ZFC (CountableSupport.Narrow.sacks CountableSupport.Silver.formula) :=
  CountableSupport.Silver.derives_sacks_iteration
example : Derives ZFC buildSilverFour := derives_buildSilverFour
example : Consistent perfectFourTheory := silver_four_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_four_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_four_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC (CountableSupport.Narrow.forced CountableSupport.Laver.formula) :=
  CountableSupport.Laver.derives_laver_iteration
example : Derives ZFC (CountableSupport.Narrow.separated CountableSupport.Laver.formula) :=
  CountableSupport.Narrow.derives_separated _ CountableSupport.Laver.derives_laver_iteration
example : Derives ZFC buildLaverFour := derives_buildLaverFour
example : Consistent laverFourTheory := laver_four_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_four_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC (CountableSupport.Narrow.forced CountableSupport.Mathias.formula) :=
  CountableSupport.Mathias.derives_laver_iteration
example : Derives ZFC buildMathiasFour := derives_buildMathiasFour
example : Consistent mathiasFourTheory := mathias_four_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasFour
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_four_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_four_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC CountableSupport.BaireCategory.Pseudo.laws :=
  CountableSupport.BaireCategory.Pseudo.derives_laws
example : Derives ZFC buildLaverP := derives_buildLaverP
example : Derives ZFC buildMathiasP := derives_buildMathiasP
example : Consistent laverPTheory := laver_p_concrete
example : Consistent mathiasPTheory := mathias_p_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverP
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasP
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_p_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_p_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_p_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_p_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC CountableSupport.Laver.keepsSplitting :=
  CountableSupport.Laver.derives_splitting_iteration
example : Derives ZFC buildLaverSplit := derives_buildLaverSplit
example : Consistent laverSplitTheory := laver_split_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverSplit
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_split_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_split_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC
    (CountableSupport.Definable.properResult CountableSupport.Mathias.formula
      CountableSupport.Mathias.hTwo) := CountableSupport.Mathias.derives_distributivity
example : Derives ZFC buildMathiasDense := derives_buildMathiasDense
example : Consistent mathiasDenseTheory := mathias_dense_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.ph_gap
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasDense
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_dense_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_dense_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildMillerGroupwise := derives_buildMillerGroupwise
example : Consistent millerGroupwiseTheory := miller_groupwise_concrete

example : Derives ZFC buildLaverGroupwise := derives_buildLaverGroupwise
example : Consistent laverGroupwiseTheory := laver_groupwise_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.g_gap
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMillerGroupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_groupwise_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_groupwise_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverGroupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_groupwise_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_groupwise_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildMathiasGroupwise := derives_buildMathiasGroupwise
example : Consistent mathiasGroupwiseTheory := mathias_groupwise_concrete

example : Derives ZFC buildSacksGroupwise := derives_buildSacksGroupwise
example : Consistent perfectGroupwiseTheory := sacks_groupwise_concrete

example : Derives ZFC buildSilverGroupwise := derives_buildSilverGroupwise
example : Consistent perfectGroupwiseTheory := silver_groupwise_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.high_groupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.low_groupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasGroupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_groupwise_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_groupwise_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksGroupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_groupwise_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_groupwise_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverGroupwise
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_groupwise_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_groupwise_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildSilverReaping := derives_buildSilverReaping
example : Consistent silverReapingTheory := silver_reaping_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.silver_gap
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverReaping
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_reaping_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_reaping_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildSacksReaping := derives_buildSacksReaping
example : Consistent sacksReapingTheory := sacks_reaping_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.filter_of_pbase
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.small_point
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksReaping
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_reaping_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_reaping_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildSilverTight := derives_buildSilverTight
example : Consistent silverTightTheory := silver_tight_concrete

example : Derives ZFC buildSacksTight := derives_buildSacksTight
example : Consistent sacksTightTheory := sacks_tight_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.small_tight
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverTight
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_tight_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_tight_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksTight
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_tight_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_tight_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC nullLocalization := derives_nullLocalization
example : Derives ZFC cichonDiagram := derives_cichonDiagram

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.null_reductions
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.null_loc_iff
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.null_cross
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_nullLocalization
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_cichonDiagram
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildSacksDiagram := derives_buildSacksDiagram
example : Consistent sacksDiagramTheory := sacks_diagram_concrete

example : Derives ZFC buildSilverDiagram := derives_buildSilverDiagram
example : Consistent silverDiagramTheory := silver_diagram_concrete

example : Derives ZFC buildLocalizationDiagram := derives_buildLocalizationDiagram
example : Consistent localizationDiagramTheory := localization_diagram_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.constant_diagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSacksDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.sacks_diagram_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildSilverDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.silver_diagram_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLocalizationDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.localization_diagram_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC idealSplitting := derives_idealSplitting

example : Derives ZFC buildLaverNull := derives_buildLaverNull
example : Consistent laverNullTheory := laver_null_concrete

example : Derives ZFC buildMathiasDiagram := derives_buildMathiasDiagram
example : Consistent mathiasDiagramTheory := mathias_diagram_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_idealSplitting
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverNull
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_null_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_null_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMathiasDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.mathias_diagram_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildEDDiagram := derives_buildEDDiagram
example : Consistent mixedDiagramTheory := ed_diagram_concrete

example : Derives ZFC buildAntiDiagram := derives_buildAntiDiagram
example : Consistent mixedDiagramTheory := anti_diagram_concrete

example : Derives ZFC buildHechlerDiagram := derives_buildHechlerDiagram
example : Consistent hechlerDiagramTheory := hechler_diagram_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.stem_chart
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildEDDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.ed_diagram_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildAntiDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.anti_diagram_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildHechlerDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.hechler_diagram_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildMillerDiagram := derives_buildMillerDiagram
example : Consistent millerDiagramTheory := miller_diagram_concrete

example : Derives ZFC buildLaverDiagram := derives_buildLaverDiagram
example : Consistent laverDiagramTheory := laver_diagram_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.miller_diagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.laver_diagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildMillerDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.miller_diagram_concrete
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildLaverDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.laver_diagram_concrete
end

section
open Forcing.Boolean YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

example : Derives ZFC buildCohenDiagram := derives_buildCohenDiagram
example : Consistent cohenDiagramTheory := cohen_diagram_concrete

#print axioms InfinitaryCombinatorics.Forcing.Boolean.Iteration.matrix_chart
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_cohenConsequences
#print axioms InfinitaryCombinatorics.Forcing.Boolean.derives_buildCohenDiagram
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_diagram_model
#print axioms InfinitaryCombinatorics.Forcing.Boolean.cohen_diagram_concrete
end
