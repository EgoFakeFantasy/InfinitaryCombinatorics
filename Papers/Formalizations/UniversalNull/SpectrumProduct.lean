import Formalizations.UniversalNull.ClosedMatchings
import Formalizations.UniversalNull.ProductPreservation
import Formalizations.UniversalNull.SplitCompletion
import Formalizations.UniversalNull.WeightedEnumeration
import Formalizations.UniversalNull.GuardLists
import Formalizations.UniversalNull.PaperExtension

/-! # Calculate the cardinal invariants in the product -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

/-! One set forcing, formed in the ambient universe with no cardinal
arithmetic assumption. Both side orders are fixed before taking the
regular-open completion. -/
section
open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]

abbrev SpectrumOrder : Type := SetForcing × LargeSide × SmallSide
abbrev SpectrumAlgebra := Completion SpectrumOrder

instance old_has_conditions : Nonempty SetForcing :=
  (Joint.nonempty fairLaw (room_of_cof (small_wide fairLaw).large)).map Joint.encode

def spectrumBoxes : Boxes SetAlgebra SpectrumAlgebra LargeSide SmallSide :=
  productBoxes SetForcing LargeSide SmallSide

theorem spectrum_uniform : spectrumBoxes.Uniform :=
  spectrumBoxes.uniform_old (PartialMatching.chain aleph0_le_continuum)
    (PartialMatching.chain le_rfl) small_side_size

theorem spectrum_indexed : IndexedSeparation SpectrumAlgebra (Set ℕ) :=
  spectrum_uniform.indexed small_side_size large_side_size

theorem spectrum_positive : PositiveArray SpectrumAlgebra GuardIndex :=
  spectrum_uniform.positive set_positive_array

theorem spectrum_names : ReadsEveryReal SpectrumAlgebra TagIndex :=
  spectrum_uniform.reads set_reads_all

theorem spectrum_size : #(CoverIndex × LargeSide × SmallSide) ≤ #CoverIndex := by
  have h : 𝔠 ≤ #CoverIndex := (small_wide fairLaw).big.trans_eq cover_size.symm
  exact bounded_prod h le_rfl (bounded_prod h large_side_size (small_side_size.trans h))

theorem spectrum_excludes : ExcludesCover SpectrumAlgebra CoverIndex :=
  spectrum_uniform.excludes spectrum_size cover_excluded

theorem spectrum_no_dom : NoDom SpectrumAlgebra CoverIndex :=
  spectrum_uniform.no_dom spectrum_size set_no_dom

theorem spectrum_no_listing : NoListing SpectrumAlgebra (Set ℕ) CoverIndex :=
  spectrum_positive.no_listing (Classical.choice guard_le_cover) spectrum_indexed

theorem Boxes.splits (f : Boxes C D S R) (h : SplitsBelow C) : SplitsBelow D := by
  intro x g
  obtain ⟨a,n,t,r,e⟩ := f.find g
  obtain ⟨b,c,u,v,i,j,d⟩ := h a n
  refine ⟨_,_,f.pos u t r,f.pos v t r,(f.step i le_rfl le_rfl).trans e,
    (f.step j le_rfl le_rfl).trans e,?_⟩
  apply bot_unique
  exact (inf_le_inf inf_le_left inf_le_left).trans (by
    rw [← InfHomClass.map_inf,d,BotHomClass.map_bot])

theorem spectrum_splits : SplitsBelow SpectrumAlgebra := spectrumBoxes.splits set_splits

end

/-! Witness the two upper bounds on the cardinalities of the old
label sets without any ambient continuum hypothesis. The larger
matching transports the same enumeration used for the positive array. -/
section
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

def firstNumbering : Numbering SpectrumAlgebra (Set ℕ) FirstIndex :=
  ((matchNumbering (Set ℕ) (le_refl ℵ₀) (aleph0_lt_aleph_one.trans_eq first_count.symm)).map
    (Product.snd LargeSide SmallSide).embed).map
      (Product.snd SetForcing (LargeSide × SmallSide)).embed

def secondNumbering : Numbering SpectrumAlgebra CoverIndex GuardIndex :=
  ((matchNumbering CoverIndex aleph0_le_continuum
    ((Order.lt_succ _).trans_eq guard_count.symm)).map
      (Product.fst LargeSide SmallSide).embed).map
        (Product.snd SetForcing (LargeSide × SmallSide)).embed

theorem spectrum_first_rows (U : Viewer SpectrumAlgebra) :
    ∃ R, LabelRows_d U.model (U.proj omegaPacket)
      (U.proj (labelsName SpectrumAlgebra (Set ℕ))) R := by
  obtain ⟨g,k⟩ := countable_rows first_count.le
  exact ⟨_,(firstNumbering.rows (g := g) k).internal (checkNat_separated _) U⟩

theorem spectrum_second_rows (U : Viewer SpectrumAlgebra) :
    ∃ R, LabelRows_d U.model (U.proj (labelsName SpectrumAlgebra (Set ℕ)))
      (U.proj (labelsName SpectrumAlgebra CoverIndex)) R := by
  obtain ⟨g,k⟩ := guard_lists
  exact ⟨_,(secondNumbering.rows k).internal (SeparatedNames.letter _ _) U⟩

end

/-! The small list, the positive array, the upper bound on the
continuum and the cover obstruction are all evaluated on the same
product completion. -/
section
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

theorem product_listed : Boolean.sentence SpectrumAlgebra listedWindow = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨F,s⟩ := spectrum_indexed.witness U
  obtain ⟨R,e⟩ := spectrum_first_rows U
  exact (listedWindow_sat_l U.model U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,R,s,e⟩

theorem product_guard : Boolean.sentence SpectrumAlgebra guardWindow = ⊤ :=
  guard_window_of spectrum_indexed spectrum_first_rows spectrum_positive

theorem product_height : Boolean.sentence SpectrumAlgebra heightWindow = ⊤ :=
  height_window_of (J := CoverIndex) spectrum_indexed spectrum_first_rows
    spectrum_second_rows tag_lists spectrum_names

theorem product_cover : Boolean.sentence SpectrumAlgebra coverWindow = ⊤ :=
  cover_window_of spectrum_indexed spectrum_no_listing spectrum_names spectrum_excludes

theorem ReflectedGround.product_measure (G : ReflectedGround SpectrumAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    measureGap (G.extension U) :=
  (measureGap_iff (G.extension_zfc g) (G.extension_wf U)).mpr
    (G.satisfies g spectrum_indexed.cardinal_values)

theorem ReflectedGround.product_minimum (G : ReflectedGround SpectrumAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).SatisfiesSentence minimumSpectrum := by
  obtain ⟨V,e,r,h⟩ := G.product_measure g
  have y := G.satisfies g product_cover
  have j := G.satisfies g product_height
  have s := G.satisfies g product_listed
  have a := G.satisfies g product_guard
  rw [← e] at y j s a ⊢
  exact r.window_spectrum (r.separation_iff.mp h) y j s a

theorem product_project_top : Boolean.sentence SpectrumAlgebra projectGap = ⊤ := by
  apply (top_iff_reflected _).mpr
  intro G U g
  obtain ⟨V,e,r,h⟩ := G.product_measure g
  rw [← e]
  exact r.project_spec.mpr (r.separation_iff.mp h).2

end

/-! The chart version, the original all-laws version and the
explicit three Hartogs numbers are witnessed together. The forcing
order is a set. There are no ambient arithmetic assumptions. -/
section
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

open InfinitaryCombinatorics.CountableSupport.Values

theorem product_minimum_top : Boolean.sentence SpectrumAlgebra minimumSpectrum = ⊤ :=
  (top_iff_reflected _).mpr fun G _ g => G.product_minimum g

theorem product_measure_top : Boolean.sentence SpectrumAlgebra measureSeparation = ⊤ :=
  measure_separation_of spectrum_names spectrum_no_dom product_minimum_top

theorem product_chart_top : Boolean.sentence SpectrumAlgebra separation = ⊤ :=
  chart_separation_of product_measure_top

theorem spectrum_forcing :
    ∃ (P : Type) (r : Preorder P), (⊤ : @Completion P r) ≠ ⊥ ∧
      Boolean.sentence (@Completion P r) projectGap = ⊤ ∧
      Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
      Boolean.sentence (@Completion P r) strictAdditivity = ⊤ ∧
      Boolean.sentence (@Completion P r) minimumSpectrum = ⊤ ∧
      Boolean.sentence (@Completion P r) measureSeparation = ⊤ ∧
      Boolean.sentence (@Completion P r) separation = ⊤ :=
  ⟨SpectrumOrder,inferInstance,spectrum_indexed.proper,product_project_top,
    spectrum_indexed.cardinal_values,spectrum_indexed.sentence_top,
    product_minimum_top,product_measure_top,product_chart_top⟩

def spectrumTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert measureSeparation
    (YesMetaZFC.SetTheory.Theory.insert separation
      (YesMetaZFC.SetTheory.Theory.insert minimumSpectrum projectTheory))

theorem ReflectedGround.product_theory (G : ReflectedGround SpectrumAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).Models spectrumTheory := by
  have z := G.extension_zfc g
  refine ⟨z.1,fun σ k => ?_⟩
  rcases k with rfl | rfl | rfl | rfl | k
  · exact G.satisfies g product_measure_top
  · exact G.satisfies g product_chart_top
  · exact G.satisfies g product_minimum_top
  · exact G.satisfies g product_project_top
  exact z.2 σ k

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
