import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Filter.Extension
import Formalizations.CHBracket.ObjectStatement
import Formalizations.CHBracket.World
import InfinitaryCombinatorics.InnerModel.PresentedSets

/-!
# Interpreting the ultrafilter in the graph universe

Each subset of the initial ordinal is a row. Each family of rows is
a set in the model. Maximality transfers by the complement criterion.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
namespace Measures
open Cubical Filter
open YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.FilterZF
variable {κ : Cardinal.{0}}

abbrev base (κ : Cardinal.{0}) := ordinals.val κ.ord
abbrev index (κ : Cardinal.{0}) : Presents (Stage κ) (base κ) := Presents.ordinal _

theorem point_iff (s : Set (Stage κ)) (i : Stage κ) :
    V.mem (ordinals.point i) (subset s) ↔ i ∈ s := (index κ).belongs s i

theorem code_iff (P : Set (Set (Stage κ))) (s : Set (Stage κ)) :
    V.mem (subset s) (family P) ↔ s ∈ P := by
  refine (mem_family P (subset s)).trans ?_
  exact ⟨fun ⟨t,h,e⟩ => (subset_inj e).symm ▸ h,fun h => ⟨s,h,rfl⟩⟩

theorem compl (s : Set (Stage κ)) (x) :
    V.mem x (subset sᶜ) ↔ V.mem x (base κ) ∧ ¬ V.mem x (subset s) := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := (mem_subset _ _).mp h
    exact ⟨ordinals.point_mem i,mt (point_iff s i).mp hi⟩
  rintro ⟨h,t⟩
  obtain ⟨i,rfl⟩ := ordinals.points h
  exact (point_iff _ _).mpr (mt (point_iff s i).mpr t)

theorem all_points (κ : Cardinal.{0}) :
    subset (Set.univ : Set (Stage κ)) = base κ := by
  refine zf.1.eq_of_same_members _ _ fun x => ⟨inOrdinal _ _,fun h => ?_⟩
  obtain ⟨i,rfl⟩ := ordinals.points h
  exact (point_iff _ _).mpr trivial

abbrev code (U : Ultrafilter (Stage κ)) := family (U : Filter (Stage κ)).sets

theorem filter (U : Ultrafilter (Stage κ)) : IsFilter_d (base κ) (code U) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A h
    obtain ⟨s,_,rfl⟩ := (mem_family _ _).mp h
    exact inOrdinal s
  · exact (all_points κ) ▸ (code_iff _ _).mpr (univ_mem (f := U.toFilter))
  · intro A B a ab b
    obtain ⟨s,hs,rfl⟩ := (mem_family _ _).mp a
    rw [← subset_row b] at ab ⊢
    exact (code_iff _ _).mpr (U.toFilter.sets_of_superset hs (inclusion_iff.mp ab))
  intro A B a b
  obtain ⟨s,hs,rfl⟩ := (mem_family _ _).mp a
  obtain ⟨t,ht,rfl⟩ := (mem_family _ _).mp b
  exact ⟨subset (s ∩ t),(code_iff _ _).mpr (U.toFilter.inter_sets hs ht),
    inclusion_iff.mpr inter_subset_left, inclusion_iff.mpr inter_subset_right⟩

theorem maximal (U : Ultrafilter (Stage κ)) : Maximal_d (base κ) (code U) := by
  refine maximal_of_decides_d (ZF.modelsKP zf) (filter U) ?_ ?_
  · intro A h
    obtain ⟨s,hs,rfl⟩ := (mem_family _ _).mp h
    obtain ⟨i,hi⟩ := nonempty_of_mem (f := U.toFilter) hs
    exact ⟨_,(point_iff _ _).mpr hi⟩
  intro A B a b
  let s := ordinals.row κ.ord A
  have e : subset s = A := subset_row a
  have e' : subset sᶜ = B := zf.1.eq_of_same_members _ _ fun x =>
    (compl s x).trans (by rw [e]; exact (b x).symm)
  rw [← e,← e']
  exact (U.mem_or_compl_mem s).imp (code_iff _ _).mpr (code_iff _ _).mpr

end Measures

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
