import Formalizations.UniversalNull.TagEnumeration

/-! A single sentence keeps the three ground index sets together
with their witnesses. It also excludes every relation with all rows
universally null and total union equal to the Cantor space. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

section
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate CoverWindow_d / coverWindow_m () bound in M using J :=
  ⟪∃ w P C E D L A z o d t I F K T R,
    StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(K,I) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(P,T) ∧
    LabelRows_d(K,T,R) ∧
    ∀ G, UniversalRows_d(w,P,C,E,D,L,A,z,o,d,K,G) →
      ¬ (∀ x ∈ P, ∃ i ∈ K, EdgeRel_d(G,i,x))⟫
end

def coverWindow : Sentence := ⟨coverWindow_m,coverWindow_m_freeClosed⟩

theorem cover_window_of {B : Type} [CompleteBooleanAlgebra B]
    (index : IndexedSeparation B (Set ℕ))
    (separate : NoListing B (Set ℕ) CoverIndex)
    (all : ReadsEveryReal B TagIndex) (out : ExcludesCover B CoverIndex) :
    Boolean.sentence B coverWindow = ⊤ := by
  obtain ⟨g,s⟩ := tag_lists
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨F,w⟩ := index.witness U
  exact (coverWindow_sat_l (Viewer.modelPair U) U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,_,_,_,w,separate.internal U,all.internal U,
      Viewer.pair_table U s,fun G => out.internal U G⟩

theorem set_cover_window : Boolean.sentence SetAlgebra coverWindow = ⊤ :=
  cover_window_of set_indexed set_no_listing set_reads_all cover_excluded

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
