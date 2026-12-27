import Formalizations.CHBracket.MeasureSentence
import Formalizations.CHBracket.GenericSeparation

/-!
# A single first-order strongly Ramsey sentence

Haoxuan Ye

The sentence is in the Project language of pure set theory. In the full
set universe it is equivalent to the subset-parameter definition using
actual elementary embeddings. It can also be read in other structures.
The equivalence with native large cardinals is asserted only for the
two canonical full universes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

section
variable (M : Structure.{1})

set_predicate StrongAt_d / strongAt_m (k) in M :=
  ⟪start_sat_l(k) ∧ ∀ A, A ⊆ k → ∃ U D,
    source_sat_l(U,k) ∧ A ∈ U ∧ measure_sat_l(k,U,D)⟫

set_predicate HasStrong_d / hasStrong_m () bound in M :=
  ⟪∃ k, strongAt_sat_l(k)⟫

end

theorem strong_at (k : Z) :
    StrongAt_d sets k ↔ ∃ κ : Cardinal.{0}, IsStronglyRamsey κ ∧ K κ = k := by
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨κ,u,rfl⟩ := (initial k).mp h
    refine ⟨κ,stronglyRamsey_iff_measure.mpr ⟨u,fun A s => ?_⟩,rfl⟩
    obtain ⟨U,D,b,a,t⟩ := f A (fun _ m => s m)
    obtain ⟨M,rfl⟩ := (source_iff _).mp b
    exact ⟨M,a,measure_of_predicate t⟩
  rintro ⟨κ,h,rfl⟩
  refine ⟨(initial _).mpr ⟨κ,h.1,rfl⟩,fun A s => ?_⟩
  obtain ⟨M,a,m,n⟩ := (stronglyRamsey_iff_measure.mp h).2 A (fun _ t => s _ t)
  exact ⟨_,_,(source_iff _).mpr ⟨M,rfl⟩,a,predicate_of_measure m n⟩

def hasStronglyRamsey : Sentence := ⟨hasStrong_m,hasStrong_m_freeClosed⟩

theorem sentence : sets.SatisfiesSentence hasStronglyRamsey ↔
    ∃ κ : Cardinal.{0}, IsStronglyRamsey κ := by
  rw [Object.at_env _ sets.nonempty.some]
  refine (hasStrong_sat_l sets sets_ext _).trans ⟨?_,?_⟩
  · rintro ⟨k,h⟩
    obtain ⟨κ,t,_⟩ := (strong_at k).mp h
    exact ⟨κ,t⟩
  rintro ⟨κ,h⟩
  exact ⟨_,(strong_at _).mpr ⟨κ,h,rfl⟩⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open Axiomatization CountableModels Constructible.Universe

abbrev strongTheory := add hasStronglyRamsey ZFC

theorem stronglyRamsey_sentence : V.{0}.SatisfiesSentence hasStronglyRamsey ↔
    ∃ κ : Cardinal.{0}, IsStronglyRamsey κ :=
  (Graph.sentence _).symm.trans Axiomatization.sentence

theorem ground_and_extensions (h : IsStronglyRamsey κ) : Extensions strongTheory :=
  extensions_of_supply (stronglyRamsey_iff_supply.mp h)
    (insert_model YesMetaZFC.Model.SmallGraph.sg_project_zfc
      (stronglyRamsey_sentence.mpr ⟨κ,h⟩))

theorem strong_answer (h : V.{0}.SatisfiesSentence hasStronglyRamsey) :
    Extensions strongTheory ∧ Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  obtain ⟨_,t⟩ := stronglyRamsey_sentence.mp h
  exact ⟨ground_and_extensions t,stronglyRamsey t⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
