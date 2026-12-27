import Formalizations.CHBracket.StrongWitness

/-!
# Question 10.1 over the three standard backgrounds

These consequences use first-order consistency of the strongly
Ramsey theory alone. The sharp two-color bound and omission of a
residue class are decided in opposite ways at the same continuum.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

theorem relative_thin (h : Consistent strongTheory) :
    ∃ N : Structure.{1}, Setting N ∧ N.SatisfiesSentence twoColors ∧
      ¬ N.SatisfiesSentence Object.strong := by
  obtain ⟨_,N,_,_,_,m⟩ := relative_extension h
  obtain ⟨z,t⟩ := negative_iff.mp m
  obtain ⟨c,f⟩ := (both_iff _ _).mp t
  have zf := ZFC.models_zf_l z
  have thin := (Unordered.finite_at zf).mp f
  exact ⟨N,setting_of z c,thin,finite_forbids zf thin⟩

theorem relative_pairs (h : Consistent strongTheory) :
    Splits (add continuumTwo ZFC) Unordered.strong ∧
    Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Splits ZFC Unordered.question := by
  obtain ⟨N,n,_,neg⟩ := relative_thin h
  exact Unordered.from_models ⟨N,n,neg⟩

theorem relative_relations (h : Consistent strongTheory) :
    Splits (add continuumTwo ZFC) Object.strong ∧ Splits (add notCH ZFC) Object.strong ∧
    Splits ZFC Object.question ∧ Splits ZFC equivalence := by
  obtain ⟨N,n,_,neg⟩ := relative_thin h
  obtain ⟨a,b,c⟩ := split_theories ⟨N,n,neg⟩
  exact ⟨a,b,c,equivalence_models ⟨N,n,neg⟩⟩

theorem relative_sharp (h : Consistent strongTheory) :
    Consistent Unordered.countertheory ∧
      Splits common Unordered.finite ∧ Splits common Unordered.missingClass := by
  obtain ⟨_,N,_,_,_,neg⟩ := relative_extension h
  obtain ⟨Y,pos,full⟩ := positive_model_exists
  have a : N.Models common := ⟨neg.1,fun _ k => neg.2 _ (.inr (.inr (.inr (.inr (.inr k)))))⟩
  have b : Y.Models common := ⟨pos.1,fun _ k => pos.2 _ (.inr (.inr k))⟩
  have z := ZFC.models_zf_l (positive_iff.mp pos).1
  have fail : ¬ Y.SatisfiesSentence Unordered.missingClass :=
    fun t => Unordered.excludes_spectrum z t full
  exact ⟨Unordered.counter_of_model (relative_thin h),
    split_of_models a b (neg.2 _ (.inr (.inr (.inr (.inl rfl)))))
      (fun t => fail (Unordered.misses_at z t)),
    split_of_models a b (neg.2 _ (.inr (.inl rfl))) fail⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
