import Formalizations.CHBracket.MeasureRecognition

/-!
# Coding each measure by a set of sets in the ambient universe
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

variable {κ : Cardinal.{0}} {W : World}

theorem internal_sets (m : ModelMeasure W κ) : Internal_d sets (K κ) W.U (family m.large) := by
  intro x h
  obtain ⟨A,t,rfl⟩ := family_iff.mp h
  exact ⟨m.internal A t,fun _ r => code_subset A r⟩

theorem filter_sets (m : ModelMeasure W κ) : Filter_d sets (K κ) W.U (family m.large) := by
  refine ⟨code_all ▸ large_iff.mpr m.total,?_,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨A,t,rfl⟩ := family_iff.mp h
    obtain ⟨i,u⟩ := Set.ne_empty_iff_nonempty.mp (show A ≠ ∅ from fun e => m.proper (e ▸ t))
    exact ⟨_,mem_code.mpr u,mem_code.mpr u⟩
  · intro x h y k s r
    obtain ⟨A,t,rfl⟩ := family_iff.mp h
    have b := restore (κ := κ) (x := y) (fun _ u => s _ u)
    have v : decode κ y ∈ m.large := m.mono A t _ (b.symm ▸ k)
      (fun i hi => r _ (mem_code.mpr hi))
    exact b ▸ large_iff.mpr v
  · intro x h y k
    obtain ⟨A,t,rfl⟩ := family_iff.mp h
    obtain ⟨B,u,rfl⟩ := family_iff.mp k
    exact ⟨_,large_iff.mpr (m.inter _ t _ u),(inter_iff _ _ _).mpr rfl⟩
  · intro x h s
    have b := restore (κ := κ) (x := x) (fun _ u => s _ u)
    rcases m.ultra (decode κ x) (b.symm ▸ h) with t|t
    · exact .inl (b ▸ large_iff.mpr t)
    exact .inr ⟨_,large_iff.mpr t,by
      have a := (complement_iff (decode κ x) _).mpr rfl
      rw [b] at a
      exact a⟩
  intro x hx y h t
  obtain ⟨i,rfl⟩ := entries.mp hx
  obtain ⟨A,k,rfl⟩ := family_iff.mp h
  exact m.free i ((singleton_iff _ _).mp t ▸ k)

theorem predicate_of_measure (m : ModelMeasure W κ) (n : m.Normal) :
    Measure_d sets (K κ) W.U (family m.large) := by
  refine ⟨internal_sets m,filter_sets m,?_,?_,?_⟩
  · intro a ha R u s t
    obtain ⟨i,rfl⟩ := entries.mp ha
    obtain ⟨v,rfl,k⟩ := (segment i).from_large s t
    exact ⟨_,large_iff.mpr (m.complete i v u k),((segment i).meet v _).mpr rfl⟩
  · intro R u s t
    obtain ⟨v,rfl⟩ := (full κ).read s t
    exact ⟨_,m.amenable v u,(selection_iff _ _ _).mpr rfl⟩
  intro R u s t
  obtain ⟨v,rfl,k⟩ := (full κ).from_large s t
  exact ⟨_,large_iff.mpr (n v u k),(diagonal_iff v _).mpr rfl⟩

theorem measure_iff (W : World) :
    (∃ D, Measure_d sets (K κ) W.U D) ↔ ∃ m : ModelMeasure W κ, m.Normal :=
  ⟨fun ⟨_,p⟩ => measure_of_predicate p,fun ⟨_,n⟩ => ⟨_,predicate_of_measure _ n⟩⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
