import Formalizations.CHBracket.MeasureCodes

/-!
# Recognizing internally normal weakly amenable measures

Every quantifier over a sequence on the object side ranges over
graphs in the very same source. Intersections of empty sequences
are taken relative to the underlying cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

variable {κ : Cardinal.{0}} {W : World} {D : Z}

theorem internal_family (h : Internal_d sets (K κ) W.U D) :
    family {A : Set (Stage κ) | subsetCode A ∈ D} = D := by
  apply ZFSet.ext
  intro x
  rw [family_iff]
  refine ⟨fun ⟨A,t,e⟩ => e ▸ (show subsetCode A ∈ D from t),fun m => ?_⟩
  have r := restore (κ := κ) (x := x) (fun _ t => (h x m).2 _ t)
  exact ⟨_,show subsetCode (decode κ x) ∈ D from r.symm ▸ m,r⟩

theorem measured (L : Set (Set (Stage κ))) (h : Measure_d sets (K κ) W.U (family L)) :
    ∃ m : ModelMeasure W κ, m.large = L ∧ m.Normal := by
  obtain ⟨b,⟨total,proper,mono,inter,ultra,free⟩,cm,am,nm⟩ := h
  have d (A) (t : A ∈ L) : subsetCode A ∈ W.U := (b _ (large_iff.mpr t)).1
  have p : ∅ ∉ L := by
    intro t
    obtain ⟨x,k,_⟩ := proper _ (large_iff.mpr t)
    obtain ⟨i,rfl⟩ := entries.mp (code_subset _ k)
    exact mem_code.mp k
  have a : Set.univ ∈ L := large_iff.mp (by rw [code_all];exact total)
  have m (A) (t : A ∈ L) (B) (u : subsetCode B ∈ W.U) (s : A ⊆ B) : B ∈ L :=
    large_iff.mp (mono _ (large_iff.mpr t) _ u (fun _ k => code_subset _ k) (sub_iff.mpr s))
  have r (A) (t : A ∈ L) (B) (u : B ∈ L) : A ∩ B ∈ L := by
    obtain ⟨C,k,e⟩ := inter _ (large_iff.mpr t) _ (large_iff.mpr u)
    obtain rfl := (inter_iff A B C).mp e
    exact large_iff.mp k
  have v (A : Set (Stage κ)) (t : subsetCode A ∈ W.U) : A ∈ L ∨ Aᶜ ∈ L := by
    rcases ultra _ t (fun _ k => code_subset _ k) with s|⟨B,u,e⟩
    · exact .inl (large_iff.mp s)
    exact .inr (large_iff.mp ((complement_iff _ _).mp e ▸ u))
  have f (i : Stage κ) : {i} ∉ L := fun t =>
    free _ (entry i) _ (large_iff.mpr t) ((singleton_iff _ _).mpr rfl)
  have c (i : Stage κ) (v : Iio i → Set (Stage κ))
      (k : seq i (subsetCode ∘ v) ∈ W.U) (q : ∀ j, v j ∈ L) : (⋂ j, v j) ∈ L := by
    obtain ⟨C,t,e⟩ := cm _ (entry i) _ k ((segment i).reads _) ((segment i).into_large q)
    exact large_iff.mp (((segment i).meet v C).mp e ▸ t)
  have w (v : Stage κ → Set (Stage κ)) (k : seriesCode v ∈ W.U) :
      subsetCode {i | v i ∈ L} ∈ W.U := by
    have s := ((full κ).read_subsets (κ := κ) (subsetCode ∘ v)).mpr
      (fun i => code_subset (v i))
    obtain ⟨C,t,e⟩ := am _ k ((full κ).reads (subsetCode ∘ v)) s
    exact (selection_iff v L C).mp e ▸ t
  refine ⟨⟨L,d,p,a,m,r,v,f,c,w⟩,rfl,?_⟩
  intro v k q
  obtain ⟨C,t,e⟩ := nm _ k ((full κ).reads (subsetCode ∘ v))
    ((full κ).into_large (L := L) (v := v) q)
  exact large_iff.mp ((diagonal_iff v C).mp e ▸ t)

theorem measure_of_predicate (h : Measure_d sets (K κ) W.U D) :
    ∃ m : ModelMeasure W κ, m.Normal := by
  have s := measured _ (show Measure_d sets (K κ) W.U
    (family {A : Set (Stage κ) | subsetCode A ∈ D}) from (internal_family h.1).symm ▸ h)
  exact ⟨s.choose,s.choose_spec.2⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
