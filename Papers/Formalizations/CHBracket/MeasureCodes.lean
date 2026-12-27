import Formalizations.CHBracket.MeasurePredicates

/-!
# Extensional calculations for sequences and their intersections
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

variable {κ : Cardinal.{0}} {I : Type} {a R : Z}

theorem identify (C : Z) (P : Z → Prop) (S : Set (Stage κ)) (e : ∀ i, P (idx i) ↔ i ∈ S) :
    (∀ x, x ∈ C ↔ x ∈ K κ ∧ P x) ↔ C = subsetCode S := by
  have t (x : Z) : x ∈ subsetCode S ↔ x ∈ K κ ∧ P x := by
    refine ⟨fun h => ⟨code_subset _ h,?_⟩,fun h => ?_⟩
    · obtain ⟨i,rfl⟩ := entries.mp (code_subset _ h)
      exact (e i).mpr (mem_code.mp h)
    obtain ⟨i,rfl⟩ := entries.mp h.1
    exact mem_code.mpr ((e i).mp h.2)
  exact ⟨fun h => ZFSet.ext fun x => (h x).trans (t x).symm,fun h => h.symm ▸ t⟩

theorem inter_iff (A B : Set (Stage κ)) (C : Z) :
    (∀ x, x ∈ C ↔ x ∈ subsetCode A ∧ x ∈ subsetCode B) ↔ C = subsetCode (A ∩ B) := by
  have k (x : Z) : x ∈ subsetCode (A ∩ B) ↔ x ∈ subsetCode A ∧ x ∈ subsetCode B := by
    by_cases h : x ∈ K κ
    · obtain ⟨i,rfl⟩ := entries.mp h
      simp only [mem_code,mem_inter_iff]
    exact iff_of_false (fun m => h (code_subset _ m)) fun m => h (code_subset _ m.1)
  exact ⟨fun h => ZFSet.ext fun x => (h x).trans (k x).symm,fun h => h.symm ▸ k⟩

theorem complement_iff (A : Set (Stage κ)) (C : Z) :
    (∀ x, x ∈ C ↔ x ∈ K κ ∧ x ∉ subsetCode A) ↔ C = subsetCode Aᶜ :=
  identify _ _ _ fun _ => not_congr mem_code

theorem singleton_iff (A : Set (Stage κ)) (i : Stage κ) :
    sets.IsSingletonOf (subsetCode A) (idx i) ↔ A = {i} := by
  constructor
  · intro h
    exact Set.ext fun j => mem_code.symm.trans ((h _).trans idx_inj.eq_iff)
  rintro rfl x
  constructor
  · intro m
    obtain ⟨j,rfl⟩ := entries.mp (code_subset _ m)
    exact idx_inj.eq_iff.mpr (mem_code.mp m)
  rintro rfl
  exact mem_code.mpr (mem_singleton _)

namespace Listing
variable (l : Listing I a)

theorem read_subsets (g : I → Z) :
    Subsets_d sets (K κ) a (l.code g) ↔ ∀ i, g i ⊆ K κ := by
  refine ⟨fun h i _ t => h _ (l.here i) _ ((l.edge g i _).mpr rfl) _ t,?_⟩
  intro h x hx y m z t
  obtain ⟨i,rfl⟩ := (l.mem _).mp hx
  obtain rfl := (l.edge _ _ _).mp m
  exact h _ t

theorem read (s : Sequence_d sets a R) (t : Subsets_d sets (K κ) a R) :
    ∃ v : I → Set (Stage κ), l.code (subsetCode ∘ v) = R := by
  obtain ⟨g,rfl⟩ := l.recover s
  exact ⟨decode κ ∘ g,congrArg l.code (funext fun i => restore ((l.read_subsets _).mp t i))⟩

theorem from_large {L : Set (Set (Stage κ))} (s : Sequence_d sets a R)
    (t : Into_d sets a R (family L)) :
    ∃ v : I → Set (Stage κ), l.code (subsetCode ∘ v) = R ∧ ∀ i, v i ∈ L := by
  obtain ⟨g,rfl⟩ := l.recover s
  choose v h k using fun i => family_iff.mp ((l.into _ _).mp t i)
  exact ⟨v,congrArg l.code (funext k),h⟩

theorem into_large {L : Set (Set (Stage κ))} {v : I → Set (Stage κ)} (t : ∀ i, v i ∈ L) :
    Into_d sets a (l.code (subsetCode ∘ v)) (family L) :=
  (l.into _ _).mpr fun i => large_iff.mpr (t i)

theorem meet (v : I → Set (Stage κ)) (C : Z) :
    Meet_d sets (K κ) a (l.code (subsetCode ∘ v)) C ↔ C = subsetCode (⋂ i, v i) := by
  unfold Meet_d
  apply identify
  intro i
  rw [Set.mem_iInter]
  refine ⟨fun h j => mem_code.mp (h _ (l.here j) _ ((l.edge _ _ _).mpr rfl)),?_⟩
  intro h x hx A t
  obtain ⟨j,rfl⟩ := (l.mem _).mp hx
  obtain rfl := (l.edge _ _ _).mp t
  exact mem_code.mpr (h j)

end Listing

theorem diagonal_iff (v : Stage κ → Set (Stage κ)) (C : Z) :
    Diagonal_d sets (K κ) (seriesCode v) C ↔ C = subsetCode {j | ∀ i < j, j ∈ v i} := by
  unfold Diagonal_d
  apply identify
  intro j
  have t := (full κ).edge (subsetCode ∘ v)
  refine ⟨fun h i p => mem_code.mp (h _ ((idx_lt _ _).mpr p) _ ((t i _).mpr rfl)),?_⟩
  intro h x hx A m
  obtain ⟨i,rfl⟩ := below.mp hx
  obtain rfl := (t i.val _).mp m
  exact mem_code.mpr (h _ i.property)

theorem selection_iff (v : Stage κ → Set (Stage κ)) (L : Set (Set (Stage κ))) (C : Z) :
    Selection_d sets (K κ) (seriesCode v) (family L) C ↔ C = subsetCode {i | v i ∈ L} := by
  unfold Selection_d
  apply identify
  intro i
  have t := (full κ).edge (subsetCode ∘ v) i
  refine ⟨?_,fun m => ⟨_,large_iff.mpr m,(t _).mpr rfl⟩⟩
  rintro ⟨x,h,p⟩
  obtain rfl := (t x).mp p
  exact large_iff.mp h

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
