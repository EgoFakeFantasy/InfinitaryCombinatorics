import Formalizations.CHBracket.SetSequences
import Formalizations.CHBracket.NormalTrace

/-!
# The measure on the subsets belonging to the source

All graphs in the last three clauses must be in U. The measure itself
is quantified in the ambient structure. Weak amenability returns a
member of U, whereas the intersection clauses return members of D.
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

set_predicate Internal_d / internal_m (k U D) in M :=
  ⟪∀ A ∈ D, A ∈ U ∧ A ⊆ k⟫

set_predicate Filter_d / filter_m (k U D) in M :=
  ⟪k ∈ D ∧ (∀ A ∈ D, ∃ x ∈ A, x ∈ A) ∧
    (∀ A ∈ D, ∀ B ∈ U, B ⊆ k → A ⊆ B → B ∈ D) ∧
    (∀ A ∈ D, ∀ B ∈ D, ∃ C ∈ D, ∀ x, x ∈ C ↔ x ∈ A ∧ x ∈ B) ∧
    (∀ A ∈ U, A ⊆ k → A ∈ D ∨ ∃ B ∈ D, ∀ x, x ∈ B ↔ x ∈ k ∧ ¬ x ∈ A) ∧
    ∀ i ∈ k, ∀ A ∈ D, ¬ Formula.satisfies_isSingleton_iff(A,i)⟫

set_predicate Meet_d / meet_m (k I R C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ k ∧ ∀ i ∈ I, ∀ A, link_sat_l(R,i,A) → x ∈ A⟫

set_predicate Diagonal_d / diagonal_m (k R C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ k ∧ ∀ i ∈ x, ∀ A, link_sat_l(R,i,A) → x ∈ A⟫

set_predicate Selection_d / selection_m (k R D C) in M :=
  ⟪∀ i, i ∈ C ↔ i ∈ k ∧ ∃ A ∈ D, link_sat_l(R,i,A)⟫

set_predicate Completeness_d / completeness_m (k U D) in M :=
  ⟪∀ a ∈ k, ∀ R ∈ U, sequence_sat_l(a,R) → into_sat_l(a,R,D) →
    ∃ C ∈ D, meet_sat_l(k,a,R,C)⟫

set_predicate Normal_d / normal_m (k U D) in M :=
  ⟪∀ R ∈ U, sequence_sat_l(k,R) → into_sat_l(k,R,D) → ∃ C ∈ D, diagonal_sat_l(k,R,C)⟫

set_predicate Subsets_d / subsets_m (k I R) in M :=
  ⟪∀ i ∈ I, ∀ A, link_sat_l(R,i,A) → A ⊆ k⟫

set_predicate Amenable_d / amenable_m (k U D) in M :=
  ⟪∀ R ∈ U, sequence_sat_l(k,R) → subsets_sat_l(k,k,R) →
    ∃ C ∈ U, selection_sat_l(k,R,D,C)⟫

set_predicate Measure_d / measure_m (k U D) in M :=
  ⟪internal_sat_l(k,U,D) ∧ filter_sat_l(k,U,D) ∧ completeness_sat_l(k,U,D) ∧
    amenable_sat_l(k,U,D) ∧ normal_sat_l(k,U,D)⟫

end

variable {κ : Cardinal.{0}}

def decode (κ : Cardinal.{0}) (x : Z) := {i : Stage κ | idx i ∈ x}

theorem restore {x : Z} (s : x ⊆ K κ) : subsetCode (decode κ x) = x := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := entries.mp (code_subset _ h)
    exact mem_code.mp h
  intro h
  obtain ⟨i,rfl⟩ := entries.mp (s h)
  exact mem_code.mpr h

theorem code_inj : Function.Injective (subsetCode (κ := κ)) := by
  intro a b h
  exact Set.ext fun i => by rw [← mem_code,← mem_code,h]

def family (L : Set (Set (Stage κ))) : Z := ZFSet.range fun A : L => subsetCode A.val

theorem family_iff {L : Set (Set (Stage κ))} {x : Z} :
    x ∈ family L ↔ ∃ A ∈ L, subsetCode A = x := by
  rw [family,ZFSet.mem_range]
  exact ⟨fun ⟨A,e⟩ => ⟨_,A.property,e⟩,fun ⟨_,m,e⟩ => ⟨⟨_,m⟩,e⟩⟩

theorem large_iff {L : Set (Set (Stage κ))} {A : Set (Stage κ)} :
    subsetCode A ∈ family L ↔ A ∈ L := by
  rw [family_iff]
  exact ⟨fun ⟨_,m,e⟩ => code_inj e ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem sub_iff {A B : Set (Stage κ)} :
    (∀ x ∈ subsetCode A, x ∈ subsetCode B) ↔ A ⊆ B := by
  refine ⟨fun h i m => mem_code.mp (h _ (mem_code.mpr m)),?_⟩
  intro h z m
  obtain ⟨i,rfl⟩ := entries.mp (code_subset _ m)
  exact mem_code.mpr (h (mem_code.mp m))

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
