import Formalizations.CHBracket.CriticalSeed

/-!
# Completeness and normality from the seed

In the target the bound on the intersection is fixed, and the
diagonal test at κ quantifies only over the fixed indices. Both
arguments take a single graph in the source as a parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace CriticalSeed
variable {W : World} (C : CriticalSeed W κ)

theorem pair_at {R A : Z} (h : R ∈ W.U) (a : A ∈ W.U) {i : Stage κ}
    (e : (idx i).pair A ∈ R) : (idx i).pair (C.e.j A) ∈ C.e.j R := by
  have b := (C.e.edge (C.src i) a h).mp e
  rwa [C.fixed] at b

theorem complete (k : Stage κ) (v : Iio k → Set (Stage κ))
    (h : seq k (subsetCode ∘ v) ∈ W.U) (a : ∀ i, v i ∈ C.large) :
    (⋂ i, v i) ∈ C.large := by
  let R := seq k (subsetCode ∘ v)
  let p : Test 3 := .allIn 1 (.ex (.both (.edge 4 1 0) (.mem 2 0)))
  refine (C.value p ![idx k,R] (by intro i;fin_cases i <;> [exact C.src k;exact h])
    (⋂ i, v i) ?_).mpr ?_
  · intro j
    change (∀ z ∈ idx k, ∃ y ∈ W.U, z.pair y ∈ R ∧ idx j ∈ y) ↔ _
    rw [mem_iInter]
    constructor
    · intro l i
      obtain ⟨y,_,b,c⟩ := l (idx i.val) ((idx_lt _ _).mpr i.property)
      have e : subsetCode (v i) = y := (seq_iff (a := i) (f := subsetCode ∘ v)).mp b
      rw [← e] at c
      exact mem_code.mp c
    intro l z hz
    obtain ⟨i,rfl⟩ := below.mp hz
    exact ⟨_,(a i).1,(seq_iff (a := i) (f := subsetCode ∘ v)).mpr rfl,mem_code.mpr (l i)⟩
  change ∀ z ∈ C.e.j (idx k), ∃ y ∈ C.V.U, z.pair y ∈ C.e.j R ∧ K κ ∈ y
  rw [C.fixed]
  intro z hz
  obtain ⟨i,rfl⟩ := below.mp hz
  exact ⟨_,C.e.maps (a i).1,C.pair_at h (a i).1
    ((seq_iff (a := i) (f := subsetCode ∘ v)).mpr rfl),(a i).2⟩

theorem diagonal {v : Stage κ → Set (Stage κ)}
    (h : seriesCode v ∈ W.U) (t : ∀ i, v i ∈ C.large) :
    {j | ∀ i < j, j ∈ v i} ∈ C.large := by
  let p : Test 2 := .allIn 0 (.ex (.both (.edge 3 1 0) (.mem 2 0)))
  refine (C.value p ![seriesCode v] (by intro k;fin_cases k;exact h)
    {j | ∀ i < j, j ∈ v i} ?_).mpr ?_
  · intro j
    change (∀ z ∈ idx j, ∃ y ∈ W.U, z.pair y ∈ seriesCode v ∧ idx j ∈ y) ↔
      ∀ i < j, j ∈ v i
    constructor
    · intro l i hi
      obtain ⟨y,_,b,c⟩ := l (idx i) ((idx_lt _ _).mpr hi)
      rw [← series_entry.mp b] at c
      exact mem_code.mp c
    intro l z hz
    obtain ⟨i,rfl⟩ := below.mp hz
    exact ⟨_,(t i.val).1,series_entry.mpr rfl,mem_code.mpr (l _ i.property)⟩
  intro z hz
  obtain ⟨i,rfl⟩ := entries.mp (show z ∈ K κ from hz)
  exact ⟨_,C.e.maps (t i).1,C.pair_at h (t i).1 (series_entry.mpr rfl),(t i).2⟩

end CriticalSeed

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
