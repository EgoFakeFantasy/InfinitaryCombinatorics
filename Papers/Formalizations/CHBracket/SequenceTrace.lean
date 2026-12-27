import Formalizations.CHBracket.OriginalRows

/-!
# Traces on arbitrary sequences

For an arbitrary value y, the row is y if y is a subset of κ and is
empty otherwise. The trace therefore selects exactly the indices
whose values are members of the external measure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace ModelMeasure
variable {W : World} (d : ModelMeasure W κ)

def selected (f : Stage κ → Z) : Set (Stage κ) :=
  {i | ∃ A ∈ d.large, subsetCode A = f i}

theorem arbitraryTrace (k : K κ ∈ W.U) (c : W.omegaClosed)
    {f : Stage κ → Z} (h : graphOn f ∈ W.U) : subsetCode (d.selected f) ∈ W.U := by
  let C := d.source k c
  let p : Test 4 := .ex (.both (.edge 3 2 0) (.both (.allIn 0 (.mem 0 5)) (.mem 1 0)))
  let q := fun i j : Stage κ => f i ⊆ K κ ∧ idx j ∈ f i
  have test (i j : Stage κ) :
      p.eval W (Fin.cons (idx j) (Fin.cons (idx i) ![graphOn f,K κ])) ↔ q i j := by
    change (∃ y ∈ W.U, (idx i).pair y ∈ graphOn f ∧ (∀ z ∈ y, z ∈ K κ) ∧ idx j ∈ y) ↔ _
    constructor
    · rintro ⟨y,_,g,b,m⟩
      rw [← graphOn_iff.mp g] at b m
      exact ⟨fun _ a => b _ a,m⟩
    intro t
    have u := (graphOn_iff (f := f) (i := i)).mpr rfl
    exact ⟨_,(World.components h u).2,u,fun _ a => t.1 a,t.2⟩
  obtain ⟨R,r,e⟩ := C.table p ![graphOn f,K κ]
    (by intro i;fin_cases i <;> [exact h;exact k]) q test
  let v := fun i : Stage κ => {j | rowOf R i j}
  have m : seriesCode v ∈ W.U := World.series k k r id fun _ => entries
  have read (i j : Stage κ) : j ∈ v i ↔ f i ⊆ K κ ∧ idx j ∈ f i := e i j
  suffices d.selected f = {i | v i ∈ d.large} by rw [this]; exact d.amenable v m
  ext i
  constructor
  · rintro ⟨A,a,t⟩
    have z : v i = A := by
      ext j
      rw [read,← t,and_iff_right (code_subset _),mem_code]
    change v i ∈ d.large
    exact z.symm ▸ a
  intro a
  have l : f i ⊆ K κ := by
    by_contra b
    have z : v i = ∅ := Set.eq_empty_of_forall_notMem fun j t => b ((read _ _).mp t).1
    exact d.proper (z ▸ (show v i ∈ d.large from a))
  refine ⟨v i,a,ZFSet.ext fun x => ?_⟩
  constructor
  · intro t
    obtain ⟨j,rfl⟩ := entries.mp (code_subset _ t)
    exact ((read _ _).mp (mem_code.mp t)).2
  intro t
  obtain ⟨j,rfl⟩ := entries.mp (l t)
  exact mem_code.mpr ((read _ _).mpr ⟨l,t⟩)

end ModelMeasure

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
