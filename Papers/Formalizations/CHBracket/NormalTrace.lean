import Formalizations.CHBracket.NormalFamily

/-!
# Weak amenability on the collapsed source

Applying weak amenability to the range of a sequence is enough.
Pull back the selected values by the collapse and read off the set of
indices from the original sequence in the transitive source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

theorem World.intersection_mem {W : World} {A B : Set (Stage κ)}
    (a : K κ ∈ W.U) (s : subsetCode A ∈ W.U) (t : subsetCode B ∈ W.U) :
    subsetCode (A ∩ B) ∈ W.U := by
  refine section_of a (.both (.mem 0 1) (.mem 0 2)) ![subsetCode A,subsetCode B]
    (by intro k;fin_cases k <;> [exact s;exact t]) _ ?_
  exact fun _ => and_congr mem_code mem_code

theorem code_all : subsetCode (Set.univ : Set (Stage κ)) = K κ := by
  apply ZFSet.ext
  intro x
  refine ⟨fun a => code_subset _ a,fun h => ?_⟩
  obtain ⟨i,rfl⟩ := entries.mp h
  exact mem_code.mpr (mem_univ i)

namespace NormalFamily
variable {V : World} {M : Part V} (d : NormalFamily M.X κ)

def internal : Set (Set (Stage κ)) := {A | subsetCode A ∈ M.W.U ∧ A ∈ d.F}

theorem total (s : M.Indexed κ) (u : ℵ₀ < κ) : Set.univ ∈ d.internal := by
  have a : subsetCode (Set.univ : Set (Stage κ)) ∈ M.W.U := code_all.symm ▸ s.contains
  exact ⟨a,(d.decides _ (s.original (code_subset _) a)).resolve_right
    (by rw [compl_univ];exact d.proper u)⟩

theorem trace (s : M.Indexed κ) {v : Stage κ → Set (Stage κ)}
    (h : seriesCode v ∈ M.W.U) :
    subsetCode {i | v i ∈ d.internal} ∈ M.W.U := by
  let A := filteredPart d.F (familyCode v)
  have m : A ∈ M.X := d.amenable _ (s.family_original h)
    ⟨fun i => subsetCode (v i),s.original_series h,rfl⟩
  have e (i : Stage κ) : subsetCode (v i) ∈ M.col A ↔ v i ∈ d.internal := by
    have a := World.row_mem h i
    have t := M.member_iff (b := A) (s.original (code_subset _) a)
    rw [s.fixedK (code_subset _)] at t
    rw [t]
    unfold A filteredPart
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,B,b,l⟩
      exact ⟨a,subsetCode_inj l ▸ b⟩
    exact fun k => ⟨ZFSet.mem_range.mpr ⟨i,rfl⟩,_,k.2,rfl⟩
  refine World.section_of s.contains (.exIn 1 (.edge 3 1 0)) ![M.col A,seriesCode v]
    (by intro k;fin_cases k <;> [exact M.hit m; exact h]) _ ?_
  intro i
  change (∃ y ∈ M.col A, (idx i).pair y ∈ seriesCode v) ↔ v i ∈ d.internal
  simp only [series_entry]
  exact ⟨fun ⟨_,a,b⟩ => (e i).mp (b.symm ▸ a),fun g => ⟨_,(e i).mpr g,rfl⟩⟩

theorem normal (s : M.Indexed κ) {v : Stage κ → Set (Stage κ)}
    (h : seriesCode v ∈ M.W.U) (t : ∀ i, v i ∈ d.internal) :
    {j | ∀ i < j, j ∈ v i} ∈ d.internal := by
  refine ⟨?_,d.diagonal v (s.original_series h) (fun i => (t i).2)⟩
  refine World.section_of s.contains (.allIn 0 (.ex (.both (.edge 3 1 0) (.mem 2 0))))
    ![seriesCode v] (by intro k;fin_cases k;exact h) _ ?_
  intro j
  change (∀ z ∈ idx j, ∃ y ∈ M.W.U, z.pair y ∈ seriesCode v ∧ idx j ∈ y) ↔
    ∀ i < j, j ∈ v i
  constructor
  · intro l i hi
    obtain ⟨y,_,b,c⟩ := l (idx i) ((idx_lt _ _).mpr hi)
    rw [← series_entry.mp b] at c
    exact mem_code.mp c
  intro l z hz
  obtain ⟨i,rfl⟩ := below.mp hz
  exact ⟨_,(t i.val).1,series_entry.mpr rfl,mem_code.mpr (l _ i.property)⟩

end NormalFamily

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
