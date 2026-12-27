import Formalizations.CHBracket.PartSeries

/-!
# The range of an internal sequence

The range has an actual surjection from the index ordinal in the
elementary submodel. This will be the family to which the weak
amenability clause for families of size at most κ is applied.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

def familyCode (v : Stage κ → Set (Stage κ)) := ZFSet.range fun i => subsetCode (v i)

theorem family_entry {v : Stage κ → Set (Stage κ)} {x} :
    x ∈ familyCode v ↔ ∃ i ∈ K κ, ZFSet.pair i x ∈ seriesCode v := by
  rw [familyCode,ZFSet.mem_range,exK]
  simp only [series_entry]

theorem World.family_mem {W : World} {v : Stage κ → Set (Stage κ)}
    (a : K κ ∈ W.U) (h : seriesCode v ∈ W.U) : familyCode v ∈ W.U := by
  refine cut (union (union h)) (.exIn 1 (.edge 3 0 1)) ![K κ,seriesCode v]
    (by intro i;fin_cases i <;> [exact a;exact h]) ?_
  intro x
  rw [family_entry]
  exact ⟨fun t => ⟨by obtain ⟨_,_,l⟩ := t;exact (projections l).2,t⟩,fun t => t.2⟩

theorem Part.Indexed.family_original {V : World} {M : Part V} (s : M.Indexed κ)
    {v : Stage κ → Set (Stage κ)} (h : seriesCode v ∈ M.W.U) : familyCode v ∈ M.X := by
  have a := World.family_mem s.contains h
  let p : Test 3 := .all (.equiv (.mem 0 1) (.exIn 2 (.edge 4 0 1)))
  have z : ∀ x ∈ V.U, x ∈ M.inv (familyCode v) ↔
      ∃ i ∈ M.inv (K κ), ZFSet.pair i x ∈ M.inv (seriesCode v) :=
    (M.uncollapse.iff p ![familyCode v,K κ,seriesCode v]
      (by intro i;fin_cases i <;> [exact a;exact s.contains;exact h])).mp fun _ _ => family_entry
  rw [s.imageK,s.series_image h] at z
  have l := M.inv_mem a
  have t : M.inv (familyCode v) = familyCode v := by
    apply ZFSet.ext
    intro x
    constructor
    · exact fun e => family_entry.mpr ((z x (World.down (M.subset l) e)).mp e)
    intro e
    obtain ⟨i,_,u⟩ := family_entry.mp e
    exact (z x (World.components (M.subset (s.original_series h)) u).2).mpr (family_entry.mp e)
  rwa [t] at l

/-- A surjection from the index ordinal whose graph belongs to the submodel. -/
def indexedIn (κ : Cardinal.{0}) (X A : Z) :=
  ∃ f : Stage κ → Z, ZFSet.range (fun i => ZFSet.pair (idx i) (f i)) ∈ X ∧
    A = ZFSet.range f

theorem subsetCode_inj : Function.Injective (subsetCode (κ := κ)) := by
  intro A B e
  ext i
  rw [← mem_code,← mem_code,e]

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
