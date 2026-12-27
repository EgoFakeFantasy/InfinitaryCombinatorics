import Formalizations.CHBracket.ParameterNine

/-!
# Tables before and after the collapse

The indexed family can contain objects other than subsets of κ.
A row with an inadmissible value will be represented by the empty set.
First we compare actual graphs on the two sides of the collapse.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part.Indexed
variable {V : World} {M : Part V} (s : M.Indexed κ)
include s

theorem series_fixed {v : Stage κ → Set (Stage κ)} (m : seriesCode v ∈ M.X) :
    seriesCode v ∈ M.W.U := by
  have h := s.colGraph (f := subsetCode ∘ v) m
  have e : M.col ∘ (subsetCode ∘ v) = subsetCode ∘ v :=
    funext fun _ => s.fixedK (code_subset _)
  rw [e] at h
  exact h

theorem image_subset {x : Z} (a : x ∈ M.X) :
    M.col x ⊆ K κ ↔ x ⊆ K κ := by
  have w : (∀ z ∈ M.col x, z ∈ K κ) ↔ ∀ z ∈ M.inv (M.col x), z ∈ M.inv (K κ) :=
    M.uncollapse.iff (.allIn 0 (.mem 0 2)) ![M.col x,K κ]
      (by intro i;fin_cases i <;> [exact M.hit a;exact s.contains])
  rw [M.inv_col a,s.imageK] at w
  exact ⟨fun h _ t => w.mp (fun _ u => h u) _ t,fun h _ t => w.mpr (fun _ u => h u) _ t⟩

theorem image_code {x : Z} (a : x ∈ M.X) (A : Set (Stage κ)) :
    subsetCode A = M.col x ↔ subsetCode A = x := by
  constructor
  · intro t
    have r := (s.image_subset a).mp (t ▸ code_subset A)
    exact t.trans (s.fixedK r)
  intro t
  exact t.trans (s.fixedK (t ▸ code_subset A)).symm

omit s in
theorem extract {A B G : Z} (a : A ∈ M.X) (b : B ∈ M.X) (g : G ∈ M.X) :
    ZFSet.sep (fun y => ∃ i ∈ B, ZFSet.pair i y ∈ G) A ∈ M.X := by
  let t : Test 3 := .exIn 1 (.edge 3 0 1)
  let F := fun y => ∃ i ∈ M.col B, ZFSet.pair i y ∈ M.col G
  let D := ZFSet.sep F (M.col A)
  have p (i) : ![M.col B,M.col G] i ∈ M.W.U := by
    fin_cases i <;> [exact M.hit b;exact M.hit g]
  have u : D ∈ M.W.U := World.separate (M.hit a) t _ p
  have e : ∀ y, y ∈ M.inv D ↔ y ∈ M.inv (M.col A) ∧
      ∃ i ∈ M.inv (M.col B), ZFSet.pair i y ∈ M.inv (M.col G) :=
    M.uncollapse.image t _ p (M.hit a) u (fun _ => ZFSet.mem_sep)
  rw [M.inv_col a,M.inv_col b,M.inv_col g] at e
  have q := M.inv_mem u
  have eq : M.inv D = ZFSet.sep (fun y => ∃ i ∈ B, ZFSet.pair i y ∈ G) A :=
    ZFSet.ext (fun y => by rw [e,ZFSet.mem_sep])
  rwa [eq] at q

end Part.Indexed

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
