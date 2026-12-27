import Formalizations.CHBracket.PartClosure
import Formalizations.CHBracket.ModelMeasure

/-!
# Pulling back actual sequences of subsets

The inverse collapse fixes each internal subset of κ. Function values
are unique after transfer and every member of the transferred graph
has a first coordinate in the fixed domain. Thus the graph itself is
unchanged by the inverse collapse.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

theorem series_entry {v : Stage κ → Set (Stage κ)} {i : Stage κ} {z : Z} :
    (idx i).pair z ∈ seriesCode v ↔ subsetCode (v i) = z := by
  rw [seriesCode,ZFSet.mem_range]
  simp only [ZFSet.pair_inj,idx_inj.eq_iff,exists_eq_left]

theorem World.components {W : World} {x y R} (r : R ∈ W.U)
    (m : ZFSet.pair x y ∈ R) : x ∈ W.U ∧ y ∈ W.U :=
  ⟨down (union (union r)) (projections m).1,down (union (union r)) (projections m).2⟩

theorem World.row_mem {W : World} {v : Stage κ → Set (Stage κ)}
    (h : seriesCode v ∈ W.U) (i : Stage κ) : subsetCode (v i) ∈ W.U :=
  (components h ((series_entry (i := i)).mpr rfl)).2

namespace Part.Indexed
variable {V : World} {M : Part V} (s : M.Indexed κ)
include s

theorem subset_image {x : Z} (p : x ⊆ K κ) (h : x ∈ M.W.U) : M.inv x = x := by
  have sub : M.inv x ⊆ M.inv (K κ) :=
    (M.uncollapse.iff (.allIn 0 (.mem 0 2)) ![x,K κ]
      (by intro k;fin_cases k <;> [exact h;exact s.contains])).mp (fun _ m => p m)
  rw [s.imageK] at sub
  exact (s.fixedK sub).symm.trans (M.col_inv h)

theorem original {x : Z} (p : x ⊆ K κ) (h : x ∈ M.W.U) : x ∈ M.X := by
  have t := M.inv_mem h
  rwa [s.subset_image p h] at t

theorem series_image {v : Stage κ → Set (Stage κ)} (h : seriesCode v ∈ M.W.U) :
    M.inv (seriesCode v) = seriesCode v := by
  let q : Test 2 := .allIn 0 (.exIn 2 (.ex (.pair 2 1 0)))
  have total : ∀ x ∈ M.inv (seriesCode v), ∃ i ∈ M.inv (K κ), ∃ y ∈ V.U, x = ZFSet.pair i y := by
    refine (M.uncollapse.iff q ![seriesCode v,K κ]
      (by intro k; fin_cases k <;> [exact h;exact s.contains])).mp ?_
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,entry i,_,World.row_mem h i,rfl⟩
  rw [s.imageK] at total
  have spec (i : Stage κ) (z : Z) (m : z ∈ V.U) :
      (idx i).pair z ∈ M.inv (seriesCode v) ↔ subsetCode (v i) = z := by
    have a := World.row_mem h i
    let p : Test 3 := .all (.equiv (.edge 1 2 0) (.eq 3 0))
    have t : ∀ y ∈ V.U, (M.inv (idx i)).pair y ∈ M.inv (seriesCode v) ↔
        M.inv (subsetCode (v i)) = y :=
      (M.uncollapse.iff p ![seriesCode v,idx i,subsetCode (v i)]
        (by intro k;fin_cases k <;> [exact h;exact World.down s.contains (entry i);exact a])).mp
        (fun _ _ => series_entry)
    rw [s.image_index,s.subset_image (code_subset _) a] at t
    exact t _ m
  apply ZFSet.ext
  intro z
  constructor
  · intro e
    obtain ⟨x,hx,y,hy,rfl⟩ := total _ e
    obtain ⟨i,rfl⟩ := entries.mp hx
    exact series_entry.mpr ((spec i _ hy).mp e)
  intro e
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp e
  exact (spec i _ (M.subset (s.original (code_subset _) (World.row_mem h i)))).mpr rfl

theorem original_series {v : Stage κ → Set (Stage κ)} (h : seriesCode v ∈ M.W.U) :
    seriesCode v ∈ M.X := by
  have t := M.inv_mem h
  rwa [s.series_image h] at t

end Part.Indexed

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
