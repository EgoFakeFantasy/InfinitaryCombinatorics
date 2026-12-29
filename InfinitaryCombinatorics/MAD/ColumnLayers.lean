import InfinitaryCombinatorics.MAD.ColumnCapture
import InfinitaryCombinatorics.MAD.FirstPositiveLayer
import InfinitaryCombinatorics.MAD.PositiveExhaustion

/-!
# Positive selection by columns and first positive layers

A positive pullback of a column gives the first alternative directly.
Otherwise a positive refinement meets each column pullback only finitely.
A monotone unbounded family then captures a positive trace, whose first
positive layer supplies the second alternative.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

/-- Column j in the natural-number coding by Nat.pair. -/
def encodedColumn (j : ℕ) : Set ℕ := {x | x.unpair.2 = j}

/-- A pseudointersection of the column tails following the layer at i. -/
def FollowsColumnLayer {X : Type} [LinearOrder X] (f : X → ℕ → ℕ) (i : X)
    (s : Set ℕ) : Prop :=
  (chainPIdeal Triangular.A).Small (· ∈ s) ∧
    FollowsLayer (fun j => columnBound (f j)) i s

theorem ADMod.select_column_or_layer {X : Type} [LinearOrder X] [WellFoundedLT X]
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ} {p : ℕ → ℕ} {f : X → ℕ → ℕ}
    (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Y) (hp : FiniteToOne p)
    (count : ∀ i : X, (Iio i).Countable) (mono : ∀ i, Monotone (f i))
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite) :
    ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧
      ((∃ j, p '' Z ⊆ encodedColumn j) ∨ ∃ i, FollowsColumnLayer f i (p '' Z)) := by
  let R (j : ℕ) := Y ∩ p ⁻¹' encodedColumn j
  by_cases hit : ∃ j, Positive (generatedMod J A) (R j)
  · obtain ⟨j,pj⟩ := hit
    refine ⟨R j,inter_subset_left,pj,Or.inl ⟨j,?_⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have proper : (generatedMod J A).IsProper :=
    fun h => pos ((generatedMod J A).subset_small h fun _ _ => trivial)
  have adm := generatedMod_admissible hj proper
  have plus := ha.generatedMod_pPlus hj fs.positivePseudointersections
  have small : SmallFamily (generatedMod J A) (range R) := by
    rintro _ ⟨j,rfl⟩
    exact Classical.byContradiction fun h => hit ⟨j,h⟩
  have lift : Positive (generatedMod (generatedMod J A) (range R)) Y := by
    rwa [generatedMod_eq_of_smallFamily small]
  obtain ⟨T,sub,pt,thin⟩ :=
    refine_fin_inter_of_countable adm plus (countable_range R) lift
  have sparse (n : ℕ) : {x ∈ T | (p x).unpair.2 < n}.Finite := by
    have fin : (⋃ j ∈ Iio n, T ∩ R j).Finite :=
      (finite_Iio n).biUnion fun j _ => thin (R j) (mem_range_self j)
    apply fin.subset
    rintro x ⟨hx,lt⟩
    exact mem_iUnion₂.mpr ⟨(p x).unpair.2,lt,hx,sub hx,rfl⟩
  obtain ⟨i,Z,inc,pz,follow⟩ :=
    (first_positive_layer (D := fun i => columnBound (f i)) (Y := T) count adm plus hp).mp
      (ha.column_capture hj fs pt sparse mono unb)
  refine ⟨Z,inc.trans sub,pz,Or.inr ⟨i,?_,follow⟩⟩
  refine (chainPIdeal_small _ _).mpr fun n => ?_
  apply ((sparse n).image p).subset
  rintro _ ⟨⟨x,hx,rfl⟩,out⟩
  exact ⟨x,⟨inc hx,lt_of_not_ge out⟩,rfl⟩

end InfinitaryCombinatorics.MADTheory
