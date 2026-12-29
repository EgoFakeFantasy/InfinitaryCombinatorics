import InfinitaryCombinatorics.MAD.PositivePackets
import InfinitaryCombinatorics.MAD.TriangularLoss
import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.Filters.Blass

/-!
# Capturing positive packets by column bounds

Each packet starts beyond a prescribed initial segment of columns.
A monotone function exceeding the largest row of the packet at that
threshold then captures the entire packet.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

/-- In column j keep the rows through f j. -/
def columnBound (f : ℕ → ℕ) : Set ℕ := {x | x.unpair.1 ≤ f x.unpair.2}

theorem columnBound_small (f : ℕ → ℕ) :
    (chainPIdeal Triangular.A).Small (· ∈ columnBound f) := by
  refine (chainPIdeal_small _ _).mpr fun n => ?_
  have fin : (⋃ j ∈ Iio n, (fun k => Nat.pair k j) '' Iic (f j)).Finite :=
    (finite_Iio n).biUnion fun j _ => (finite_Iic (f j)).image _
  apply fin.subset
  rintro x ⟨hx,out⟩
  have lt : x.unpair.2 < n := lt_of_not_ge out
  exact mem_iUnion₂.mpr ⟨x.unpair.2,lt,x.unpair.1,hx,Nat.pair_unpair x⟩

/-- Some member of an unbounded family of monotone functions captures
a positive part of Z, provided each initial segment of columns is sparse. -/
theorem ADMod.column_capture {X : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)}
    {Z : Set ℕ} {p : ℕ → ℕ} {f : X → ℕ → ℕ}
    (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (pos : Positive (generatedMod J A) Z)
    (sparse : ∀ n : ℕ, {x ∈ Z | (p x).unpair.2 < n}.Finite)
    (mono : ∀ i, Monotone (f i))
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite) :
    ∃ i, Positive (generatedMod J A) (Z ∩ p ⁻¹' columnBound (f i)) := by
  obtain ⟨P,spec,large⟩ := ha.positive_packets hj fs pos
    (fun n => {x ∈ Z | (p x).unpair.2 < n}) sparse
  have bdd (n : ℕ) : ∃ m : ℕ, ∀ x ∈ P n, (p x).unpair.1 ≤ m := by
    obtain ⟨m,upper⟩ := ((spec n).1.image (fun x => (p x).unpair.1)).bddAbove
    exact ⟨m,fun x hx => upper (mem_image_of_mem _ hx)⟩
  choose g bound using bdd
  obtain ⟨i,inf⟩ := unb g
  refine ⟨i,fun small => large _ inf ?_⟩
  apply (generatedMod J A).subset_small small
  intro x hx
  obtain ⟨n,hn,mem⟩ := mem_iUnion₂.mp hx
  obtain ⟨hz,avoid⟩ := (spec n).2 mem
  have le : n ≤ (p x).unpair.2 := le_of_not_gt fun lt => avoid ⟨hz,lt⟩
  exact ⟨hz,(bound n x mem).trans ((show g n < f i n from hn).le.trans (mono i le))⟩

end InfinitaryCombinatorics.MADTheory
