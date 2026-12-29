import InfinitaryCombinatorics.MAD.PositivePackets
import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.Filters.Blass

/-!
# Detecting positive traces by finite cuts of a chain

Along a decreasing sequence, each cut is almost contained in every
level. Conversely, finite packets inside a positive trace can be chosen
to avoid the errors at their respective levels. One function exceeding
the packet bounds infinitely often then detects the trace.
-/

namespace InfinitaryCombinatorics
open Set

namespace SetIdeal

def chainCut (D : ℕ → Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  ⋃ n, D n ∩ Iio (f n)

theorem chainCut_small {D : ℕ → Set ℕ} (dec : Antitone D) (f : ℕ → ℕ) :
    (chainPIdeal D).Small (· ∈ chainCut D f) := by
  refine (chainPIdeal_small _ _).mpr fun n => ?_
  apply ((finite_Iio n).biUnion fun j _ => finite_Iio (f j)).subset
  rintro x ⟨mem,out⟩
  obtain ⟨j,hj,lt⟩ := mem_iUnion.mp mem
  exact mem_iUnion₂.mpr ⟨j,lt_of_not_ge (fun le => out (dec le hj)),lt⟩

end SetIdeal

namespace MADTheory
open SetIdeal

theorem ADMod.detect_chain {X : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)}
    {p : ℕ → ℕ} {D : ℕ → Set ℕ}
    (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J) (hp : FiniteToOne p)
    (dec : Antitone D) (f : X → ℕ → ℕ)
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite) (Y : Set ℕ) :
    (∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ (chainPIdeal D).Small (· ∈ p '' Z)) ↔
      ∃ i, Positive (generatedMod J A) (Y ∩ p ⁻¹' chainCut D (f i)) := by
  constructor
  · rintro ⟨Z,sub,pos,small⟩
    let bad (n : ℕ) := p ⁻¹' ((p '' Z) \ D n)
    have fin (n : ℕ) : (bad n).Finite := hp _ ((chainPIdeal_small _ _).mp small n)
    obtain ⟨P,spec,large⟩ := ha.positive_packets hj fs pos bad fin
    have bdd (n : ℕ) : ∃ m : ℕ, ∀ x ∈ P n, p x ≤ m := by
      obtain ⟨m,h⟩ := ((spec n).1.image p).bddAbove
      exact ⟨m,fun _ hx => h (mem_image_of_mem p hx)⟩
    choose g bound using bdd
    obtain ⟨i,inf⟩ := unb g
    refine ⟨i,fun h => large _ inf ?_⟩
    apply (generatedMod J A).subset_small h
    intro x hx
    obtain ⟨n,hn,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨hz,avoid⟩ := (spec n).2 mem
    have inside : p x ∈ D n := Classical.byContradiction fun out =>
      avoid ⟨mem_image_of_mem p hz,out⟩
    refine ⟨sub hz,?_⟩
    change p x ∈ chainCut D (f i)
    exact mem_iUnion.mpr ⟨n,inside,(bound n x mem).trans_lt (show g n < f i n from hn)⟩
  rintro ⟨i,hit⟩
  refine ⟨Y ∩ p ⁻¹' chainCut D (f i),inter_subset_left,hit,?_⟩
  apply (chainPIdeal D).subset_small (chainCut_small dec (f i))
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

end MADTheory
end InfinitaryCombinatorics
