import InfinitaryCombinatorics.PCF.ClubFiniteScores

/-!
# The union of finite-stage normal ideals is proper
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.increasing (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hm : m ≤ n) :
    (pressureIdeal (W m) hd hu).Le (pressureIdeal (W n) hd hu) :=
  pressureIdeal.mono hd hu (w.nested hm)

/-- No countable completeness or normality of this union is used or asserted. -/
def ClubScoreTower.join (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Ideal (Point δ) where
  Small := fun A => ∃ n, (pressureIdeal (W n) hd hu).Small A
  empty_small := ⟨0,(pressureIdeal (W 0) hd hu).empty_small⟩
  subset_small := by
    rintro A B ⟨n,h⟩ h'
    exact ⟨n,(pressureIdeal (W n) hd hu).subset_small h h'⟩
  union_small := by
    rintro A B ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,(pressureIdeal (W (max m n)) hd hu).union_small
      (w.increasing hd hu (le_max_left m n) A hm)
      (w.increasing hd hu (le_max_right m n) B hn)⟩

theorem ClubScoreTower.proper (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : (w.join hd hu).IsProper := by
  rintro ⟨m,h⟩
  exact (w.pressure m).proper hd hu h

theorem ClubScoreTower.stage (w : ClubScoreTower k E P s W)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (n : ℕ) :
    (pressureIdeal (W n) hd hu).Le (w.join hd hu) :=
  fun _ h => ⟨n,h⟩

end InfinitaryCombinatorics.PCF
