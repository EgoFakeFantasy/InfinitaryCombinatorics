import InfinitaryCombinatorics.PCF.ClubSelection

/-!
# All club restrictions define a single family of large sets of receiving cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubStress (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) : Set (Point δ) :=
  D ∩ clubSites P D

theorem clubStress_mono (h : T ⊆ D) : clubStress P T ⊆ clubStress P D := by
  rintro i ⟨hi,U,hu⟩
  exact ⟨h hi,U,clubWindow_mono h hu⟩

theorem ClubPressure.diagonal (v : ClubPressure E P)
    {A : Point δ → Set (Point δ)} (hm : i ∈ clubStress P (DiagonalInter A))
    (hj : j < i) : i ∈ clubStress P (A j) := by
  obtain ⟨hi,U,hU,hD⟩ := hm
  refine ⟨diagonalInter_mem hi hj,U,hU,?_⟩
  exact U.eventually_mono (U.eventually_and hD ((v.cut i U hU).finalSeg j hj))
    fun _ h' => diagonalInter_mem h'.1 h'.2

def StressSmall (P : Point δ → Set (Ideal (Point δ))) (s : Point δ → Prop) : Prop :=
  ∃ D, IsClub D ∧ ∀ i ∈ clubStress P D, ¬s i

end InfinitaryCombinatorics.PCF
