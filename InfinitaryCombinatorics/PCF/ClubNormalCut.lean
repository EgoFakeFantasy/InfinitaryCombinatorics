import InfinitaryCombinatorics.PCF.ClubPressureIdeal

/-!
# Normality and inclusion for nested families of cut laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubPressure.normal (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    IsNormalIdeal (pressureIdeal P hd hu) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  constructor
  · intro A hA
    change ∀ j, StressSmall P (A j) at hA
    unfold StressSmall at hA
    choose D hD hv using hA
    refine ⟨DiagonalInter D,diagonalClubHypothesis_of_small_initial_segments hco
      (smallInitialSegments_ord_toType_of_isRegular hd) D hD,?_⟩
    rintro i hi ⟨j,hj,h⟩
    exact hv j i (v.diagonal hi hj) h
  rintro S ⟨D,hD,h⟩
  exact ⟨D,hD,fun i hi => h i hi.1⟩

theorem pressureIdeal.mono (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (h : ∀ i, Q i ⊆ P i) :
    (pressureIdeal P hd hu).Le (pressureIdeal Q hd hu) := by
  rintro A ⟨D,hD,hA⟩
  refine ⟨D,hD,?_⟩
  rintro i ⟨hi,U,hU,hU'⟩
  exact hA i ⟨hi,U,h i hU,hU'⟩

end InfinitaryCombinatorics.PCF
