import InfinitaryCombinatorics.PCF.ClubStress

/-!
# The dual ideal of persistent scores is proper and contains the nonstationary ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def pressureIdeal (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    Ideal (Point δ) where
  Small := StressSmall P
  empty_small := ⟨univ,IsClub.univ,fun _ _ => id⟩
  subset_small := by
    rintro s t ⟨D,hD,h⟩ hsub
    exact ⟨D,hD,fun i hi hh => h i hi (hsub i hh)⟩
  union_small := by
    rintro s t ⟨D,hD,h₁⟩ ⟨Q,hQ,h₂⟩
    letI := Cardinal.noMaxOrder hd.aleph0_le
    have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
    refine ⟨D ∩ Q,hD.inter hco hQ,?_⟩
    rintro i hi (hs | ht)
    · exact h₁ i (clubStress_mono inter_subset_left hi) hs
    exact h₂ i (clubStress_mono inter_subset_right hi) ht

theorem ClubPressure.proper (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    (pressureIdeal P hd hu).IsProper := by
  rintro ⟨D,hD,h⟩
  obtain ⟨i,hi,hi'⟩ := v.many D hD _ hD
  exact h i ⟨hi',hi⟩ trivial

theorem pressureIdeal.stress (P : Point δ → Set (Ideal (Point δ)))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hD : IsClub D) :
    (pressureIdeal P hd hu).Eventually (clubStress P D) :=
  ⟨D,hD,fun _ h hn => hn h⟩

end InfinitaryCombinatorics.PCF
