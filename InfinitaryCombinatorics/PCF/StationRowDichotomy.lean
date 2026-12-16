import InfinitaryCombinatorics.PCF.StationWideSpectrum

/-!
# Exactness or genuinely many fixed-row alternatives in a scheduled family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

def StationAgreement (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (s : ℕ → ℕ) : Prop :=
  ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧
    ∀ m, β (s m) < μ → c (s m) = β (s m)

/-- Include the fixed rows via the slots s. Other products may be
arbitrary mixtures on the same sites. -/
theorem CutLaw.station_rows (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (s : ℕ → ℕ) :
    StationAgreement k μ X i M v β s ∨
      ∃ m, β (s m) < μ ∧ ¬ (stationLows k X i M v β (s m)).Countable := by
  rcases hU.station_width h hi hM ht (s '' {m | β (s m) < μ}) with
    ⟨e,c,p,hc,he⟩ | ⟨_,⟨m,hm,rfl⟩,hu⟩
  · exact Or.inl ⟨e,c,p,hc,fun m hm => he _ ⟨m,hm,rfl⟩⟩
  exact Or.inr ⟨m,hm,hu⟩

def stationAddresses (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (β : ℕ → Cardinal.{u}) (s : ℕ → ℕ) (m : ℕ) : Set (Point δ) :=
  {t | i < t ∧ omegaStep (k i) ≤ k t ∧ horizontalRow k 0 i < horizontalRow k m t ∧
    horizontalRow k m t ∈ stationLows k X i M v β (s m)}

end InfinitaryCombinatorics.PCF
