import InfinitaryCombinatorics.PCF.SquareLocalFailure

/-!
# Ordinary pseudopower certificates for the two countable-cofinality branches
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- If the desired transfer fails, every initial club admits
one good positive-row club witnessing one of these alternatives.
The high certificate need not be an illegal terminal value. On
the low side the two ladders use the same cut, not the same law. -/
theorem FiniteRowClub.countable_terminal_certificates (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      (PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧
        ∃ ν, omegaSquareStep (k i) < ν ∧ TerminalSquareCertificate k C i ν} ∨
       PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
        ∃ τ, SquareCompanion k μ C i τ}) := by
  obtain ⟨C,hsub,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  refine ⟨C,hsub,H.ambient,H.rows,?_⟩
  by_cases hs : PcfProject.Stationary {i | SquareTall k C i}
  · have h := H.cutRowData hm hu hk hb hg hc hw
    apply Or.inl
    apply PcfProject.stationary_mono _ (stationary_countable_square hd hu hk hg hc H.ambient hs)
    rintro i ⟨hi,hcf⟩
    exact ⟨hcf,hi.certificate h hcf⟩
  exact Or.inr (hf.square_local_failure hm hd hu hk hb hg hc he hw hbad H.ambient H.rows hs)

end InfinitaryCombinatorics.PCF
