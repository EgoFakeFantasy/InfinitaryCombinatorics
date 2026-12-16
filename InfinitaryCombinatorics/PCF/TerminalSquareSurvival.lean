import InfinitaryCombinatorics.PCF.TerminalSquareCountable

/-!
# At countable cofinality: a high terminal law or a low actual missing value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- An alternative on the very same club. The tall law may have a
legal address. In the other case the cap applies to *all* terminal
tail laws there, and one such law actually omits the required range. -/
theorem FiniteRowClub.countable_square_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      (PcfProject.Stationary {i | SquareTall k C i ∧ Order.cof (Iio i) = ℵ₀} ∨
       PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
        ∃ U, CutLaw C i U ∧ ∃ τ, TerminalDefect k μ U τ}) := by
  obtain ⟨C,hsub,hC,hpure,hs⟩ :=
    hf.stationary_square_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨C,hsub,hC,hpure,?_⟩
  by_cases hh : PcfProject.Stationary {i | SquareTall k C i}
  · exact Or.inl (stationary_countable_square hd hu hk hg hc hC hh)
  obtain ⟨D,hD,hl⟩ := (not_stationary_iff_exists_club_avoids _).mp hh
  right
  apply PcfProject.stationary_mono _ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hs hD)
  rintro i ⟨⟨_,_,Y,hY,_,_,τ,ht,hn,_,_,U,hU,hv,_,_,hcf,_⟩,hi⟩
  have hU' := hU.enlarge hY
  exact ⟨Classical.byContradiction fun hne =>
    hl i hi ⟨τ,(hcf hne).1,U,hU',hv⟩,hl i hi,U,hU',τ,ht,hn,hv⟩

end InfinitaryCombinatorics.PCF
