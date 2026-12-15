import InfinitaryCombinatorics.PCF.UniformRectangles

/-!
# The countable initial-segment case of the remaining Sh:805 2.7 obstruction

Failure on cofinality ω₁ forces either a strict adjacent jump on
an increasing Fréchet ladder, or an exact transpose and a single
scale on an entire rectangular tail. Neither alternative by itself
is a contradiction.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.adjacent_of_failure (hf : FiniteRowClub k μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow k 0) E τ ∧ τ ∉ range (horizontalRow k 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow k 0) E ν → ν ∈ range (horizontalRow k 0)) ∧
        (FrechetJump k E τ ∨ UniformRectangles k E τ) := by
  obtain ⟨E,hs,hE,τ,ht,ha,hn,hmin,hb⟩ :=
    hf.boundary_of_failure hd hu hk hw hbad hA
  refine ⟨E,hs,hE,τ,ht,ha,hn,hmin,?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨t,ht'⟩ := he τ ht
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  have hc : {ν | ν < τ ∧ OnSupport (horizontalRow k 0) E ν}.Countable := by
    apply (htc.image (horizontalRow k 0)).mono
    rintro ν ⟨hν,h⟩
    obtain ⟨i,rfl⟩ := hmin ν hν h
    exact ⟨i,hg.lt_iff_lt.mp ((base_lt_horizontalRow k 0 i).trans (hν.trans ht')),rfl⟩
  by_cases hm : ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ
  · exact Or.inl (frechet_jump_of_failure h0 hp hw hc hm)
  exact Or.inr (uniform_rectangles_of_no_miss h0 hp hw hc hn
    (fun U hu' => hb U hu'.ultra hu'.sites hu'.terminal) hm)


end InfinitaryCombinatorics.PCF
