import InfinitaryCombinatorics.PCF.OmegaSquareNear

/-!
# An ω² divide at stationary source cuts

No global conclusion is asserted. In the low case we keep
the actual sites and the original law; in the uncountable
case the cofinal pure windows may change with the bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_square_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          TerminalAlternative k S i U τ ∧
          (τ ≤ omegaSquareStep (k i) → Order.cof (Iio i) = ℵ₀ ∧
            ∃ Y ⊆ S, U.Eventually Y ∧ ExactTerminalAt k Y i τ) ∧
          (Order.cof (Iio i) ≠ ℵ₀ → omegaSquareStep (k i) < τ ∧
            ∀ m : ℕ, PureEscapeWindow k S i τ m) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_forward_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,hcase⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hr' (n : ℕ) (ρ) (hl : ρ < μ)
      (hsup : OnSupport (fun j => finStep (k j) (n+1)) S ρ) :=
    hr n ρ hl (hsup.mono hsub)
  exact ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,
    hU.small_value h0 hp hc hg hx hs hw hr' ht hτ hn ha,
    fun hcf => ⟨hU.omegaSquare_lt h0 hp hc hg hx hs hw hr' hcf ht hτ hn,
      hU.pure_escape_window h0 hp hc hg hx hs hw hr' hcf ht hτ hn⟩,hcase⟩


end InfinitaryCombinatorics.PCF
