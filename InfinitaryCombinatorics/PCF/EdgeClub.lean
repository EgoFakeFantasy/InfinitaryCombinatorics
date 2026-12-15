import InfinitaryCombinatorics.PCF.SameLawEdge

/-!
# The same-law edge at stationary terminal failures

This implication uses the original quantifiers in the premise.
Only a bad value in the low branch is assigned the edge alternative;
larger escapes are not excluded.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_edge_of_failure (hf : FiniteRowClub k μ)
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
          (τ ≤ omegaStep (omegaStep (k i)) → SameLawLast k U (k i) τ) ∧
          (τ ≤ omegaSquareStep (k i) → Order.cof (Iio i) = ℵ₀ ∧
            (∃ Y ⊆ S, U.Eventually Y ∧ ExactTerminalAt k Y i τ) ∧
            (SameLawLast k U (k i) τ ∨ ∃ m, τ ≤ omegaStep^[m] (k i) ∧
              UnnamedHeightEdge k U (k i) τ m)) ∧
          (Order.cof (Iio i) ≠ ℵ₀ → omegaSquareStep (k i) < τ ∧
            ∀ m : ℕ, PureEscapeWindow k S i τ m) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_square_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,hsmall,hcase⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hr' (n : ℕ) (ρ) (hl : ρ < μ)
      (hsup : OnSupport (fun j => finStep (k j) (n+1)) S ρ) :=
    hr n ρ hl (hsup.mono hsub)
  refine ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,
    hU.last_of_double h0 hp hc hg hx hs hw hr' ht hτ hn,?_,hcase⟩
  intro hs'
  refine ⟨(hsmall hs').1,(hsmall hs').2,?_⟩
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hU.ultra
  have hreg : τ.IsRegular := unique_tcf _ hρ' hτ ▸ hρ
  obtain ⟨m,hml⟩ := regular_below_square hreg ((h0 i).trans_lt hlt) hs'
  exact (hU.same_law_edge h0 hp hc hg hx hs hw hr' ht hτ hn hml).imp_right
    (fun he' => ⟨m,hml,he'⟩)

end InfinitaryCombinatorics.PCF
