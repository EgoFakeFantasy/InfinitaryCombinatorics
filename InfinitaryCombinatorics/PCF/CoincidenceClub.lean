import InfinitaryCombinatorics.PCF.ReceiverData

/-!
# Tying both signs of a missing terminal value to actual high jumps

A structural consequence of failure of Gitik–Schindler–Shelah,
Sh:805, Theorem 2.7. An overshoot entails high values at the
same cut. An undershoot sees them at earlier sites on the
original law. No assertion identifies a high value with the
missing one or places the high value below the ambient singular.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_linked_receivers (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      PcfProject.Stationary {i ∈ D | (k i).IsSingular ∧
        ∃ S ⊆ D, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          LinkedReceivers k D P r f i U τ ∧
          (τ ≤ omegaStep (omegaStep (k i)) → ∃ X g, MaximalEdgeAt k S X i g τ ∧
            U.Eventually X ∧ ExactTerminalAt k X i τ) ∧
          (horizontalRow k 0 i < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨C,hC,D,B,P,r,f,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  obtain ⟨Q,hQ,_,_,hst⟩ :=
    hf.stationary_slab_edge_of_failure hm hd hu hk hb hg hc he hw hbad h.club
  refine ⟨C,hC,D,B,P,r,f,h,stationary_mono ?_ hst⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,_,hedge,_,_,hcase⟩
  have hiD := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hQ hi)
  exact ⟨hiD,hs,S,hsub.trans hQ,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,
    h.linked hm hu hk hb hg hc hiD (hU.enlarge (hsub.trans hQ)) hτ,hedge,hcase⟩

end InfinitaryCombinatorics.PCF
