import InfinitaryCombinatorics.PCF.ScaleCutSlot

/-!
# A missing reading forces a stationary family of genuinely low scale cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- The universal clause is about every proper cut of every already
chosen scale. The stationary clause supplies actual cuts, so low
cofinality is not a vacuous restriction. -/
structure ForcedLowCuts (J K : Ideal I) (k : I → Cardinal.{u}) (n : ℕ) (χ τ ν : Cardinal.{u}) :
    Prop where
  actual : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) J) (length τ)
  reading : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length τ)
  below : ν < τ
  omitted : ∀ m < n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν)
  all_low : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    ∀ z, Order.cof (Iio z) = ν → ∀ g, ScaleCut K s z g →
      K.Eventually fun j => (g j).cof < k j
  original : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale J s →
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut J s z g ∧ (∀ ρ < χ, J.Eventually fun j => ρ < (g j).cof) ∧
        K.Eventually fun j => (g j).cof < k j}
  realized : ∀ s : Point τ → Section (fun j => finStep (k j) (n+1)), RowScale K s →
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut K s z g ∧ (∀ ρ < χ, K.Eventually fun j => ρ < (g j).cof) ∧
        K.Eventually fun j => (g j).cof < k j}

theorem forced_low_cuts [Infinite I] {n : ℕ}
    (hj : J.IsProper) (he : J.Le K) (hu : K.IsUltrafilterDual) (hk : ∀ j, ℵ₀ ≤ k j)
    (hs : K.Eventually fun j => (k j).IsSingular)
    (hm : χ.IsSingular) (hi : #I < χ) (hc : ∀ ρ < χ, J.Eventually fun j => ρ < k j)
    (hr : ν.IsRegular) (hg : χ < ν) (hl : ν < τ)
    (ha : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) J) (length τ))
    (ht : HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) K) (length τ))
    (ho : ∀ m < n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν)) :
    ForcedLowCuts J K k n χ τ ν := by
  have all_low (s : Point τ → Section (fun j => finStep (k j) (n+1))) (p : RowScale K s)
      z (hz : Order.cof (Iio z) = ν) g (h : ScaleCut K s z g) :
      K.Eventually fun j => (g j).cof < k j := by
    refine (hu.eventually_or_eventually_not _).resolve_right fun h' => ?_
    obtain ⟨m,hm',ht'⟩ := h.slot p hu hk hs hr hz (K.eventually_mono h' fun _ he => le_of_not_gt he)
    exact ho m hm' ht'
  have hA j := finStep_regular (hk j) n
  refine ⟨ha,ht,hl,ho,all_low,?_,fun s p => ?_⟩
  · intro s p
    have hst := p.stationary_cuts hA (true_length_regular hA hj ha)
      hm hi (fun ρ hρ => J.eventually_mono (hc _ hρ) fun _ h => h.trans (lt_finStep_succ _ _))
      hr hg hl
    have hp : RowScale K s := by
      refine ⟨fun _ _ hx => he _ (p.inc hx),fun b => ?_⟩
      obtain ⟨x,hx⟩ := p.cofinal b
      exact ⟨x,he _ hx⟩
    refine PcfProject.stationary_mono ?_ hst
    rintro z ⟨hz,g,hex,hc'⟩
    obtain ⟨q,_,_⟩ := fundamental hz.symm
    obtain ⟨x⟩ := point_nonempty hr
    letI : Nonempty (Iio z) := ⟨q x⟩
    exact ⟨hz,g,hex,hc',all_low s hp z hz g (ExactUpper.mono hex he)⟩
  have hst := p.stationary_cuts hA (true_length_regular hA hu.isProper ht)
    hm hi (fun ρ hρ => K.eventually_mono (he _ (hc ρ hρ)) fun _ h => h.trans (lt_finStep_succ _ _))
    hr hg hl
  refine PcfProject.stationary_mono ?_ hst
  rintro z ⟨hz,g,he,ha⟩
  exact ⟨hz,g,he,ha,all_low s p z hz g he⟩

end InfinitaryCombinatorics.PCF
