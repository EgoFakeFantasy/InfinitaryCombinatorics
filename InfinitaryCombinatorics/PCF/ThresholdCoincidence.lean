import InfinitaryCombinatorics.PCF.ProgressiveThreshold

/-!
# All guarded thresholds are equivalent to same-law comparison
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem guarded_threshold_eq_iff (ha : ∀ x, (a x).IsRegular)
    (hb : ∀ x, (b x).IsRegular)
    (hpa : J.Eventually fun x => #X < a x)
    (hpb : J.Eventually fun x => #X < b x) :
    (∀ ρ, guardedIdeal J (belowIdeal a ρ) = guardedIdeal J (belowIdeal b ρ)) ↔
    (∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → ∀ ξ : Cardinal.{u},
      HasTrueCofinality (frame a V) (length ξ) ↔
        HasTrueCofinality (frame b V) (length ξ)) := by
  constructor
  · intro he V hv hj ξ
    obtain ⟨σ,_,hs⟩ := ultra_tcf_indexed ha hv
    obtain ⟨ν,_,hn⟩ := ultra_tcf_indexed hb hv
    have h (ρ) : ρ ≤ σ ↔ ρ ≤ ν := by
      rw [← threshold_le_iff ha hv (hj _ hpa) hs,← threshold_le_iff hb hv (hj _ hpb) hn]
      have ht := congrArg (fun C : Ideal X => C.Le V) (he ρ)
      simpa only [guardedIdeal_le,hj,true_and] using Iff.of_eq ht
    have hh := le_antisymm ((h σ).mp le_rfl) ((h ν).mpr le_rfl)
    subst ν
    exact ⟨fun t => unique_tcf _ hs t ▸ hn,fun t => unique_tcf _ hn t ▸ hs⟩
  intro h ρ
  apply guardedIdeal_eq_of_ultra
  intro V hv hj
  obtain ⟨σ,_,hs⟩ := ultra_tcf_indexed ha hv
  exact (threshold_le_iff ha hv (hj _ hpa) hs).trans
    (threshold_le_iff hb hv (hj _ hpb) ((h V hv hj σ).mp hs)).symm

end InfinitaryCombinatorics.PCF
