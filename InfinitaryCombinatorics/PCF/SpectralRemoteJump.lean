import InfinitaryCombinatorics.PCF.SpectralRemoteScale
import InfinitaryCombinatorics.PCF.SpectralRemoteSystem

/-!
# A failure forces many cofinality-complete representations

The possible exception in the separated case is measured at ordinary
width with full cofinality completeness, not at the larger width
allowed by the original coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The count and the strict Γ jump take place at the very same
fixed point. -/
theorem spectral_remote_jump
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (bad : ¬ HasSpectralSystem a) :
    ∃ μ ∈ FixedFrontier a, lift.{u+1} μ < #{ν // RemoteLevel a μ ν} ∧
      ℵ_ (μ.ord + (Order.succ μ).ord) ≤
        ppGammaStrict μ (Order.succ μ.ord.cof) μ.ord.cof := by
  classical
  have hn : ¬ ∀ μ ∈ FixedFrontier a,
      #{ν // RemoteLevel a μ ν} ≤ lift.{u+1} μ :=
    fun width => bad (spectral_of_remote_levels hr hp sep width)
  push Not at hn
  obtain ⟨μ,mem,wide⟩ := hn
  refine ⟨μ,mem,wide,?_⟩
  obtain ⟨hm,fix,_⟩ := mem
  by_contra! short
  have low := fix.le.trans ((Order.le_succ _).trans
    (ppGammaStrict_lower hm le_rfl (Order.lt_succ _)))
  obtain ⟨f,hit⟩ := interval_list_of_short_jump hm.aleph0_le low short
  have sub : {ν | RemoteLevel a μ ν} ⊆ range f :=
    fun ν h => hit ν (fix.le.trans h.1.1.le) (h.gamma hr hp hm).le_pp
  have size := mk_range_le_lift (f := f)
  rw [lift_id'.{u,u+1},mk_ord_toType] at size
  exact wide.not_ge ((mk_le_mk_of_subset sub).trans size)

/-- Only the small-width, cofinality-complete pseudopower is used
at each singular fixed limit of actual labels. -/
theorem spectral_of_remote_pp
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (small : ∀ μ ∈ FixedFrontier a,
      ppGammaStrict μ (Order.succ μ.ord.cof) μ.ord.cof <
        ℵ_ (μ.ord + (Order.succ μ).ord)) :
    HasSpectralSystem a := by
  by_contra bad
  obtain ⟨μ,mem,_,big⟩ := spectral_remote_jump hr hp sep bad
  exact (small μ mem).not_ge big

end InfinitaryCombinatorics.PCF
