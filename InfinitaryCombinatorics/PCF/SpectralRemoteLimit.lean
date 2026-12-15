import InfinitaryCombinatorics.PCF.SpectralRemote

/-!
# Every remote support sees the lower ranks

Minimality of the cut is applied to new supports, not just to the
one that attained the minimum. The original witness shows that the
threshold itself is a strict accumulation point.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

theorem RemoteLevel.possible (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) : Possible a ν := h.1.atom.possible hr

/-- A lower rank is available on every remote restriction. -/
theorem RemoteLevel.between (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (vis : OnSupport a S ν) (none : ∀ i ∈ S, a i ≠ ν)
    (lt : θ < μ) : ∃ ρ, θ < ρ ∧ ρ < ν ∧ OnSupport a S ρ := by
  by_contra! bad
  exact h.2 _ lt (remoteCut_of_bound hr hp (h.possible hr) (lt.trans h.1.1)
    (fun ρ p l => le_of_not_gt fun hi => bad ρ hi l p) vis none)

theorem RemoteLevel.infinite (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) : ℵ₀ ≤ μ := by
  obtain ⟨_,S,vis,none,cap⟩ := h.1
  obtain ⟨i,hi,_⟩ := vis.lower hr
  exact (hr i).aleph0_le.trans (cap _ (subset_pcfClosure hr S hi) (none i hi))

/-- Discarding the generator of the threshold, when present, gives
strict accumulation without assuming that the threshold is singular. -/
theorem RemoteLevel.limit (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (lt : θ < μ) :
    ∃ ρ, Possible a ρ ∧ θ < ρ ∧ ρ < μ := by
  obtain ⟨less,S,vis,none,cap⟩ := h.1
  have ex : ∃ T ⊆ S, OnSupport a T ν ∧ ¬ OnSupport a T μ := by
    by_cases p : OnSupport a S μ
    · have reg := ((possible_restrict_iff hr S).mpr p).1
      obtain ⟨U,hu,_,hc⟩ := p
      obtain ⟨A,g⟩ := progressive_generator hr hp (show Possible a μ from ⟨reg,U,hu,hc⟩)
      refine ⟨S \ A,diff_subset,(vis.split A).resolve_left ?_,fun t =>
        g.not_on_compl hr hp (t.mono fun _ e => e.2)⟩
      exact fun t => less.not_ge (Order.lt_succ_iff.mp
        ((below_iff_onSupport hr).mp g.small _ (t.mono inter_subset_right)))
    exact ⟨S,Subset.rfl,vis,p⟩
  obtain ⟨T,sub,s,no⟩ := ex
  obtain ⟨ρ,l,u,hit⟩ := h.between hr hp s (fun i t => none i (sub t)) lt
  have le := cap ρ (hit.mono sub) u.ne
  have lo := le.lt_of_ne fun e => no (e ▸ hit)
  have reg := ((possible_restrict_iff hr T).mpr hit).1
  obtain ⟨U,hu,_,hc⟩ := hit
  exact ⟨ρ,⟨reg,U,hu,hc⟩,l,lo⟩

theorem RemoteLevel.singular (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) : μ.IsSingular := by
  rcases isRegular_or_isSingular (h.infinite hr) with reg|s
  · obtain ⟨χ,lt,cap⟩ := sep μ reg
    obtain ⟨ρ,p,l,u⟩ := h.limit hr hp lt
    exact (l.not_ge (cap _ p u)).elim
  exact s

end InfinitaryCombinatorics.PCF
