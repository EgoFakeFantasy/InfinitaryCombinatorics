import InfinitaryCombinatorics.PCF.SpectralDiagonalDemand

/-!
# Small initial segments forced by the failure of a diagonal exit

On the same terminal occurrence, mark each coordinate by a cut
below the singular level. Every bounded set of marks has bounded
spectrum with the very same bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Unlike a bound on the individual coordinates, this controls all
ultrafilters on every initial part, including mixed ultrafilters. -/
theorem DemandLevel.filtration (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    ∃ S, TerminalTrace a S μ ν ∧ ¬ DiagonalExit a S ν ∧
      ∃ d : I → Cardinal.{u}, (∀ i ∈ S, d i < μ) ∧
        ∀ θ < μ, (belowIdeal a (Order.succ θ)).Small (· ∈ {i ∈ S | d i ≤ θ}) := by
  classical
  obtain ⟨S,t,bad⟩ := h.1
  refine ⟨S,t,bad,?_⟩
  have block := bad
  unfold DiagonalExit at bad
  push Not at bad
  obtain ⟨F,good,fail⟩ := bad
  have cuts (i) : ∃ θ, i ∈ S → θ < μ ∧
      ∀ ρ, OnSupport a S ρ → θ < ρ → OnSupport a (F i) ρ := by
    by_cases hi : i ∈ S
    · obtain ⟨θ,l,m⟩ := t.residual hr hp (good _ hi).1 (good _ hi).2
      exact ⟨_,fun _ => ⟨l,m⟩⟩
    exact ⟨0,fun q => (hi q).elim⟩
  choose d stop using cuts
  refine ⟨d,fun i q => (stop i q).1,fun θ l => (below_iff_onSupport hr).mpr ?_⟩
  let D := {i ∈ S | d i ≤ θ}
  have sub : D ⊆ S := fun _ v => v.1
  have lower (ρ) (hit : OnSupport a D ρ) (lt : ρ < ν) : ρ ≤ θ := by
    by_contra! high
    exact fail ρ lt (hit.mono fun i hi =>
      ⟨hi.1,(stop i hi.1).2 _ (hit.mono sub) (hi.2.trans_lt high)⟩)
  intro ρ hit
  by_cases top : ρ = ν
  · subst ρ
    obtain ⟨σ,lo,up,p⟩ := h.between hr hp sep hit (fun i v => t.2.2.2.1 i (sub v))
      (fun u => block (u.mono sub)) l
    exact (lo.not_ge (lower _ p up)).elim
  exact Order.lt_succ_iff.mpr (lower _ hit ((t.2.2.2.2.1 _ (hit.mono sub) top).trans t.2.1))

end InfinitaryCombinatorics.PCF
