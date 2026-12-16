import InfinitaryCombinatorics.PCF.SpectralTracePure

/-!
# Numerical bounds at charged occurrences

Only countable sequences of original coordinates are needed. Equal
sequences give the same pointed ideal and hence the same rank.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A least demand level always has countable cofinality. -/
theorem DemandLevel.omega (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    μ.ord.cof = ℵ₀ := by
  obtain ⟨e,t,stop,_⟩ := h.pure_axis hr hp sep
  apply le_antisymm _ (isRegular_cof (isSuccLimit_ord t.1.aleph0_le)).aleph0_le
  exact le_of_not_gt fun hi => stop (t.exit hr hp
    ((mk_le_aleph0_iff.mpr (countable_range e)).trans_lt hi))

/-- Count across the entire level, not just one fixed terminal support. -/
theorem demand_count (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (μ : Cardinal.{u}) :
    #{ν // DemandLevel a μ ν} ≤ lift.{u+1} (#I ^ ℵ₀) := by
  classical
  let D := {ν // DemandLevel a μ ν}
  choose e _ _ _ tc _ using fun x : D => x.property.pure_axis hr hp sep
  have inj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact unique_tcf _ (tc x) (by rw [h]; exact tc y)
  have size : #(ℕ → I) = #I ^ ℵ₀ := by simp only [mk_arrow,mk_nat,lift_uzero,lift_aleph0]
  rw [← size,← lift_id'.{u,u+1} #D,lift_mk_le']
  exact ⟨e,inj⟩

end InfinitaryCombinatorics.PCF
