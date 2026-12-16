import InfinitaryCombinatorics.PCF.SpectralRouteLimits

/-!
# Scheduling all limits at once

The singular step separates out the requests at the endpoint and
those no larger than the cofinality. The remaining part can always
be covered at the lower thresholds.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y J : Type u} {b : X → Cardinal.{u}} {d : Y → Cardinal.{u}}
    {A B : Set Y} {θ : Cardinal.{u}}

/-- No restriction on how often singular limits accumulate. -/
theorem RouteLimits.through (h : RouteLimits b d) (sep : SeparatedRanks b)
    (reg : ∀ x, (b x).IsRegular)
    (width : ∀ θ, #{y // d y = θ} ≤ θ) (θ : Cardinal.{u}) :
    RouteCuts b d {y | d y ≤ θ} := by
  classical
  induction θ using Cardinal.lt_wf.induction with
  | ind θ ih =>
  by_cases large : ℵ₀ ≤ θ
  · rcases isRegular_or_isSingular large with ht|ht
    · obtain ⟨ρ,lo,cap⟩ := sep θ ht
      apply (ih ρ lo).mono
      intro y hy
      change d y ≤ θ at hy
      change d y ≤ ρ
      by_contra! bad
      obtain ⟨x,l,u⟩ := (h y).2 _ bad
      exact l.not_ge (cap _ (u.trans_le hy))
    obtain ⟨J,c,small,cof,_⟩ := singular_factors ht
    have head := ih #J (small.trans_lt ht.cof_ord_lt)
    have middle : RouteCuts b d {y | #J < d y ∧ d y < θ} := by
      apply RouteCuts.batch (A := {y | #J < d y ∧ d y < θ}) reg
        (fun j => ih (c j) (cof.below j)) _ (fun _ t => t.1)
      intro y hy
      obtain ⟨j,up⟩ := cof.tend _ hy.2
      exact mem_iUnion.mpr ⟨j,(up j le_rfl).le⟩
    have endpt := h.at_level sep reg θ (width θ)
    apply ((head.union middle reg).union endpt reg).mono
    intro y hy
    rcases (show d y ≤ θ from hy).eq_or_lt with eq|lt
    · exact Or.inr eq
    rcases le_or_gt (d y) #J with low|high
    · exact Or.inl (Or.inl low)
    exact Or.inl (Or.inr ⟨high,lt⟩)
  have empty : {y | d y ≤ θ} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨x,_,lt⟩ := (h y).2 0 (h y).1
    exact large ((reg x).aleph0_le.trans (lt.le.trans hy))
  rw [empty]
  refine ⟨fun _ => 0,fun _ t => t.elim,fun x => ?_⟩
  simpa using (reg x).pos

end InfinitaryCombinatorics.PCF
