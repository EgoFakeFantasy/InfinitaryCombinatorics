import InfinitaryCombinatorics.PCF.Trichotomy

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {U : Ideal I}

/-- Totality modulo an ultrafilter turns failure of domination into
pointwise strict domination on a large set. -/
theorem ultra_strict (hu : U.IsUltrafilterDual) {x y : Section a}
    (h : ¬ (frame a U).eventuallyLe y x) : (frame a U).eventuallyPointwiseLt x y := by
  have ht := (hu.eventually_or_eventually_not (fun i => y i ≤ x i)).resolve_left h
  exact U.eventually_mono ht fun _ hi => ⟨(lt_of_not_ge hi).le, hi⟩

theorem not_cofinal_of_bound (hu : U.IsUltrafilterDual) {ι : Type u}
    {d : ι → Section a} (hc : (frame a U).IsCofinalFamily d)
    {g : Section a} (hg : ∀ i, (frame a U).eventuallyPointwiseLt (d i) g) : False := by
  obtain ⟨i, hi⟩ := hc g
  exact ((frame a U).eventuallyLt_of_eventually_pointwiseStrict hu.isProper (hg i)).2 hi

/-- Every ultraproduct of infinite regular coordinates has a true
cofinality. Neither separation of the labels nor a size gap is needed. -/
theorem ultra_tcf_indexed (hr : ∀ i, (a i).IsRegular) (hu : U.IsUltrafilterDual) :
    ∃ θ : Cardinal.{u}, θ.IsRegular ∧ HasTrueCofinality (frame a U) (length θ) := by
  classical
  let S : Set Cardinal.{u} := {κ | ∃ D : Set (Section a), #D = κ ∧
    (frame a U).IsCofinalFamily (fun d : D => d.val)}
  have hs : S.Nonempty := ⟨_, univ, rfl, fun x =>
    ⟨⟨x, mem_univ _⟩, (frame a U).eventuallyLe_refl x⟩⟩
  obtain ⟨θ, ⟨D, he, hc⟩, hm⟩ := Cardinal.lt_wf.has_min S hs
  have hd : (frame a U).PointwiseStrictDirectedBelow θ := by
    intro ι hi d
    have hn : ¬ (frame a U).IsCofinalFamily d := by
      intro h
      apply hm _ (show #(range (show ι → Section a from d)) ∈ S from
        ⟨_, rfl, ?_⟩) (mk_range_le.trans_lt hi)
      intro g
      obtain ⟨i, hgi⟩ := h g
      exact ⟨⟨d i, mem_range_self _⟩, hgi⟩
    change ¬ ∀ g, ∃ i, (frame a U).eventuallyLe g (d i) at hn
    push Not at hn
    obtain ⟨g, hg⟩ := hn
    exact ⟨g, fun i => ultra_strict hu (hg i)⟩
  have hinf : ℵ₀ ≤ θ := by
    by_contra! h
    obtain ⟨g, hg⟩ := section_bound hr
      (fun i => he.trans_lt (h.trans_le (hr i).aleph0_le)) (fun x : D => x.val)
    exact not_cofinal_of_bound hu hc (g := g)
      (fun x => U.eventually_of_forall fun i => ⟨(hg x i).le, (hg x i).not_ge⟩)
  have hθ : θ.IsRegular := by
    refine (isRegular_or_isSingular hinf).resolve_right fun hsing => ?_
    obtain ⟨g, hg⟩ := pointwiseStrictDirectedBelow_succ_of_isSingular hsing hd D
      (he.trans_lt (Order.lt_succ _)) (fun x => x.val)
    exact not_cofinal_of_bound hu hc hg
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType θ).trans he.symm)
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow hθ hd (fun α => (e α).val)
  refine ⟨θ, hθ, tcf_of_scale a hθ (PointwiseStrictScale.toScale
    ⟨s.seq, s.increasing, ?_⟩ hu.isProper)⟩
  intro g
  obtain ⟨x, hx⟩ := hc g
  obtain ⟨α, rfl⟩ := e.surjective x
  exact ⟨α, (frame a U).eventuallyLe_trans hx
    (U.eventually_mono (s.dominates α) fun _ hi => hi.1)⟩

end InfinitaryCombinatorics.PCF
