import InfinitaryCombinatorics.PCF.SingleGraphLimit

/-!
# Retaining the label after changing the ultrafilter

A graph realization need not preserve the initially given horizontal
ultrafilter. Smoothness lets the same new ultrafilter read the label
on every coordinate lying between that graph and the top generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {x y : I → A}

/-- Transfer at the *same* horizontal ultrafilter. -/
theorem JechSystem.tcf_sandwich (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (a ∘ x) U) (length τ))
    (he : U.Eventually fun i => x i ∈ B (a (y i)) ∧ y i ∈ B τ) :
    HasTrueCofinality (frame (a ∘ y) U) (length τ) := by
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (fun i => hr (y i)) hu
  have hg (ρ) := (hB.generates ρ).comap y hr (fun i => hp _)
  have hh (ρ) := (hB.generates ρ).comap x hr (fun i => hp _)
  have hlarge : U.Eventually (y ⁻¹' B ν) :=
    (hu.small_or_compl_small _).resolve_left
      (ultra_generator (fun i => hr (y i)) (fun i => hp _) (hg _) hu hν)
  have hlo : τ ≤ ν := by
    apply Order.lt_succ_iff.mp
    apply (cofBelow_iff _ ht _).mp
    apply (hh ν).small _ hu
    intro h
    apply hu.not_small_and_compl_small _ ⟨h,?_⟩
    exact U.eventually_mono (U.eventually_and hlarge he)
      fun i hi => hB.transitive _ (y i) hi.1 hi.2.1
  have hup : ν ≤ τ := by
    apply Order.lt_succ_iff.mp
    apply (cofBelow_iff _ hν _).mp
    apply (hg τ).small _ hu
    exact fun h => hu.not_small_and_compl_small _ ⟨h,U.eventually_mono he fun _ hi => hi.2⟩
  exact le_antisymm hup hlo ▸ hν

/-- A prescribed support can be reduced to one of minimum size.
Non-coordinate labels exclude the finite case. -/
theorem least_infinite_support {k : I → Cardinal.{u}} {C : Set I}
    (hr : ∀ i, (k i).IsRegular) (hu : U.IsUltrafilterDual)
    (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame k U) (length τ)) (hn : τ ∉ range k) :
    ∃ T ⊆ C, U.Eventually T ∧ ℵ₀ ≤ #T ∧ ∀ S : Set I, U.Eventually S → #T ≤ #S := by
  let P := {ν | ∃ T : Set I, T ⊆ C ∧ U.Eventually T ∧ #T = ν}
  obtain ⟨_,⟨T,hs,he,rfl⟩,hm⟩ := Cardinal.lt_wf.has_min P ⟨_,C,Subset.rfl,hc,rfl⟩
  refine ⟨T,hs,he,?_,fun S hS => ?_⟩
  · by_contra! h
    letI := lt_aleph0_iff_finite.mp h
    have ho : OnSupport k T τ :=
      ⟨U,hu,fun h' => hu.not_small_and_compl_small _ ⟨h',he⟩,ht⟩
    obtain ⟨z,hz⟩ := (finite_possible_iff _ (fun i : T => hr i.val) _).mp
      ((possible_restrict_iff hr T).mpr ho)
    exact hn ⟨z.val,hz⟩
  exact (le_of_not_gt (hm _ ⟨S ∩ C,inter_subset_right,U.eventually_and hS hc,rfl⟩)).trans
    (mk_le_mk_of_subset inter_subset_left)

end InfinitaryCombinatorics.PCF
