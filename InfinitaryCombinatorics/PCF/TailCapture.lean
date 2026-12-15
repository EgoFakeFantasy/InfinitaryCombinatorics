import InfinitaryCombinatorics.PCF.HeightDichotomy
import InfinitaryCombinatorics.PCF.SingularScales
import InfinitaryCombinatorics.PCF.ClubRepresentation
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# From cofinal captures to a true scale on the same list of labels

For a progressive list, appearance of τ on every cofinal set says
exactly that lower generators are bounded and the τ-generator
contains a tail. A bounded initial part below the width is allowed.
No flattening of a sum indexed by the entire list is invoked.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] [Nonempty I] {a : I → Cardinal.{u}}
  {τ : Cardinal.{u}}

theorem tail_tcf_of_capture (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hc : ∀ S : Set I, IsCofinal S → OnSupport a S τ) :
    τ.IsRegular ∧ HasTrueCofinality (frame a (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  let J := SetIdeal.ofFilter (Filter.atTop : Filter I)
  have hj : J.IsProper := by
    unfold J
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  apply (hB.generates τ).tcf_of_eventually hr hp hj
  · intro Z hZ
    by_contra hl
    have hco : IsCofinal {i | Z i} := by
      intro i
      by_contra hn
      exact hl (J.subset_small (tail_eventually_iff.mpr
        ⟨i,fun j hj' => show ¬ Z j from fun h => hn ⟨j,h,hj'⟩⟩) fun _ p h => h p)
    obtain ⟨V,hv,hn,ht⟩ := hc _ hco
    exact (lt_irrefl τ) ((cofBelow_iff a ht τ).mp (hZ V hv hn))
  by_contra hn
  have hco : IsCofinal (B τ)ᶜ := by
    intro i
    by_contra hh
    exact hn (tail_eventually_iff.mpr ⟨i,fun j hj' => by
      by_contra h
      exact hh ⟨j,h,hj'⟩⟩)
  obtain ⟨V,hv,he,ht⟩ := hc _ hco
  exact he ((hv.small_or_compl_small (B τ)).resolve_left
    (ultra_generator hr hp (hB.generates _) hv ht))

/-- Eventual progressivity suffices. The conclusion is about the
original list, including its original bounded initial segment. -/
theorem tail_tcf_of_eventual_capture (hr : ∀ i, (a i).IsRegular)
    (hp : ∃ i, ∀ j ≥ i, #I < a j)
    (hc : ∀ S : Set I, IsCofinal S → OnSupport a S τ) :
    τ.IsRegular ∧ HasTrueCofinality (frame a (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  obtain ⟨x,hx⟩ := hp
  let b (i) := a (max x i)
  have hb (i) : (b i).IsRegular := hr _
  have he (i) (hi : x ≤ i) : b i = a i := congrArg a (max_eq_right hi)
  have hcap (S : Set I) (hs : IsCofinal S) : OnSupport b S τ := by
    have ht : IsCofinal (S ∩ Ici x) := by
      intro y
      obtain ⟨z,hz,h⟩ := hs (max x y)
      exact ⟨z,⟨hz,(le_max_left _ _).trans h⟩,(le_max_right _ _).trans h⟩
    obtain ⟨V,hv,hn,h⟩ := hc _ ht
    obtain ⟨ν,hν,hv'⟩ := ultra_tcf_indexed hr hv
    have hr' : τ.IsRegular := unique_tcf _ hv' h ▸ hν
    have hw := (hv.small_or_compl_small _).resolve_left hn
    exact ⟨V,hv,fun h' => hn (V.subset_small h' inter_subset_left),
      tcf_of_eventual_eq hr hb hv.1 hr' (V.eventually_mono hw fun i hi => (he i hi.2).symm) h⟩
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter I)).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨hτ,ht⟩ := tail_tcf_of_capture hb (fun i => hx _ (le_max_left _ i)) hcap
  exact ⟨hτ,tcf_of_eventual_eq hb hr hj hτ (tail_eventually_iff.mpr ⟨x,he⟩) ht⟩

end InfinitaryCombinatorics.PCF
