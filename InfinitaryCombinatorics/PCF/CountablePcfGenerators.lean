import InfinitaryCombinatorics.PCF.CountablePcfObstruction
import InfinitaryCombinatorics.PCF.JechGenerators

/-!
# Countable generation of a PCF cut

A small support is covered by finitely many generators at labels in its
own spectrum. If only countably many labels occur below the cut, these
finite unions give a countable family cofinal under inclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal

universe u
variable {I : Type u} {a : I → Cardinal.{u}} {u₀ : Cardinal.{u}}

/-- Only the initial segment of the spectrum has to be countable.
The index set and the full spectrum can both be larger. -/
theorem countable_generators_of_countable_spectrum
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hc : {τ | Possible a τ ∧ τ ≤ u₀}.Countable) :
    ∃ C : Set (Set I), C.Countable ∧
      (∀ T ∈ C, (belowIdeal a (Order.succ u₀)).Small (· ∈ T)) ∧
      ∀ S : Set I, (belowIdeal a (Order.succ u₀)).Small (· ∈ S) → ∃ T ∈ C, S ⊆ T := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let U (F : Set Cardinal.{u}) := ⋃ τ ∈ F, B τ
  let J := belowIdeal a (Order.succ u₀)
  refine ⟨_,(countable_ofPred_finite_subset hc).image U,?_,?_⟩
  · rintro _ ⟨F,⟨hf,sub⟩,rfl⟩
    have small := (J.finset_small_iff hf.toFinset (fun τ i => i ∈ B τ)).mpr
      (fun τ hτ => below_mono a (Order.succ_le_succ (sub (hf.mem_toFinset.mp hτ)).2)
        _ (hB.generates τ).small)
    apply J.subset_small small
    intro i hi
    obtain ⟨τ,hτ,hi⟩ := mem_iUnion₂.mp hi
    exact ⟨τ,hf.mem_toFinset.mpr hτ,hi⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · exact ⟨U ∅,⟨∅,⟨finite_empty,empty_subset _⟩,rfl⟩,empty_subset _⟩
  have : Nonempty I := ⟨i⟩
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,cover⟩ := finite_cover (B := B ∘ k) hr hp
    (fun τ => (hk τ).mp) (fun x => hB.generates (k x)) S
  refine ⟨U (k '' (F : Set (Set I))),⟨_,⟨F.finite_toSet.image k,?_⟩,rfl⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(hk _).mpr (mem_range_self x),
      Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hs _ (hF x hx))⟩
  intro j hj
  obtain ⟨x,hx,hj⟩ := mem_iUnion₂.mp (cover hj)
  exact mem_iUnion₂.mpr ⟨k x,mem_image_of_mem k hx,hj⟩

/-- Local nonstationarity yields countable generation for a countable
product of regulars above ℵ₁, with no upper bound on the factors. -/
theorem QuietThrough.countable_generators (h : QuietThrough u₀)
    (size : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (large : ∀ i, ℵ₁ < a i) :
    ∃ C : Set (Set I), C.Countable ∧
      (∀ T ∈ C, (belowIdeal a (Order.succ u₀)).Small (· ∈ T)) ∧
      ∀ S : Set I, (belowIdeal a (Order.succ u₀)).Small (· ∈ S) → ∃ T ∈ C, S ⊆ T :=
  countable_generators_of_countable_spectrum hr
    (fun i => size.trans_lt (aleph0_lt_aleph_one.trans (large i))) (h.spectrum size hr large)

end InfinitaryCombinatorics.PCF
