import InfinitaryCombinatorics.PCF.OrdinalTarget

/-!
# Realization inside the original factors above an arbitrary baseline
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

/-- Exact cofinality of the open interval in the original product.
This does not assert that the sequence is a prefix of a given scale. -/
theorem intervalScale_iff (hj : J.IsProper) (hr : ∀ i, (g i).cof.IsRegular)
    (hw : J.Eventually fun i => sectionOrd F i < g i ∧ g i < (A i).ord) :
    IntervalScale J F g τ ↔
      HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ) := by
  classical
  refine ⟨fun h => h.cof hj hr,fun hc => ?_⟩
  have ht := true_length_regular hr hj hc
  obtain ⟨s,hi,he,hs⟩ := target_sequence hj hr hc
  obtain ⟨x,hx⟩ := he.2 (sectionOrd F) (J.eventually_mono hw fun _ h => h.1)
  obtain ⟨f,hf,hbound⟩ := interval_tail ht x
  let d (y : Point τ) (i : I) : Point (A i) :=
    if h : g i < (A i).ord then Ordinal.ToType.mk ⟨s (f y) i,(hs (f y) i).trans h⟩
    else F i
  have hu : J.Eventually fun i => g i < (A i).ord := J.eventually_mono hw fun _ h => h.2
  have hd (y) : J.Eventually fun i => ordinalRows d y i = s (f y) i := by
    apply J.eventually_mono hu
    intro i h
    simp only [ordinalRows,d,dif_pos h,OrderIso.symm_apply_apply]
  refine ⟨ht,hu,d,?_,?_,⟨?_,?_⟩⟩
  · intro y z hyz
    exact J.eventually_mono (J.eventually_and (hd y) (J.eventually_and (hi (hf hyz)) (hd z)))
      fun _ h => h.1.trans_lt (h.2.1.trans_eq h.2.2.symm)
  · intro y
    apply J.eventually_mono (J.eventually_and (hx.trans (hi (hbound y).2)) (hd y))
    intro i h
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mp (show sectionOrd F i < ordinalRows d y i from
      h.1.trans_eq h.2.symm)
  · exact fun y => J.eventually_mono (hd y) fun i h => h.trans_lt (hs (f y) i)
  intro u hu'
  obtain ⟨y,hy⟩ := he.2 u hu'
  exact ⟨y,J.eventually_mono (J.eventually_and (hy.trans (hi (hbound y).1)) (hd y))
    fun _ h => h.1.trans_eq h.2.symm⟩

end InfinitaryCombinatorics.PCF
