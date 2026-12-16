import InfinitaryCombinatorics.PCF.QuotientRange

/-!
# Uniform upper bounds pass to the actual inner laws on a large set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem inner_le_sum_reading (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual) (hK : K.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a (K.fubini W)) (length τ)) :
    K.Eventually fun x => ∀ ν : Cardinal.{u}, HasTrueCofinality (frame a (W x)) (length ν) →
      ν ≤ τ := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hh : (K.fubini W).Eventually (B τ) :=
    ((hK.fubini W hu).small_or_compl_small _).resolve_left
      (ultra_generator hr hp (hB.generates _) (hK.fubini W hu) ht)
  exact K.eventually_mono ((Ideal.fubini_eventually_iff K W _).mp hh)
    fun x hx _ h => hB.tcf_le_of_mem (hu x) h hx

theorem inner_upper (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual) (h : ReadingSet a (K.fubini W) ⊆ Iic σ) :
    K.Eventually fun x => ∀ ν : Cardinal.{u}, HasTrueCofinality (frame a (W x)) (length ν) →
      ν ≤ σ := by
  apply (Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr
  intro P hP hl
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr (hP.fubini W hu)
  have hn : ν ≤ σ := h ⟨_,hP.fubini W hu,fubini_above hl W,ht⟩
  exact P.eventually_mono (inner_le_sum_reading hr hp hu hP ht) fun _ hx _ hv =>
    (hx _ hv).trans hn

end InfinitaryCombinatorics.PCF
