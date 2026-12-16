import InfinitaryCombinatorics.PCF.QuotientTruth

/-!
# The complete ultrafilter spectrum and all relative rank thresholds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

def ReadingSet (a : I → Cardinal.{u}) (K : Ideal I) : Set Cardinal.{u} :=
  {ν | ∃ U : Ideal I, U.IsUltrafilterDual ∧ K.Le U ∧ HasTrueCofinality (frame a U) (length ν)}

theorem LabelQuotient.spectrum (q : LabelQuotient a K W π b) :
    ReadingSet a (K.fubini W) = ReadingSet b (K.pushforward π) := by
  ext ν
  constructor
  · rintro ⟨U,hU,he,ht⟩
    obtain ⟨P,hP,hl,rfl⟩ := sumDemand.lift q.ultra hU he
    exact ⟨_,hP.pushforward π,Ideal.pushforward_mono hl π,((q.extend hl).ultra_iff hP).mp ht⟩
  rintro ⟨L,hL,he,ht⟩
  obtain ⟨P,hP,hl,rfl⟩ := projection_lift hL he
  exact ⟨_,hP.fubini W q.ultra,fubini_above hl W,((q.extend hl).ultra_iff hP).mpr ht⟩

theorem LabelQuotient.at_slice (q : LabelQuotient a K W π b) (T : X → Prop) :
    ReadingSet a ((K.localize T).fubini W) = ReadingSet b ((K.localize T).pushforward π) :=
  (q.extend (K.le_localize T)).spectrum

theorem LabelQuotient.below (q : LabelQuotient a K W π b) (T : X → Prop) (σ : Cardinal.{u}) :
    ReadingSet a ((K.localize T).fubini W) ⊆ Iio σ ↔
      ReadingSet b ((K.localize T).pushforward π) ⊆ Iio σ := by
  rw [q.at_slice T]

end InfinitaryCombinatorics.PCF
