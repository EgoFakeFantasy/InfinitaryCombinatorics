import InfinitaryCombinatorics.PCF.ProjectionExtension

/-!
# Reflect true cofinality itself for every proper strengthening
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.proper_iff (q : LabelQuotient a K W π b) (hK : K.IsProper) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) ↔
      HasTrueCofinality (frame b (K.pushforward π)) (length τ) := by
  rw [tcf_iff_on_extensions q.regular ((K.fubini W).eventually_of_forall q.prog) (q.proper hK),
    tcf_iff_on_extensions q.labels ((K.pushforward π).eventually_of_forall q.size)
      (hK.pushforward π)]
  constructor
  · intro ht L hL he
    obtain ⟨P,hP,hl,rfl⟩ := projection_lift hL he
    exact ((q.extend hl).ultra_iff hP).mp
      (ht _ (hP.fubini W q.ultra) (fubini_above hl W))
  intro ht U hU he
  obtain ⟨P,hP,hl,rfl⟩ := sumDemand.lift q.ultra hU he
  exact ((q.extend hl).ultra_iff hP).mpr
    (ht _ (hP.pushforward π) (Ideal.pushforward_mono hl π))

theorem LabelQuotient.local_iff (q : LabelQuotient a K W π b)
    (T : X → Prop) (ht : ¬ K.Small T) :
    HasTrueCofinality (frame a ((K.localize T).fubini W)) (length τ) ↔
      HasTrueCofinality (frame b ((K.localize T).pushforward π)) (length τ) :=
  (q.extend (K.le_localize T)).proper_iff (by simpa using ht)

end InfinitaryCombinatorics.PCF
