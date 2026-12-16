import InfinitaryCombinatorics.PCF.LabelQuotient

/-!
# Read the true value on an actual section with this label law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.along (q : LabelQuotient a K W π b)
    (hK : K.IsUltrafilterDual) (f : LawSection (K.pushforward π) π)
    (he : (K.pushforward π).Eventually fun z =>
      HasTrueCofinality (frame a (W (f.val z))) (length (b (π (f.val z)))))
    (ht : HasTrueCofinality (frame b (K.pushforward π)) (length τ)) :
    HasTrueCofinality (frame a (((K.pushforward π).pushforward f.val).fubini W))
      (length τ) := by
  let L := K.pushforward π
  have hL := hK.pushforward π
  choose c hc hr using fun z => ultra_tcf_indexed q.regular (q.ultra (f.val z))
  have ht' : HasTrueCofinality (frame c L) (length τ) := by
    apply tcf_of_eventual_eq q.labels hc hL.1 (true_length_regular q.labels hL.1 ht) _ ht
    refine L.eventually_mono (L.eventually_and he f.property) ?_
    intro z hz
    exact (congrArg b hz.2).symm.trans (unique_tcf _ hz.1 (hr z))
  exact fubini_tcf q.regular q.width (fun z => W (f.val z))
    (fun z => q.ultra (f.val z)) hr hL ht'

end InfinitaryCombinatorics.PCF
