import InfinitaryCombinatorics.PCF.QuotientSection

/-!
# No width bound on the full outer ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem LabelQuotient.sum_of_label (q : LabelQuotient a K W π b)
    (hK : K.IsUltrafilterDual) (ht : HasTrueCofinality (frame b (K.pushforward π)) (length τ)) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 q.regular q.prog
  obtain ⟨M,hM,hm⟩ := LawSection.lift hK π
  let L := K.pushforward π
  let F (f : LawSection L π) := L.pushforward f.val
  have hread : (M.fubini F).Eventually (fun x =>
      HasTrueCofinality (frame a (W x)) (length (b (π x)))) := by
    rw [show M.fubini F = K from hm]
    exact q.reads
  rw [← hm]
  exact hB.tcf_sum_of_eventually (V := fun f => (F f).fubini W) q.regular q.prog hM
    (fun f => ((hK.pushforward π).pushforward f.val).fubini W q.ultra)
    (M.eventually_mono ((Ideal.fubini_eventually_iff M F _).mp hread)
      fun f hf => q.along hK f hf ht)

theorem LabelQuotient.ultra_iff (q : LabelQuotient a K W π b) (hK : K.IsUltrafilterDual) :
    HasTrueCofinality (frame a (K.fubini W)) (length τ) ↔
      HasTrueCofinality (frame b (K.pushforward π)) (length τ) := by
  obtain ⟨ν,_,hn⟩ := ultra_tcf_indexed q.labels (hK.pushforward π)
  exact ⟨fun ht => unique_tcf _ (q.sum_of_label hK hn) ht ▸ hn,q.sum_of_label hK⟩

end InfinitaryCombinatorics.PCF
