import InfinitaryCombinatorics.PCF.QuotientUltra

/-!
# Lift an arbitrary ultrafilter extension through a small projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem sum_of_points (K : Ideal X) (π : X → Z) :
    (K.fubini fun x => Ideal.excludePoint (π x)) = K.pushforward π := by
  refine Ideal.ext fun _ => ⟨?_,?_⟩
  · intro h
    exact K.subset_small h fun _ hi hn => hn hi
  intro h
  exact K.subset_small h fun _ hi => not_not.mp hi

theorem projection_lift (hL : L.IsUltrafilterDual) (he : (K.pushforward π).Le L) :
    ∃ P : Ideal X, P.IsUltrafilterDual ∧ K.Le P ∧ P.pushforward π = L := by
  let F (x : X) := Ideal.excludePoint (π x)
  have hf : (K.fubini F).Le L := by
    rw [show K.fubini F = K.pushforward π from sum_of_points _ _]
    exact he
  obtain ⟨P,hP,hl,hp⟩ := sumDemand.lift (fun x => Ideal.excludePoint_isUltrafilterDual (π x)) hL hf
  exact ⟨P,hP,hl,(sum_of_points P π).symm.trans hp⟩

theorem fubini_above (hl : K.Le P) (W : X → Ideal I) : (K.fubini W).Le (P.fubini W) :=
  fun _ hs => hl _ hs

end InfinitaryCombinatorics.PCF
