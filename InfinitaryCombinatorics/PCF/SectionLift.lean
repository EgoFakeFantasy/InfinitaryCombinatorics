import InfinitaryCombinatorics.PCF.LawSection

/-!
# Express a large law by small sections with identical first marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem LawSection.lift (hD : D.IsUltrafilterDual) (π : X → Z) :
    ∃ K : Ideal (LawSection (D.pushforward π) π), K.IsUltrafilterDual ∧
      (K.fubini fun f => (D.pushforward π).pushforward f.val) = D := by
  let M := D.pushforward π
  let F (f : LawSection M π) := M.pushforward f.val
  have hu (f : LawSection M π) := (hD.pushforward π).pushforward f.val
  have hl : ((Ideal.emptyOnly _).fubini F).Le D := by
    intro S hS
    refine (hD.small_iff_not_eventually _).mpr ?_
    intro hs
    obtain ⟨f,hf⟩ := LawSection.hit hD π hs
    have ht : (F f).Small S := not_not.mp (hS f)
    exact ((hu f).small_iff_not_eventually S).mp ht hf
  obtain ⟨K,hK,_,hk⟩ := sumDemand.lift hu hD hl
  exact ⟨K,hK,hk⟩

end InfinitaryCombinatorics.PCF
