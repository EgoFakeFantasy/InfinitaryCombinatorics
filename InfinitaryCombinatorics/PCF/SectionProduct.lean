import InfinitaryCombinatorics.PCF.SectionLift

/-!
# Every small sum of sections preserves the entire marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

def sectionProduct (U : Ideal Y) (L : Ideal Z) : Ideal (Y × Z) :=
  U.fubini fun y => L.pushforward (Prod.mk y)

def sectionEval (f : Y → LawSection L π) (t : Y × Z) := (f t.1).val t.2

theorem sectionProduct.ultra (hU : U.IsUltrafilterDual) (hL : L.IsUltrafilterDual) :
    (sectionProduct U L).IsUltrafilterDual :=
  hU.fubini _ fun _ => hL.pushforward _

theorem sectionProduct.exact (hU : U.IsUltrafilterDual) (f : Y → LawSection L π) :
    (sectionProduct U L).pushforward (π ∘ sectionEval f) = L := by
  refine Ideal.ext fun S => ?_
  change (U.Eventually (fun y => L.Small (fun z => S (π ((f y).val z))))) ↔ L.Small S
  constructor
  · intro hh
    by_contra hn
    apply hU.1.not_eventually_of_forall_not _ hh
    intro y hy
    exact hn (L.subset_small (L.union_small hy (f y).property) fun z hz =>
      or_iff_not_imp_right.mpr fun he => (not_not.mp he).symm ▸ hz)
  intro hh
  refine U.eventually_of_forall fun y => L.subset_small (L.union_small hh (f y).property) ?_
  intro z hz
  exact or_iff_not_imp_right.mpr fun he => not_not.mp he ▸ hz

end InfinitaryCombinatorics.PCF
