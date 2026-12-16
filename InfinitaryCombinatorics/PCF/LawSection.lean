import InfinitaryCombinatorics.PCF.JointLawSample

/-!
# Real sections through an arbitrary positive event over a fixed marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

abbrev LawSection (L : Ideal Z) (π : X → Z) :=
  {f : Z → X // L.Eventually (fun z => π (f z) = z)}

theorem LawSection.hit (hD : D.IsUltrafilterDual) (π : X → Z) {S : X → Prop}
    (hs : D.Eventually S) :
    ∃ f : LawSection (D.pushforward π) π, (D.pushforward π).Eventually (fun z => S (f.val z)) := by
  classical
  have hx : ∃ x, S x := by
    by_contra! hn
    exact hD.1.not_eventually_of_forall_not hn hs
  let P (z : Z) := ∃ x, π x = z ∧ S x
  let f (z : Z) := if h : P z then h.choose else hx.choose
  have ht : (D.pushforward π).Eventually P :=
    D.eventually_mono hs fun x h => ⟨x,rfl,h⟩
  have hm (z) (h : P z) : π (f z) = z ∧ S (f z) := by
    rw [show f z = h.choose from dif_pos h]
    exact h.choose_spec
  exact ⟨⟨f, (D.pushforward π).eventually_mono ht fun z h => (hm z h).1⟩,
    (D.pushforward π).eventually_mono ht fun z h => (hm z h).2⟩

end InfinitaryCombinatorics.PCF
