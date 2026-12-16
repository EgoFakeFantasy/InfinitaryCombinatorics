import InfinitaryCombinatorics.PCF.SignalTests

/-!
# The exact high reading forces recovery of the original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem gateSignal.recover (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hB : JechSystem a B) (hu : ∀ x, (V x).IsUltrafilterDual)
    (hU : U.IsUltrafilterDual) (hi : a i < τ)
    (ht : HasTrueCofinality
      (frame a (U.fubini fun y => gateSignal V Z i (e y))) (length τ)) :
    U.Eventually (fun y => e y ∈ Z) ∧
      HasTrueCofinality (frame a (U.fubini fun y => V (e y))) (length τ) := by
  have hW := hU.fubini (fun y => gateSignal V Z i (e y))
    (fun y => gateSignal.ultra hu Z i (e y))
  have hneg := ((hB.readout_iff hr hp hp hW.1 id).mp ht).2 _ hi
  have hpos := ((hB.readout_iff hr hp hp (Ideal.excludePoint_isProper i) id).mp
    (principal_tcf a hr i)).1
  have hz : U.Eventually fun y => e y ∈ Z := by
    change U.Eventually fun y => (gateSignal V Z i (e y)).Eventually
      (fun t => t ∉ B (a i)) at hneg
    refine U.eventually_mono hneg fun y hy => ?_
    by_contra hn
    rw [gateSignal.eq_of_not_mem hn] at hy
    exact (not_not.mp hy) (not_not.mp hpos)
  refine ⟨hz,?_⟩
  have he : (U.fubini fun y => gateSignal V Z i (e y)) =
      (U.fubini fun y => V (e y)) := by
    rw [← gateSignal.restrict_sum U (fun y => V (e y)) i hz]
    rfl
  exact he ▸ ht

end InfinitaryCombinatorics.PCF
