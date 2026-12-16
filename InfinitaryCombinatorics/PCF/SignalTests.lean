import InfinitaryCombinatorics.PCF.SignalSwitch

/-!
# Positive tests at every input without changing the chosen sum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem gateSignal.positive
    (hi : i ∈ B τ) (hh : ∀ x ∈ Z, (V x).Eventually (B τ)) (x : X) :
    (gateSignal V Z i x).Eventually (B τ) := by
  by_cases hx : x ∈ Z
  · rw [gateSignal.eq_of_mem hx]; exact hh x hx
  rw [gateSignal.eq_of_not_mem hx]
  exact not_not.mpr hi

theorem gateSignal.restrict_sum (D : Ideal X) (V : X → Ideal A)
    (i : A) (hz : D.Eventually Z) : D.fubini (gateSignal V Z i) = D.fubini V := by
  apply Ideal.ext
  intro S
  change D.Eventually (fun x => (gateSignal V Z i x).Small S) ↔
    D.Eventually fun x => (V x).Small S
  constructor
  · intro hh
    exact D.eventually_mono (D.eventually_and hh hz) fun x hx =>
      (gateSignal.eq_of_mem hx.2 (V := V) (i := i)) ▸ hx.1
  intro hh
  refine D.eventually_mono (D.eventually_and hh hz) fun x hx => ?_
  rw [gateSignal.eq_of_mem hx.2]
  exact hx.1

end InfinitaryCombinatorics.PCF
