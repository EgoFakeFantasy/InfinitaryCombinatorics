import InfinitaryCombinatorics.PCF.MovingTriangleSupply
import InfinitaryCombinatorics.PCF.JointLabelProduct
import InfinitaryCombinatorics.PCF.GraphReadout

/-!
# A low signal for a missing positive test
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

noncomputable section

def gateSignal (V : X → Ideal A) (Z : Set X) (i : A) (x : X) : Ideal A := by
  classical
  exact if x ∈ Z then V x else Ideal.excludePoint i

theorem gateSignal.eq_of_mem (hx : x ∈ Z) :
    gateSignal V Z i x = V x := by
  classical
  exact if_pos hx

theorem gateSignal.eq_of_not_mem (hx : x ∉ Z) :
    gateSignal V Z i x = Ideal.excludePoint i := by
  classical
  exact if_neg hx

theorem gateSignal.ultra (hu : ∀ x, (V x).IsUltrafilterDual)
    (Z : Set X) (i : A) (x : X) : (gateSignal V Z i x).IsUltrafilterDual := by
  by_cases hx : x ∈ Z
  · rw [gateSignal.eq_of_mem hx]; exact hu x
  rw [gateSignal.eq_of_not_mem hx]
  exact Ideal.excludePoint_isUltrafilterDual _

end

end InfinitaryCombinatorics.PCF
