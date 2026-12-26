import InfinitaryCombinatorics.PCF.ShelahGuessingLocal
import InfinitaryCombinatorics.Principles.CoherentLists.Regular

/-! # Local guessing above an uncountable regular predecessor

The short clubs are constructed uniformly from charts, without an
assumption about cardinal exponentiation. The meeting hypothesis is used
only for the implication from W to the local guessing principle.
-/

namespace InfinitaryCombinatorics
open Cardinal ShelahGuessing
universe u
variable {χ : Cardinal.{u}}

theorem ShelahGuessing.W.of_regular (hr : χ.IsRegular) (ht : ℵ₁ < χ) : W χ :=
  (CoherentLists.of_regular hr ht).to_W ht.le

theorem ShelahGuessing.pr_of_regular (hr : χ.IsRegular) (ht : ℵ₁ < χ)
    (meet : H ℵ₁ χ) :
    Pr (Order.succ χ) ℵ₁ :=
  (W.of_regular hr ht).pr ht.le meet

namespace PCF

theorem ShelahStrong.pr_of_regular (h : ShelahStrong.{u}) (hr : χ.IsRegular)
    (ht : ℵ₁ < χ) : Pr (Order.succ χ) ℵ₁ :=
  h.pr_of_W ht.le (.of_regular hr ht)

theorem ShelahStrong.failure_at_successor (h : ShelahStrong.{u}) (ht : ℵ₁ < χ)
    (fail : ¬ Pr (Order.succ χ) ℵ₁) :
    χ.IsSingular ∧ ¬ CoherentLists χ ∧ ¬ WeakSquare χ ∧ ¬ JensenSquare χ := by
  have hinf := (aleph0_lt_aleph_one.trans ht).le
  have notReg : ¬ χ.IsRegular := fun hr => fail (h.pr_of_regular hr ht)
  have nolist : ¬ CoherentLists χ := fun ls => fail (h.pr_of_lists ht.le ls)
  have weak : ¬ WeakSquare χ := fun sq => nolist (.of_weakSquare sq)
  exact ⟨⟨hinf,fun eq => notReg ⟨hinf,eq.ge⟩⟩,nolist,weak,fun sq => weak (sq.weak hinf)⟩

end PCF
end InfinitaryCombinatorics
