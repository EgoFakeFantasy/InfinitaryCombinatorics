import Formalizations.CHBracket.CollapseNames
import Formalizations.CHBracket.DomainReading

/-!
# The last collapse preserves and reflects the extension order

The comparison of two graph names is tested below the stronger
intermediate condition. As the payments of a plan are locally
constant, it gives equality at every address in that condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

variable (lt : (i : WithTop Λ) < t)

theorem erased_back (h : q ≤ p) (x : A Λ) :
    (segment D lt).back (erase_mono i h) x = pull h x := by
  rw [back_eq]
  apply (erase i p).val.chart.inj
  rw [apply_pull]
  exact (apply_pull h x).symm

theorem collapse_mono : Monotone (collapseName (D := D) lt) := by
  intro q p h
  let G := segment D lt
  have l := erase_mono i h
  refine ⟨l,fun ν d => ?_⟩
  change cone (erase i q) ⊓ quotePay lt p ν d ≤ quotePay lt q ν d
  by_cases e : ν ∈ slotSet i p
  · apply G.avoid_or
    intro x
    by_cases k : p.pay i ν (G.back l x) = d
    · refine .inl ((read_quote lt le_rfl x ν d).mpr ⟨Extends.dom h e,?_⟩)
      rw [Segment.back_id]
      rw [show G.back l x = _ from erased_back lt h x,pay_pull h x i ν e] at k
      exact k
    exact .inr (reject_quote lt l x ν d k)
  rw [quotePay,ite_eq_right e,inf_bot_eq]
  exact bot_le

theorem collapse_le (h : collapseName lt q ≤ collapseName lt p) : q ≤ p := by
  let G := segment D lt
  have l : erase i q ≤ erase i p := h.1
  have test (ν) (e : ν ∈ slotSet i p) (x : A Λ) :
      ν ∈ slotSet i q ∧ q.pay i ν x = p.pay i ν (G.back l x) := by
    let d := p.pay i ν (G.back l x)
    have hp := (read_quote lt l x ν d).mpr ⟨e,rfl⟩
    have u : G.At (erase i q) x (quotePay lt q ν d) :=
      ((G.at_of_le (le_refl (cone (erase i q))) x).meet hp).mono (h.2 ν d)
    have v := (read_quote lt (p := q) le_rfl x ν d).mp u
    rwa [Segment.back_id] at v
  refine level_le l (fun ν e => (test ν e default).1) (fun ν e x => ?_)
  have k := (test ν e x).2.symm
  unfold G at k
  rwa [back_eq] at k

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
