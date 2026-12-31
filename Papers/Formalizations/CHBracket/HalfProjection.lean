import Formalizations.CHBracket.HalfStage
import Formalizations.CHBracket.Cuts
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# Projecting away the collapse

A condition below the image of a chart may restrict the Sacks real.
The old payment is transported along the pullback of the stronger
Sacks chart. Every earlier payment is retained by the projection.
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

def slotSet (i : Λ) (p : Plan D t) := {ν | (i,ν) ∈ p.dom}

theorem slots_small (i : Λ) (p : Plan D t) : (slotSet i p).Countable :=
  p.count.preimage (f := Prod.mk i) (fun _ _ e => (Prod.mk.inj e).2)

theorem unpaid {j : Λ} {ν} (h : (j,ν) ∈ a.val.dom) : j ≠ i := by
  rintro rfl
  exact a.property _ h

theorem erase_le_attach (lt : (i : WithTop Λ) < t) (a : Half D i t)
    (w : Payment (D := D) i) : erase i (attach lt a w) ≤ a := by
  refine ⟨fun _ h => .inr h,fun _ h => ⟨.inl h,unpaid h⟩,fun x => ⟨x,rfl,?_⟩⟩
  intro j ν e
  have ne := unpaid e
  simp [erase,attach,ne]

theorem attach_pay (lt : (i : WithTop Λ) < t) (a : Half D i t)
    (w : Payment (D := D) i) {ν} (e : ν ∈ w.dom) (x) :
    (attach lt a w).pay i ν x = w.val ν x := by
  simp [attach,e]

theorem level_le (l : erase i q ≤ erase i p) (dom : slotSet i p ⊆ slotSet i q)
    (pay : ∀ ν ∈ slotSet i p, ∀ x, p.pay i ν (pull (show (erase i q).val ≤ (erase i p).val
      from l) x) = q.pay i ν x) : q ≤ p := by
  have r : (erase i q).val ≤ (erase i p).val := l
  have supp := Extends.supp r
  refine ⟨supp,?_,fun x => ⟨pull r x,apply_pull r x,?_⟩⟩
  · rintro ⟨j,ν⟩ e
    by_cases h : j = i
    · subst j
      exact dom e
    exact (Extends.dom r ⟨e,h⟩).1
  intro j ν e
  by_cases h : j = i
  · subst j
    exact pay _ e _
  simpa only [erase,ite_eq_right h] using pay_pull r x j ν ⟨e,h⟩

theorem erase_proj (lt : (i : WithTop Λ) < t) :
    IsProjection (erase (D := D) (t := t) i) where
  mono := erase_mono _
  dense a := ⟨a.val,(erase_val a).le⟩
  lift := by
    intro p a h
    have l : a.val ≤ (erase i p).val := h
    let w : Payment (D := D) i :=
      ⟨slotSet i p,slots_small i p,fun ν x => p.pay i ν (pull l x),
        fun ν _ _ e => p.early _ _ _ _ ((tri_pull l).atCut.mpr e),
        fun ν => (p.flat i ν).comp (tri_pull l).cont⟩
    have sub := erase_le_attach lt a w
    have u := sub.trans h
    refine ⟨attach lt a w,level_le u (fun ν e => .inr ⟨ν,e,rfl⟩) ?_,sub⟩
    intro ν e x
    rw [attach_pay lt a w e]
    exact congrArg (p.pay i ν) ((erase i p).val.chart.inj
      ((apply_pull (show (erase i (attach lt a w)).val ≤ (erase i p).val from u) x).trans
        (apply_pull l x).symm))

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
