import Formalizations.CHBracket.Address
import Formalizations.CHBracket.Tower

/-!
# Dependent choice of a compatible family along a well-order

The type of the next choice need not be known to be inhabited until
all earlier choices have been made coherently.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace CS
variable {D : Λ → Type} {s t u : WithTop Λ} {M N : System.{0} (WithTop Λ)}

theorem family {J : Type} [LinearOrder J] [WellFoundedLT J] (U : J → Type)
    (R : ∀ i j, i < j → U i → U j → Prop)
    (step : ∀ j, ∀ e : ∀ i : Iio j, U i.val,
      (∀ i k : Iio j, ∀ l : i.val < k.val, R _ _ l (e i) (e k)) →
        ∃ f : U j, ∀ i : Iio j, R _ _ (mem_Iio.mp i.property) (e i) f) :
    ∃ e : ∀ i, U i, ∀ i j, ∀ l : i < j, R _ _ l (e i) (e j) := by
  let ok (j : J) (v : ∀ i, i < j → Option (U i)) (x : U j) :=
    ∀ i, ∀ l : i < j, ∃ y, v i l = some y ∧ R i j l y x
  let pick (j : J) (v : ∀ i, i < j → Option (U i)) :=
    if h : ∃ x, ok j v x then some h.choose else none
  have wf : WellFounded (fun i j : J => i < j) := wellFounded_lt
  let v := wf.fix (C := fun i => Option (U i)) pick
  have eq (j) : v j = pick j (fun i _ => v i) := WellFounded.fix_eq wf pick j
  have good (j) : ∃ x, v j = some x ∧ ok j (fun i _ => v i) x := by
    induction j using wf.induction with
    | h j ih =>
      choose e he using fun i : Iio j => ih _ (mem_Iio.mp i.property)
      have prev (i k : Iio j) (l : i.val < k.val) : R _ _ l (e i) (e k) := by
        obtain ⟨x,a,b⟩ := (he k).2 i.val l
        exact (Option.some.inj (a.symm.trans (he i).1)) ▸ b
      obtain ⟨f,hf⟩ := step j e prev
      have a : ∃ x, ok j (fun i _ => v i) x :=
        ⟨f,fun i l => ⟨e ⟨i,l⟩,(he ⟨i,l⟩).1,hf ⟨i,l⟩⟩⟩
      exact ⟨a.choose,(eq _).trans (dite_eq_left a),a.choose_spec⟩
  choose e he using good
  refine ⟨e,fun i j l => ?_⟩
  obtain ⟨x,a,b⟩ := (he j).2 i l
  exact (Option.some.inj (a.symm.trans (he i).1)) ▸ b

end CS

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
