import Formalizations.CHBracket.CoherentChoice
import Formalizations.CHBracket.ExtendIso

/-!
# Forcing equivalence for any two presentations of the iteration

The isomorphisms are chosen simultaneously at all cuts, including
the final cut. Both the stage algebras and their complete embeddings
are compared.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace CS
variable {D : Λ → Type} {s t u : WithTop Λ} {M N : System.{0} (WithTop Λ)}

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem compatibleIso (a : Iterates M D) (b : Iterates N D) :
    ∃ e : ∀ t, M.BA t ≃o N.BA t, ∀ s t, ∀ l : s ≤ t, ∀ x,
      e t (M.incl l x) = N.incl l (e s x) := by
  let U (s : WithTop Λ) := M.BA s ≃o N.BA s
  let R (s t : WithTop Λ) (l : s < t) (f : U s) (g : U t) :=
    ∀ x, g (M.incl l.le x) = N.incl l.le (f x)
  have step (t : WithTop Λ) (e : ∀ i : Iio t, U i.val)
      (h : ∀ i j : Iio t, ∀ l : i.val < j.val, R _ _ l (e i) (e j)) :
      ∃ f : U t, ∀ i : Iio t, R _ _ (mem_Iio.mp i.property) (e i) f := by
    apply extend a b (e := e)
    intro i j l x
    rcases l.eq_or_lt with rfl|k
    · rw [M.incl_refl,N.incl_refl]
    exact h i j k x
  obtain ⟨e,h⟩ := family U R step
  refine ⟨e,fun s t l x => ?_⟩
  rcases l.eq_or_lt with rfl|k
  · rw [M.incl_refl,N.incl_refl]
  exact h _ _ k x

theorem compareCharts [∀ i, Inhabited (D i)] (a : Iterates M D) :
    ∃ e : ∀ t, Plan.BA D t ≃o M.BA t, ∀ s t, ∀ l : s ≤ t, ∀ x,
      e t (Plan.includeAt D l x) = M.incl l (e s x) :=
  compatibleIso (charts D) a

theorem fullIso (a : Iterates M (@Chip Λ _)) :
    Nonempty (Completion (Iter Λ) ≃o M.BA ⊤) := by
  obtain ⟨e,_⟩ := compareCharts a
  exact ⟨e ⊤⟩

end CS

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
