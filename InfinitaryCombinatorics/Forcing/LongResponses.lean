import InfinitaryCombinatorics.Forcing.LongSlalom

/-! Transport a two-step witness to the limit through a commuting
triangle. Injectivity on the first stage recovers an actual name there
from a name whose individual entries belong to the image. -/
namespace InfinitaryCombinatorics.Forcing.LongLimit
open Set Cardinal Invariants Invariants.Relational

variable {A B C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  [CompleteBooleanAlgebra C] {E : ℕ → Type} {R : ∀ n, ℕ → E n → Prop}

theorem transport {e : CompleteLatticeHom A B} (inj : Function.Injective e)
    (d : CompleteLatticeHom A C)
    (factor : ∃ g : CompleteLatticeHom C B, ∀ a, g (d a) = e a)
    {y : ∀ n, E n → C} (hy : PartitionName y)
    (hit : ∀ v, PartitionName v → tailValue R (liftName d v) y = ⊤) :
    ∃ z : ∀ n, E n → B, PartitionName z ∧
      ∀ x, PartitionName x → (∀ n a, x n a ∈ range e) → tailValue R x z = ⊤ := by
  obtain ⟨g,comm⟩ := factor
  refine ⟨_,hy.liftName g,fun x hx old => ?_⟩
  choose v hv using old
  have part : PartitionName v := by
    refine ⟨fun n => inj ?_,fun n a b ne => inj ?_⟩
    · simp only [map_iSup,hv,map_top,hx.1]
    rw [map_inf,hv,hv,map_bot,hx.2 n a b ne]
  have eq : x = liftName g (liftName d v) :=
    funext fun n => funext fun a => ((comm _).trans (hv n a)).symm
  rw [eq,lift_tail,hit v part,map_top]

end InfinitaryCombinatorics.Forcing.LongLimit
