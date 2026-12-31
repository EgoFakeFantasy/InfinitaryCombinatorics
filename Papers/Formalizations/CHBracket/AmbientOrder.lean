import Formalizations.CHBracket.GroundOrder
import Formalizations.CHBracket.TestAlgebra
import Formalizations.CHBracket.GroundEntries

/-!
# The positive cone as a poset in the full set universe
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.Model.Forcing.Internal
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}


theorem entry_iff (x y z : 𝕍) : Entry_d sets x y z ↔ ZFSet.pair x y ∈ z := by
  constructor
  · rintro ⟨p,h,k⟩
    rw [← (Axiomatization.kpair_iff _ _ _).mp h]
    exact k
  exact fun m => ⟨_,(Axiomatization.kpair_iff _ _ _).mpr rfl,m⟩

theorem mem_carrier (A : Type) [CompleteBooleanAlgebra A] (x : 𝕍) :
    x ∈ carrier A ↔ ∃ a : A, a ≠ ⊥ ∧ labels A a = x := by
  rw [carrier,labelSet,ZFSet.mem_range]
  exact ⟨fun ⟨a,t⟩ => ⟨_,a.property,t⟩,fun ⟨a,h,t⟩ => ⟨⟨a,h⟩,t⟩⟩

theorem mem_order (A : Type) [CompleteBooleanAlgebra A] (x y : 𝕍) :
    Entry_d sets x y (order A) ↔
      ∃ a b : A, a ≠ ⊥ ∧ a ≤ b ∧ labels A a = x ∧ labels A b = y := by
  rw [entry_iff,order,ZFSet.mem_range]
  exact ⟨fun ⟨w,t⟩ => ⟨_,_,w.property.1,w.property.2,ZFSet.pair_inj.mp t⟩,
    fun ⟨a,b,h,l,t⟩ => ⟨⟨(a,b),h,l⟩,ZFSet.pair_inj.mpr t⟩⟩

theorem mem_label (x : A) : sets.mem (labels A x) (carrier A) ↔ x ≠ ⊥ :=
  label_mem {a | a ≠ (⊥ : A)} x

theorem entry_label (x y : A) :
    Entry_d sets (labels A x) (labels A y) (order A) ↔ x ≠ ⊥ ∧ x ≤ y := by
  rw [mem_order]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  exact ⟨by rintro ⟨a,b,k,l,rfl,rfl⟩;exact ⟨k,l⟩,fun h => ⟨x,y,h.1,h.2,rfl,rfl⟩⟩

theorem ambient_order (A : Type) [CompleteBooleanAlgebra A] :
    Cond_order_d sets (carrier A) (order A) (carrier A) := by
  constructor
  · intro p hp
    obtain ⟨x,k,rfl⟩ := (mem_carrier A _).mp hp
    exact (entry_label _ _).mpr ⟨k,le_rfl⟩
  · intro p q r hp hq hr l m
    obtain ⟨x,k,rfl⟩ := (mem_carrier A _).mp hp
    obtain ⟨y,_,rfl⟩ := (mem_carrier A _).mp hq
    obtain ⟨z,_,rfl⟩ := (mem_carrier A _).mp hr
    exact (entry_label _ _).mpr ⟨k,((entry_label _ _).mp l).2.trans ((entry_label _ _).mp m).2⟩
  intro p _ h
  obtain ⟨x,y,k,l,_,e⟩ := (mem_order A _ _).mp h
  exact False.elim (ZFSet.mem_irrefl _ ((mem_carrier A _).mpr ⟨_,ne_bot_of_le_ne_bot k l,e⟩))

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
