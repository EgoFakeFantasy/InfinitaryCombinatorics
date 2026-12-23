import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Small.Basic

/-! A small system of finite input types, closed under the actual
disjoint sums used in the diagonal step. Each injection is retained.
Even equipotent objects may carry different chosen probabilities. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

inductive PinShape where
  | single
  | block (n : ℕ)
  | pair (left right : PinShape)

def PinShape.carrier : PinShape → Type
  | .single => Unit
  | .block n => Fin n
  | .pair i j => i.carrier ⊕ j.carrier

class PinSet (F : Type) extends Fintype F where
  coded : ∃ i : PinShape, i.carrier = F

attribute [instance 80] PinSet.toFintype

instance : PinSet Unit where
  toFintype := inferInstance
  coded := ⟨.single,rfl⟩

instance (n : ℕ) : PinSet (Fin n) where
  toFintype := inferInstance
  coded := ⟨.block n,rfl⟩

instance {F G : Type} [h : PinSet F] [k : PinSet G] : PinSet (F ⊕ G) where
  toFintype := inferInstance
  coded := by
    obtain ⟨i,e⟩ := h.coded
    obtain ⟨j,d⟩ := k.coded
    exact ⟨.pair i j,by rw [PinShape.carrier,e,d]⟩

instance (F : Type) : Subsingleton (PinSet F) where
  allEq := by
    rintro @⟨a,h⟩ @⟨b,g⟩
    cases Subsingleton.elim a b
    rfl

abbrev PinDomain := Σ F : Type, PinSet F

theorem PinDomain.shape_injective :
    Function.Injective (fun p : PinDomain => p.2.coded.choose) := by
  rintro ⟨F,h⟩ ⟨G,k⟩ eq
  have e : F = G :=
    h.coded.choose_spec.symm.trans ((congrArg PinShape.carrier eq).trans k.coded.choose_spec)
  subst G
  cases Subsingleton.elim h k
  rfl

instance : Small.{0} PinDomain :=
  small_of_injective PinDomain.shape_injective

theorem PinDomain.represents (F : Type) [Fintype F] :
    ∃ p : PinDomain, Nonempty (F ≃ p.1) :=
  ⟨⟨Fin (Fintype.card F),inferInstance⟩,⟨Fintype.equivFin F⟩⟩

theorem PinDomain.represents_map {F G : Type} [Fintype F] [Fintype G] (d : F ↪ G) :
    ∃ (p q : PinDomain) (f : F ≃ p.1) (g : G ≃ q.1) (u : p.1 ↪ q.1),
      ∀ x, u (f x) = g (d x) := by
  obtain ⟨p,⟨f⟩⟩ := PinDomain.represents F
  obtain ⟨q,⟨g⟩⟩ := PinDomain.represents G
  refine ⟨p,q,f,g,(f.symm.toEmbedding.trans d).trans g.toEmbedding,?_⟩
  intro x
  change g (d (f.symm (f x))) = _
  rw [f.symm_apply_apply]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
