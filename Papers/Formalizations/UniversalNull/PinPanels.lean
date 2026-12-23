import Formalizations.UniversalNull.PinSet

/-! Bundling the input indices compresses a family of tables without
identifying the entries belonging to any two different finite types. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

def packSingle {X : Type} (f : ∀ F : Type, [PinSet F] → X) (a : PinDomain) :=
  @f a.1 a.2

def packPair {X : Type} (f : ∀ F G : Type, [PinSet F] → [PinSet G] → X)
    (a b : PinDomain) := @f a.1 b.1 a.2 b.2

def packArrows {X : Type} (f : ∀ F G : Type, [PinSet F] → [PinSet G] → (F ↪ G) → X)
    (a b : PinDomain) := @f a.1 b.1 a.2 b.2

theorem packSingle_inj {X : Type} : Function.Injective (packSingle (X := X)) := by
  intro f g h
  funext F p
  exact congrFun h ⟨F,p⟩

theorem packPair_inj {X : Type} : Function.Injective (packPair (X := X)) := by
  intro f g h
  funext F G p q
  exact congrFun (congrFun h ⟨F,p⟩) ⟨G,q⟩

theorem packArrows_inj {X : Type} : Function.Injective (packArrows (X := X)) := by
  intro f g h
  funext F G p q
  exact congrFun (congrFun h ⟨F,p⟩) ⟨G,q⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
