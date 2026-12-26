import MorassTwoOperations

/-! # Internal induction over the upper stages

Both inductions range over the model's ordinals. The common composites
below are ordinary codes for embeddings, not a primitive equality symbol
for external functions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate LiftsAt_d / morassTwoLiftsAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A c B f x y t, Cell_d(U,i,a,A) → Cell_d(U,k,c,B) →
    Leg_d(U,i,k,f) → x ∈ a → Level_d(f,x,y) → Across_d(D,y,c,t) →
    ∃ s g p, Across_d(D,x,a,s) ∧ Leg_d(U,i,k,g) ∧ Embedding_d(D,x,c,p) ∧
      Vertical_d(D,x,f,t,p) ∧ Vertical_d(D,x,s,g,p)⟫

set_predicate Bounded_d / morassTwoBounded_m (D U i k a c x b) in M :=
  ⟪x ∈ c ∧ Embedding_d(D,a,x,b) ∧ ∀ r, Across_d(D,x,c,r) →
    ∃ g, Leg_d(U,i,k,g) ∧ Vertical_d(D,a,b,r,g)⟫

set_predicate Crosses_d / morassTwoCrosses_m (D U i k a c f x z t) in M :=
  ⟪∃ w b s r p q, Bounded_d(D,U,i,k,a,c,w,b) ∧ Across_d(D,x,a,s) ∧
    Across_d(D,w,z,r) ∧ Embedding_d(D,a,z,p) ∧ Vertical_d(D,a,b,r,p) ∧
    Embedding_d(D,x,z,q) ∧ Vertical_d(D,x,s,p,q) ∧ Vertical_d(D,x,f,t,q)⟫

set_predicate SeparatesAt_d / morassTwoSeparatesAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A c B f g x y z t, Cell_d(U,i,a,A) → Cell_d(U,k,c,B) →
    Leg_d(U,i,k,f) → Leg_d(U,i,k,g) → x ∈ a → Level_d(f,x,y) → Level_d(g,x,z) →
    y ∈ z → Across_d(D,y,z,t) → Crosses_d(D,U,i,k,a,c,f,x,z,t)⟫

theoremₛ induction_lifts (Z : M.Models ZF) (o : M.IsOrdinal H)
    (step : ∀ k, M.mem k H → (∀ j, M.mem j k → LiftsAt_d D U j) → LiftsAt_d D U k) :
    ∀ k, M.mem k H → LiftsAt_d D U k := by
  obtainₛ X, read := ⟪k ∈ H | ¬ LiftsAt_d(D,U,k)⟫
  intro k kh
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,fail⟩⟩
  obtain ⟨ih,bad⟩ := (read _).mp m
  exact bad (step i ih fun j ji => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨o.transitive _ ih _ ji,n⟩) ji)

theoremₛ induction_separates (Z : M.Models ZF) (o : M.IsOrdinal H)
    (step : ∀ k, M.mem k H → (∀ j, M.mem j k → SeparatesAt_d D U j) → SeparatesAt_d D U k) :
    ∀ k, M.mem k H → SeparatesAt_d D U k := by
  obtainₛ X, read := ⟪k ∈ H | ¬ SeparatesAt_d(D,U,k)⟫
  intro k kh
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,fail⟩⟩
  obtain ⟨ih,bad⟩ := (read _).mp m
  exact bad (step i ih fun j ji => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨o.transitive _ ih _ ji,n⟩) ji)

end InfinitaryCombinatorics.Jensen.MorassTwo
