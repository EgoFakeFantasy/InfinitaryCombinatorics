import MorassTwoAmalgamation

/-! # The upper table in the object language

The lower and upper tables use the same row format. Every upper
entry is interpreted against the one lower diagram `D`. At a limit
all three unions are required, including the terminal row of points
and all the arrows arriving there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Triple_d / morassTwoTriple_m (D U i j k a) in M :=
  ⟪(∀ f g, Leg_d(U,i,j,f) → Leg_d(U,j,k,g) →
      ∃ h, Leg_d(U,i,k,h) ∧ Vertical_d(D,a,f,g,h)) ∧
    ∀ h, Leg_d(U,i,k,h) → ∃ f g, Leg_d(U,i,j,f) ∧ Leg_d(U,j,k,g) ∧ Vertical_d(D,a,f,g,h)⟫

set_predicate Join_d / morassTwoJoin_m (D U i k a f g) in M :=
  ⟪∃ j ∈ k, i ∈ j ∧ ∃ t p q, Leg_d(U,j,k,t) ∧ Leg_d(U,i,j,p) ∧ Leg_d(U,i,j,q) ∧
    Vertical_d(D,a,p,t,f) ∧ Vertical_d(D,a,q,t,g)⟫

set_predicate LevelUnion_d / morassTwoLevelUnion_m (U k b) in M :=
  ⟪∀ y ∈ b, ∃ i ∈ k, ∃ a A f, Cell_d(U,i,a,A) ∧ Leg_d(U,i,k,f) ∧
    ∃ x ∈ a, Level_d(f,x,y)⟫

set_predicate PointUnion_d / morassTwoPointUnion_m (D U k b) in M :=
  ⟪∀ y v, Le_d(y,b) → Label_d(D,y,v) →
    ∃ i ∈ k, ∃ a A f x u, Cell_d(U,i,a,A) ∧ Leg_d(U,i,k,f) ∧
      Le_d(x,a) ∧ Label_d(D,x,u) ∧ Level_d(f,x,y) ∧ Point_d(f,x,u,v)⟫

set_predicate ArrowUnion_d / morassTwoArrowUnion_m (D U k b) in M :=
  ⟪∀ u v t, Le_d(v,b) → Leg_d(D,u,v,t) →
    ∃ i ∈ k, ∃ a A f x y e, Cell_d(U,i,a,A) ∧ Leg_d(U,i,k,f) ∧
      Le_d(y,a) ∧ Leg_d(D,x,y,e) ∧ Level_d(f,x,u) ∧ Level_d(f,y,v) ∧ Image_d(f,x,y,e,t)⟫

set_predicate Limit_d / morassTwoLimit_m (D U k b) in M :=
  ⟪(∀ i ∈ k, ∀ a A f g, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) →
      Leg_d(U,i,k,g) → Join_d(D,U,i,k,a,f,g)) ∧
    LevelUnion_d(U,k,b) ∧ PointUnion_d(D,U,k,b) ∧ ArrowUnion_d(D,U,k,b)⟫

set_predicate Transition_d / morassTwoTransition_m (D U k b) in M :=
  ⟪(∀ i ∈ k, ∀ a A f, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) → Embedding_d(D,a,b,f)) ∧
    (∀ j ∈ k, ∀ i ∈ j, ∀ a A, Cell_d(U,i,a,A) → Triple_d(D,U,i,j,k,a)) ∧
    (∀ i ∈ k, ∀ a A, Cell_d(U,i,a,A) → Formula.satisfies_isSuccessor_iff(k,i) →
      Amalgamation_d(D,U,i,k,a,b)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(k) → Limit_d(D,U,k,b))⟫

set_predicate Stages_d / morassTwoStages_m (D U H) in M :=
  ⟪Table_d(U,H) ∧ ∀ k ∈ H, ∀ b B, Cell_d(U,k,b,B) →
    Formula.satisfies_isOrdinal_iff(b) ∧ (∃ x, x ∈ b) ∧ Transition_d(D,U,k,b)⟫

theoremₛ Stages_d.row (s : Stages_d D U H) (kH : M.mem k H) (t : Cell_d U k b B) :
    Transition_d D U k b := (s.2 _ kH _ _ t).2.2

theoremₛ Stages_d.ord (s : Stages_d D U H) (kH : M.mem k H) (t : Cell_d U k b B) :
    M.IsOrdinal b := (s.2 _ kH _ _ t).1

theoremₛ Transition_d.map (s : Transition_d D U k b) (t : Cell_d U i a A)
    (r : Leg_d U i k f) : Embedding_d D a b f :=
  s.1 _ r.1 _ _ _ t r

theoremₛ Transition_d.triple (s : Transition_d D U k b) (ij : M.mem i j)
    (jk : M.mem j k) (t : Cell_d U i a A) : Triple_d D U i j k a := s.2.1 _ jk _ ij _ _ t

theoremₛ Transition_d.step (s : Transition_d D U k b) (z : M.SuccessorOf k i)
    (t : Cell_d U i a A) : Amalgamation_d D U i k a b :=
  s.2.2.1 _ z.predecessor_mem _ _ t z

theoremₛ Transition_d.limit (s : Transition_d D U k b) (l : M.IsLimitOrdinal k) :
    Limit_d D U k b := s.2.2.2 l

end InfinitaryCombinatorics.Jensen.MorassTwo
