import MorassTwoEmbeddings

/-! # Successor families in the object language

The terminal arrow of a left branch determines its action on all
terminal points. Naturality then fixes the images of terminal arrows.
Equality of right branches means equality on the truncation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate FixedBelow_d / morassTwoFixedBelow_m (D c m) in M :=
  ⟪(∀ i ∈ c, Level_d(m,i,i)) ∧
    (∀ i ∈ c, ∀ x, Label_d(D,i,x) → Point_d(m,i,x,x)) ∧
    ∀ j ∈ c, ∀ i e, Leg_d(D,i,j,e) → Image_d(m,i,j,e,e)⟫

set_predicate First_d / morassTwoFirst_m (D i e m) in M :=
  ⟪∀ x y, Label_d(D,i,x) → rd_entry0_sat_l(x,y,e) → Point_d(m,i,x,y)⟫

set_predicate Left_d / morassTwoLeft_m (D a b e m) in M :=
  ⟪Leg_d(D,a,b,e) ∧ FixedBelow_d(D,a,m) ∧ First_d(D,a,e,m)⟫

set_predicate Tail_d / morassTwoTail_m (c a b m) in M :=
  ⟪Level_d(m,c,a) ∧ ∀ y, Le_d(a,y) → Le_d(y,b) →
    ∃ x, Le_d(c,x) ∧ Le_d(x,a) ∧ Level_d(m,x,y)⟫

set_predicate Full_d / morassTwoFull_m (D c a m) in M :=
  ⟪∀ i j u v t, Le_d(c,i) → i ∈ j → Le_d(j,a) →
    Level_d(m,i,u) → Level_d(m,j,v) → Leg_d(D,u,v,t) →
    ∃ e, Leg_d(D,i,j,e) ∧ Image_d(m,i,j,e,t)⟫

set_predicate Right_d / morassTwoRight_m (D a b c m) in M :=
  ⟪c ∈ a ∧ FixedBelow_d(D,c,m) ∧ Tail_d(c,a,b,m) ∧
    (∃ e, Leg_d(D,c,a,e) ∧ First_d(D,c,e,m)) ∧ Full_d(D,c,a,m)⟫

set_predicate Amalgamation_d / morassTwoAmalgamation_m (D U i j a b) in M :=
  ⟪(∀ e, Leg_d(D,a,b,e) → ∃ f, Leg_d(U,i,j,f) ∧ Left_d(D,a,b,e,f)) ∧
    ∃ m c, Leg_d(U,i,j,m) ∧ Right_d(D,a,b,c,m) ∧
      ∀ f, Leg_d(U,i,j,f) → Equal_d(D,a,f,m) ∨ ∃ e, Left_d(D,a,b,e,f)⟫

theoremₛ Right_d.grows (h : Right_d D a b c m) (r : Embedding_d D a b m) :
    M.mem a b :=
  r.lt h.1 h.2.2.1.1

theoremₛ Right_d.not_left (h : Right_d D a b c m) (r : Embedding_d D a b m)
    (Z : M.Models ZF) : ¬ Left_d D a b e m := by
  intro p
  have eq := r.level_eq (.inr h.1) (p.2.1.1 c h.1) h.2.2.1.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ h.1)

theoremₛ Right_d.unique_cut (h : Right_d D a b c m) (k : Right_d D a b d m)
    (r : Embedding_d D a b m) (Z : M.Models ZF) (o : M.IsOrdinal a) : c = d := by
  rcases o.compare_eq_l Z.1 h.1 k.1 with e|e|e
  · exact e
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a
      (r.2.1.2.1 _ _ _ _ e (.inr k.1) h.2.2.1.1 k.2.2.1.1)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) a
    (r.2.1.2.1 _ _ _ _ e (.inr h.1) k.2.2.1.1 h.2.2.1.1)).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
