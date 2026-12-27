import MorassTwoPaddedMove

/-! # The same entrance after every earlier left branch

Prepending any left branch to a right step does not alter its
entrance below the old top. This identifies the maps on all
incoming horizontal arrows, not just their values on old points.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}


set_predicate CarriesAt_d / morassTwoCarriesAt_m (D a h i b t) in M :=
  ⟪Pivot_d(D,a,h,i,b,t) ∧
    ∀ l e, Leg_d(D,l,i,e) → ∃ r, Leg_d(D,l,b,r) ∧ Image_d(h,l,i,e,r) ∧ Product_d(e,t,r)⟫

set_predicate CommonEntrance_d / morassTwoCommonEntrance_m (D U j k l a b i t n) in M :=
  ⟪(∃ g h, Leg_d(U,j,k,g) ∧ FixedBelow_d(D,a,g) ∧
    Leg_d(U,j,l,h) ∧ Vertical_d(D,a,g,n,h) ∧ CarriesAt_d(D,a,h,i,b,t)) ∧
    ∀ g h, Leg_d(U,j,k,g) → FixedBelow_d(D,a,g) → Leg_d(U,j,l,h) →
      Vertical_d(D,a,g,n,h) → CarriesAt_d(D,a,h,i,b,t)⟫

theoremₛ Pivot_d.carries (piv : Pivot_d D a h i b t)
    (st : Stage Z D N) (bn : M.mem b N) (oa : M.IsOrdinal a) (em : Embedding_d D a c h) :
    CarriesAt_d D a h i b t := by
  refine ⟨piv,?_⟩
  intro j e m
  obtain ⟨r,l,w⟩ := st.compose bn m piv.2.2.1
  exact ⟨r,l,piv.2.2.image_product (em.cut oa piv.1 piv.2.1) st bn m l w,w⟩

theoremₛ Vertical_d.after_fixed (prod : Vertical_d D a g n h)
    (oa : M.IsOrdinal a) (ia : M.mem i a) (fix : FixedBelow_d D a g)
    (right : Right_d D b c i n) (leg : Leg_d D i b t) (first : First_d D i t n) :
    Pivot_d D a h i b t := by
  have sub := oa.transitive _ ia
  have left := right.2.1
  refine ⟨.inr ia,prod.1 _ _ _ (.inr ia) (fix.1 _ ia) right.2.2.1.1,
    leg,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ x => prod.1 _ _ _ (.inr (sub _ x)) (fix.1 _ (sub _ x)) (left.1 _ x)
  · intro k ki x lab
    exact prod.2.1 _ _ _ _ _ (.inr (sub _ ki)) lab (fix.1 _ (sub _ ki))
      (fix.2.1 _ (sub _ ki) _ lab) (left.2.1 _ ki _ lab)
  · intro k ki j e m
    have ka := sub _ ki
    exact prod.2.2 _ _ _ _ _ _ _ (.inr ka) m
      (fix.1 _ (oa.transitive _ ka _ m.1)) (fix.1 _ ka)
      (fix.2.2 _ ka _ _ m) (left.2.2 _ ki _ _ m)
  intro x y lab d
  exact prod.2.1 _ _ _ _ _ (.inr ia) lab (fix.1 _ ia) (fix.2.1 _ ia _ lab) (first _ _ lab d)

theoremₛ Transition_d.common_entrance (row : Transition_d D U l c)
    (st : Stage Z D N) (bn : M.mem b N) (jk : M.mem j k) (kl : M.mem k l)
    (cj : Cell_d U j a A) (left : Lefts_d D U j k a b)
    (step : Leg_d U k l n) (right : Right_d D b c i n)
    (ia : M.mem i a) (leg : Leg_d D i b t) (first : First_d D i t n) :
    CommonEntrance_d D U j k l a b i t n := by
  have oa := st.ord.mem (st.down bn left.1)
  have all : ∀ g h, Leg_d U j k g → FixedBelow_d D a g → Leg_d U j l h →
      Vertical_d D a g n h → CarriesAt_d D a h i b t :=
    fun _ _ _ fix mh pr =>
      (pr.after_fixed oa ia fix right leg first).carries st bn oa (row.map cj mh)
  obtain ⟨e,me⟩ := Initial.some_map st bn left.1
  obtain ⟨g,mg,_,fix,_⟩ := left.2 _ me
  obtain ⟨h,mh,pr⟩ := (row.triple jk kl cj).1 _ _ mg step
  exact ⟨⟨g,h,mg,fix,mh,pr,all _ _ mg fix mh pr⟩,all⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
