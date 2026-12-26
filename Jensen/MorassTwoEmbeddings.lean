import MorassTwoCodes

/-! # Internal embeddings and composition

The lower graph products are those in `Morass.Product_d`. The product
of two upper embeddings acts on all three sorts using the intermediate
level coordinates for the point and arrow components.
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

set_predicate Order_d / morassTwoOrder_m (D a b m) in M :=
  ⟪Level_d(m,a,b) ∧
    (∀ i j u v, i ∈ j → Le_d(j,a) → Level_d(m,i,u) → Level_d(m,j,v) → u ∈ v) ∧
    (∀ i x y u v, Le_d(i,a) → Label_d(D,i,x) → Label_d(D,i,y) → x ∈ y →
      Point_d(m,i,x,u) → Point_d(m,i,y,v) → u ∈ v) ∧
    ∀ i j x y, i ∈ a → Critical_d(D,i,x) → Level_d(m,i,j) →
      Point_d(m,i,x,y) → Critical_d(D,j,y)⟫

set_predicate Horizontal_d / morassTwoHorizontal_m (D a m) in M :=
  ⟪∀ i j k p q r u v w, Le_d(k,a) → Leg_d(D,i,j,p) → Leg_d(D,j,k,q) →
    Leg_d(D,i,k,r) → Product_d(p,q,r) →
    Image_d(m,i,j,p,u) → Image_d(m,j,k,q,v) → Image_d(m,i,k,r,w) → Product_d(u,v,w)⟫

set_predicate Natural_d / morassTwoNatural_m (D a m) in M :=
  ⟪∀ i j e x y t u v, Le_d(j,a) → Leg_d(D,i,j,e) → rd_entry0_sat_l(x,y,e) →
    Image_d(m,i,j,e,t) → Point_d(m,i,x,u) → Point_d(m,j,y,v) → rd_entry0_sat_l(u,v,t)⟫

set_predicate Embedding_d / morassTwoEmbedding_m (D a b m) in M :=
  ⟪Functions_d(D,a,b,m) ∧ Order_d(D,a,b,m) ∧ Horizontal_d(D,a,m) ∧ Natural_d(D,a,m)⟫

set_predicate LevelProduct_d / morassTwoLevelProduct_m (a f g h) in M :=
  ⟪∀ i u v, Le_d(i,a) → Level_d(f,i,u) → Level_d(g,u,v) → Level_d(h,i,v)⟫

set_predicate PointProduct_d / morassTwoPointProduct_m (D a f g h) in M :=
  ⟪∀ i j x y z, Le_d(i,a) → Label_d(D,i,x) → Level_d(f,i,j) →
    Point_d(f,i,x,y) → Point_d(g,j,y,z) → Point_d(h,i,x,z)⟫

set_predicate ArrowProduct_d / morassTwoArrowProduct_m (D a f g h) in M :=
  ⟪∀ i j u v e r t, Le_d(j,a) → Leg_d(D,i,j,e) → Level_d(f,i,u) → Level_d(f,j,v) →
    Image_d(f,i,j,e,r) → Image_d(g,u,v,r,t) → Image_d(h,i,j,e,t)⟫

set_predicate Vertical_d / morassTwoVertical_m (D a f g h) in M :=
  ⟪LevelProduct_d(a,f,g,h) ∧ PointProduct_d(D,a,f,g,h) ∧ ArrowProduct_d(D,a,f,g,h)⟫

/-- Equality of embeddings ignores all entries outside their sources. -/
set_predicate Equal_d / morassTwoEqual_m (D a f g) in M :=
  ⟪(∀ i y, Le_d(i,a) → Level_d(f,i,y) → Level_d(g,i,y)) ∧
    (∀ i x y, Le_d(i,a) → Label_d(D,i,x) → Point_d(f,i,x,y) → Point_d(g,i,x,y)) ∧
    ∀ i j e t, Le_d(j,a) → Leg_d(D,i,j,e) → Image_d(f,i,j,e,t) → Image_d(g,i,j,e,t)⟫

theoremₛ Embedding_d.fn (r : Embedding_d D a b m) : Functions_d D a b m := r.1

theoremₛ Embedding_d.level_eq (r : Embedding_d D a b m) (l : Le_d i a)
    (s : Level_d m i u) (t : Level_d m i v) : u = v := by
  obtain ⟨_,_,_,e⟩ := r.fn.level l
  exact (e _ s).trans (e _ t).symm

theoremₛ Embedding_d.le (r : Embedding_d D a b m) (l : Le_d i a)
    (s : Level_d m i u) : Le_d u b := by
  obtain ⟨_,p,_,e⟩ := r.fn.level l
  exact (e _ s).symm ▸ p

theoremₛ Embedding_d.point_eq (r : Embedding_d D a b m) (l : Le_d i a)
    (p : Label_d D i x) (s : Point_d m i x u) (t : Point_d m i x v) : u = v := by
  obtain ⟨_,_,z,_⟩ := r.fn.level l
  obtain ⟨_,_,_,e⟩ := r.fn.point l z p
  exact (e _ s).trans (e _ t).symm

theoremₛ Embedding_d.image_eq (r : Embedding_d D a b m) (l : Le_d j a)
    (p : Leg_d D i j x) (li : Level_d m i u) (lj : Level_d m j v)
    (s : Image_d m i j x e) (t : Image_d m i j x f) : e = f := by
  obtain ⟨_,_,_,z⟩ := r.fn.image l li lj p
  exact (z _ s).trans (z _ t).symm

theoremₛ Le_d.trans (l : Le_d i j) (r : Le_d j k) (o : M.IsOrdinal k) : Le_d i k := by
  rcases l with rfl|l
  · exact r
  rcases r with rfl|r
  · exact .inr l
  exact .inr (o.transitive _ r _ l)

theoremₛ Le_d.below (r : Le_d j k) (o : M.IsOrdinal k) (l : M.mem i j) : M.mem i k := by
  rcases r with rfl|r
  · exact l
  exact o.transitive _ r _ l

theoremₛ Embedding_d.lt (r : Embedding_d D a b m) (l : M.mem i a)
    (s : Level_d m i u) : M.mem u b := r.2.1.2.1 _ _ _ _ l (.inl rfl) s r.2.1.1

end InfinitaryCombinatorics.Jensen.MorassTwo
