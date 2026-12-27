import MorassTwoPairTopLaw
import MorassTwoGapFrame

/-! # Exact horizontal squares under an upper embedding

Point graphs are total on their source rows. Thus the point reflection
lemma gives the reverse inclusion in the pullback square. No limit
assumption on the height of the lower table is needed.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ PointGraph_d.read (p₀ : PointGraph_d D x y m f)
    (em : Embedding_d D a b m) (st : Stage Z D N) (xn : M.mem x N)
    (xa : Le_d x a) (label : Label_d D x u) (hit : Point_d m x u v) :
    Rd_entry_d u v f := by
  obtain ⟨_,first,_,_,_,_,cx,_,af⟩ := p₀
  obtain ⟨_,e⟩ := af.get (st.point xn cx label)
  exact (em.point_eq xa label (first _ _ label e) hit) ▸ e

theoremₛ PointGraph_d.eq_of_first (p₀ : PointGraph_d D x y m f)
    (em : Embedding_d D a b m) (st : Stage Z D N) (xa : Le_d x a) (leg : Leg_d D x y d) (yn : M.mem y N)
    (first : First_d D x d m) : f = d := by
  obtain ⟨_,r,_,_,_,_,cx,cy,af⟩ := p₀
  apply graph_eq Z af.1 (st.arrow yn cx cy leg).1
  intro u v w uv uw
  have lab := (st.bounds yn leg uw).1
  exact em.point_eq xa lab (r _ _ lab uv) (first _ _ lab uw)

theoremₛ Embedding_d.natural_square (em : Embedding_d D a b m)
    (st : Stage Z D N) (an' : M.mem a N) (bn : M.mem b N)
    (sq : SquareLeg_d D a m x z y w e r)
    (left : PointGraph_d D x y m f) (right : PointGraph_d D z w m p) :
    MarkPullback_d f e r p := by
  have zn := sq.1.inside st.ord an'
  constructor
  · intro u v d t uv ud vt
    obtain ⟨lu,lv⟩ := st.bounds zn sq.2.1 uv
    exact em.2.2.2 _ _ _ _ _ _ _ _ sq.1 sq.2.1 uv sq.2.2.2.2
      (left.2.1 _ _ lu ud) (right.2.1 _ _ lv vt)
  intro v d t vt dt
  obtain ⟨_,_,_,_,cz,_,ap⟩ := right.2.2
  have lv : Label_d D z v := ⟨_,_,cz,(ap.1.bound_l vt).1⟩
  obtain ⟨u,lu,ud,uv⟩ := em.pull_point st an' bn sq dt lv (right.2.1 _ _ lv vt)
  exact ⟨u,uv,left.read em st (st.down zn sq.2.1.1)
    (.inr (sq.1.below (st.ord.mem an') sq.2.1.1)) lu ud⟩

theoremₛ Embedding_d.image_inj (em : Embedding_d D a b m)
    (st : Stage Z D N) (an' : M.mem a N) (bn : M.mem b N)
    (sq : SquareLeg_d D a m x z y w e r) (leg : Leg_d D x z d)
    (im : Image_d m x z d r) : e = d := by
  have zn := sq.1.inside st.ord an'
  have wn := (em.le sq.1 sq.2.2.2.1).inside st.ord bn
  obtain ⟨_,_,cx⟩ := st.cell (st.down zn leg.1)
  obtain ⟨_,_,cz⟩ := st.cell zn
  apply graph_eq Z (st.arrow zn cx cz sq.2.1).1 (st.arrow zn cx cz leg).1
  intro u v t uv ut
  obtain ⟨lu,lv⟩ := st.bounds zn sq.2.1 uv
  have lt := (st.bounds zn leg ut).2
  obtain ⟨_,_,p,_⟩ := em.fn.point (.inr (sq.1.below (st.ord.mem an') leg.1)) sq.2.2.1 lu
  obtain ⟨_,_,q,_⟩ := em.fn.point sq.1 sq.2.2.2.1 lv
  obtain ⟨_,_,h,_⟩ := em.fn.point sq.1 sq.2.2.2.1 lt
  have edge := em.leg sq.1 sq.2.2.1 sq.2.2.2.1 leg im
  obtain rfl := st.value wn edge
    (em.2.2.2 _ _ _ _ _ _ _ _ sq.1 sq.2.1 uv sq.2.2.2.2 p q)
    (em.2.2.2 _ _ _ _ _ _ _ _ sq.1 leg ut im p h)
  exact em.point_inj st an' sq.1 lv lt q h

end InfinitaryCombinatorics.Jensen.MorassTwo
