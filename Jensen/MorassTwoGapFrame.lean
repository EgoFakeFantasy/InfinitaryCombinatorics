import MorassTwoGapTrace

/-! # An arrow and its image under an upper embedding

Factor an old horizontal arrow at a specified old level and obtain
a simultaneous factorization of its actual image. If a transported
point is hit by the image, its source is transported as well.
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


set_predicate SquareLeg_d / morassTwoSquareLeg_m (D a m i j u v f g) in M :=
  ⟪Le_d(j,a) ∧ Leg_d(D,i,j,f) ∧ Level_d(m,i,u) ∧ Level_d(m,j,v) ∧ Image_d(m,i,j,f,g)⟫

structure GapFrame (Z : M.Models ZF) (D N a b m : M.Domain) : Prop where
  low : Stage Z D N
  lim : M.IsLimitOrdinal N
  src : M.mem a N
  dst : M.mem b N
  em : Embedding_d D a b m

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ source (ja : Le_d j a) : M.mem j N := ja.inside ctx.low.ord ctx.src

theoremₛ target (ja : Le_d j a) (jv : Level_d m j v) : M.mem v N :=
  (ctx.em.le ja jv).inside ctx.low.ord ctx.dst

theoremₛ old (q : SquareLeg_d D a m i j u v f g) : M.mem i a :=
  q.1.below (ctx.low.ord.mem ctx.src) q.2.1.1

theoremₛ image (q : SquareLeg_d D a m i j u v f g) : Map_d D u v g :=
  ctx.em.leg q.1 q.2.2.1 q.2.2.2.1 q.2.1 q.2.2.2.2

theoremₛ factors (q : SquareLeg_d D a m i j u v f g)
    (ik : M.mem i k) (kj : M.mem k j) (kw : Level_d m k w) :
    ∃ l p r s, SquareLeg_d D a m i k u w l r ∧ SquareLeg_d D a m k j w v p s ∧
      Product_d l p f ∧ Product_d r s g := by
  obtain ⟨ja,leg,iu,jv,img⟩ := q
  have ka : Le_d k a := .inr (ja.below (ctx.low.ord.mem ctx.src) kj)
  obtain ⟨l,p,x,y,t⟩ := ctx.low.factor (ctx.source ja) ik kj leg
  obtain ⟨r,_,z,_⟩ := ctx.em.fn.image ka iu kw x
  obtain ⟨s,_,h,_⟩ := ctx.em.fn.image ja kw jv y
  exact ⟨l,p,r,s,⟨ka,x,iu,kw,z⟩,⟨ja,y,kw,jv,h⟩,t,
    ctx.em.2.2.1 _ _ _ _ _ _ _ _ _ ja x y leg t z h img⟩

theoremₛ lift_point (q : SquareLeg_d D a m i j u v f g)
    (xy : Rd_entry_d x y f) (xr : Point_d m i x r) (ys : Point_d m j y s) :
    Rd_entry_d r s g := ctx.em.2.2.2 _ _ _ _ _ _ _ _ q.1 q.2.1 xy q.2.2.2.2 xr ys

end GapFrame

/- These two facts do not use a limit height. In particular they apply
to a closed tower whose lower table ends just after its last level. -/
theoremₛ Embedding_d.point_inj (em : Embedding_d D a b m) (st : Stage Z D N)
    (an' : M.mem a N) (ia : Le_d i a) (x₀ : Label_d D i x) (y₀ : Label_d D i y)
    (xz : Point_d m i x z) (yz : Point_d m i y z) : x = y := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) z
  have l := em.2.1.2.2.1
  have in' := ia.inside st.ord an'
  obtain ⟨_,_,ci⟩ := st.cell in'
  rcases (st.row in' ci).1.compare_eq_l Z.1
      (st.point in' ci x₀) (st.point in' ci y₀) with eq|lt|lt
  · exact eq
  · exact (ir (l _ _ _ _ _ ia x₀ y₀ lt xz yz)).elim
  exact (ir (l _ _ _ _ _ ia y₀ x₀ lt yz xz)).elim

theoremₛ Embedding_d.pull_point (em : Embedding_d D a b m) (st : Stage Z D N)
    (an' : M.mem a N) (bn : M.mem b N) (q : SquareLeg_d D a m i j u v f g)
    (rs : Rd_entry_d r s g) (y₀ : Label_d D j y) (ys : Point_d m j y s) :
    ∃ x, Label_d D i x ∧ Point_d m i x r ∧ Rd_entry_d x y f := by
  have jn := q.1.inside st.ord an'
  have vn := (em.le q.1 q.2.2.2.1).inside st.ord bn
  have ia : Le_d i a := .inr (q.1.below (st.ord.mem an') q.2.1.1)
  have img := em.leg q.1 q.2.2.1 q.2.2.2.1 q.2.1 q.2.2.2.2
  obtain ⟨x,h,p,xy⟩ := st.reaches jn _ q.2.1.1 _ y₀
  have l := (st.bounds jn p xy).1
  obtain ⟨_,_,xr,_⟩ := em.fn.point ia q.2.2.1 l
  obtain ⟨k,d,im,_⟩ := em.fn.image q.1 q.2.2.1 q.2.2.2.1 p
  have edge := em.2.2.2 _ _ _ _ _ _ _ _ q.1 p xy im xr ys
  obtain rfl := st.uniq vn ⟨_,img,rs⟩ ⟨_,d,edge⟩
  obtain ⟨_,xz⟩ := st.get jn q.2.1 l
  have l' := (st.bounds jn q.2.1 xz).2
  obtain ⟨_,_,zs,_⟩ := em.fn.point q.1 q.2.2.2.1 l'
  have hit := em.2.2.2 _ _ _ _ _ _ _ _ q.1 q.2.1 xz q.2.2.2.2 xr zs
  obtain rfl := st.value vn img hit rs
  obtain rfl := em.point_inj st an' q.1 l' y₀ zs ys
  exact ⟨x,l,xr,xz⟩

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ point_inj (ia : Le_d i a) (x₀ : Label_d D i x) (y₀ : Label_d D i y)
    (xz : Point_d m i x z) (yz : Point_d m i y z) : x = y :=
  ctx.em.point_inj ctx.low ctx.src ia x₀ y₀ xz yz

theoremₛ pull (q : SquareLeg_d D a m i j u v f g)
    (rs : Rd_entry_d r s g) (y₀ : Label_d D j y) (ys : Point_d m j y s) :
    ∃ x, Label_d D i x ∧ Point_d m i x r ∧ Rd_entry_d x y f :=
  ctx.em.pull_point ctx.low ctx.src ctx.dst q rs y₀ ys

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
