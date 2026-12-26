import MorassTwoAtlasSplit

/-! # The full fork at an adjacent pair of levels

Compare the two maps in a common source piece. Downward closure
of the smaller range forces that map to be inclusion. A third map
is represented in one piece with the other two, so it equals one
of them. The preserved critical point supplies the other branch.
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


theoremₛ lower_fork_cases (st : Stage Z D N) (jn : M.mem j N) (s : M.SuccessorOf j i)
    (e' : Leg_d D i j e) (d' : Leg_d D i j d) (ne : e ≠ d)
    (v : Leg_d D i j t) : t = e ∨ t = d := by
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn e'.1)
  obtain ⟨_,_,cj⟩ := st.cell jn
  obtain ⟨_,_,_,_,_,_,cases⟩ := (st.row jn cj).fork s ci
  rcases cases _ (st.entry jn cj e') with rfl|rfl <;>
    rcases cases _ (st.entry jn cj d') with rfl|rfl
  · exact (ne rfl).elim
  · exact cases _ (st.entry jn cj v)
  · exact Or.symm (cases _ (st.entry jn cj v))
  exact (ne rfl).elim

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ) (rows : GraphRows_d D θ)
include ctx rows

theoremₛ pair_cases (yt : M.mem y θ) (s : M.SuccessorOf y x)
    (m : OrderedFork D x y f g a b c) (l : Leg_d D x y t) : t = f ∨ t = g := by
  obtain ⟨q,h⟩ := ctx.arrow yt l
  obtain ⟨p,inc,i,j,e,d,ja,ix,jy,u,v,u',v'⟩ := ctx.two_over q yt m.first m.last
  have ia : Le_d i p.x := .inr (ja.below (ctx.ord_src p) u.1)
  obtain ⟨r,k,n⟩ := ctx.align p ia ja ix jy (inc.arrow h)
  have ne : e ≠ d := by
    intro eq
    subst d
    exact m.ne Z rows ctx.target yt (p.emb.image_eq ja u ix jy u' v')
  rcases lower_fork_cases ctx.old (ctx.earlier p ja) (ctx.adjacent p ia ja ix jy s)
      u v ne k with rfl|rfl
  · exact .inl (p.emb.image_eq ja k ix jy n u')
  exact .inr (p.emb.image_eq ja k ix jy n v')

theoremₛ inclusion_at (s : M.SuccessorOf y x) (m : OrderedFork D x y f g a b c)
    (p : Piece D U V H θ) (ja : Le_d j p.x) (ix : Level_d p.code i x)
    (jy : Level_d p.code j y) (u : Leg_d D i j e) (v : Leg_d D i j d)
    (u' : Image_d p.code i j e f) (v' : Image_d p.code i j d g)
    (hit : p.seesPoint x a) (ci : Cell_d D i w A) : Fixed_d w e := by
  have ia : Le_d i p.x := .inr (ja.below (ctx.ord_src p) u.1)
  obtain ⟨z,l,t⟩ := ctx.point_at p ia ix hit
  obtain ⟨_,a',r,h⟩ := ctx.transfer rows p ja ix jy u u' m.left l t
  obtain ⟨_,b',r',h'⟩ := ctx.transfer rows p ja ix jy v v' m.right l t
  exact smaller_fixed ctx.old (ctx.earlier p ja) (ctx.adjacent p ia ja ix jy s)
    ci u v r r' ((ctx.point_lt rows p ja jy a' b' h h').mpr m.lt)

theoremₛ fixed (yt : M.mem y θ) (s : M.SuccessorOf y x) (cx : Cell_d D x w A)
    (m : OrderedFork D x y f g a b c) : Fixed_d w f := by
  have xt := ctx.target.transitive _ yt _ m.first.1
  obtain ⟨w',_,cy⟩ := rows.1.cell yt
  have af := ctx.arrow_order rows yt cx cy m.first
  refine af.fixed_of_initial Z (rows.2 _ xt _ _ cx).1 ?_
  intro u v uv z zv
  obtain ⟨uw,vw⟩ := af.fn.bound_l uv
  have zw := (rows.2 _ yt _ _ cy).1.transitive _ vw _ zv
  obtain ⟨q,uq,zq⟩ := ctx.joint_points xt yt ⟨_,_,cx,uw⟩ ⟨_,_,cy,zw⟩
  obtain ⟨q',aq⟩ := ctx.point xt m.split.label
  obtain ⟨p₀,h,h',_⟩ := ctx.joint q q'
  obtain ⟨p,inc,i,j,e,d,ja,ix,jy,l,n,ef,dg⟩ := ctx.two_over p₀ yt m.first m.last
  have ia : Le_d i p.x := .inr (ja.below (ctx.ord_src p) l.1)
  have inn := ctx.earlier p ia
  have jn := ctx.earlier p ja
  obtain ⟨_,_,ci⟩ := ctx.old.cell inn
  have fix := ctx.inclusion_at rows s m p ja ix jy l n ef dg (inc.point (h'.point aq)) ci
  obtain ⟨r,rl,ru⟩ := ctx.point_at p ia ix (inc.point (h.point uq))
  obtain ⟨t,tl,tz⟩ := ctx.point_at p ja jy (inc.point (h.point zq))
  obtain ⟨_,bl,rb,bv⟩ := ctx.transfer rows p ja ix jy l ef uv rl ru
  obtain rfl := ctx.old.value jn l (fix _ (ctx.old.point inn ci rl)) rb
  have tr := (ctx.point_lt rows p ja jy tl bl tz bv).mpr zv
  have tw := (ctx.old.row inn ci).1.transitive _ (ctx.old.point inn ci rl) _ tr
  obtain ⟨_,_,tp,_⟩ := p.emb.fn.point ia ix ⟨_,_,ci,tw⟩
  exact ⟨_,p.emb.2.2.2 _ _ _ _ _ _ _ _ ja l (fix _ tw) ef tp tz⟩

theoremₛ fork (yt : M.mem y θ) (s : M.SuccessorOf y x) (cx : Cell_d D x w A)
    (cy : Cell_d D y z B) : Fork_d x w B := by
  obtain ⟨f,g,a,b,c,m⟩ := ctx.ordered yt s
  have xt := ctx.target.transitive _ yt _ s.predecessor_mem
  have fixed := ctx.fixed rows yt s cx m
  obtain ⟨k,_,_,t,d,next,cx',aw,l,fix,h,out⟩ := m.split
  obtain rfl := same_successor Z s next
  obtain ⟨rfl,rfl⟩ := rows.1.eq xt cx cx'
  refine ⟨f,t,rows.entry yt cy m.first,fixed,rows.entry yt cy l,⟨a,aw,fix,d,h,out⟩,?_⟩
  rcases ctx.pair_cases rows yt s m l with rfl|rfl
  · exact (out (rows.value ctx.target yt l (fixed _ aw) h ▸ aw)).elim
  exact fun _ v => ctx.pair_cases rows yt s m ⟨s.predecessor_mem,_,_,cy,v⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
