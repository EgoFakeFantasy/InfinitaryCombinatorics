import MorassTwoAtlasTriangles

/-! # Order on lower arrows obtained from a directed atlas

The new tables only have to code functions between ordinal rows.
For two prescribed inputs, refine both points and the arrow to
one old piece. Naturality transfers strictness from its source.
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


set_predicate GraphRows_d / morassTwoGraphRows_m (D θ) in M :=
  ⟪Table_d(D,θ) ∧ ∀ j ∈ θ, ∀ w A, Cell_d(D,j,w,A) →
    Formula.satisfies_isOrdinal_iff(w) ∧
    ∀ i ∈ j, ∀ u B f, Cell_d(D,i,u,B) → rd_entry0_sat_l(i,f,A) → fn0_sat_l(u,w,f)⟫

namespace GraphRows_d
variable (rows : GraphRows_d D θ)
include rows

theoremₛ lab (xt : M.mem x θ) (c : Cell_d D x u A) (l : Label_d D x v) : M.mem v u := by
  obtain ⟨_,_,d,t⟩ := l
  exact (rows.1.eq xt c d).1.symm ▸ t

theoremₛ entry (yt : M.mem y θ) (c : Cell_d D y w B) (l : Leg_d D x y f) :
    Rd_entry_d x f B := by
  obtain ⟨_,_,_,d,t⟩ := l
  exact (rows.1.eq yt c d).2.symm ▸ t

theoremₛ fn (yt : M.mem y θ) (cx : Cell_d D x u A) (cy : Cell_d D y w B)
    (l : Leg_d D x y f) : Fn0_d u w f :=
  (rows.2 _ yt _ _ cy).2 _ l.1 _ _ _ cx (rows.entry yt cy l)

theoremₛ value (ot : M.IsOrdinal θ) (yt : M.mem y θ) (l : Leg_d D x y f)
    (s : Rd_entry_d a b f) (t : Rd_entry_d a c f) : b = c := by
  obtain ⟨_,_,cy⟩ := rows.1.cell yt
  obtain ⟨_,_,cx⟩ := rows.1.cell (ot.transitive _ yt _ l.1)
  exact Transitions.value_unique (rows.fn yt cx cy l) s t

end GraphRows_d

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ joint_points (xt : M.mem x θ) (yt : M.mem y θ)
    (a' : Label_d D x a) (b' : Label_d D y b) :
    ∃ p : Piece D U V H θ, p.seesPoint x a ∧ p.seesPoint y b := by
  obtain ⟨v,m⟩ := ctx.point xt a'
  obtain ⟨w,n⟩ := ctx.point yt b'
  obtain ⟨p,q,r,_⟩ := ctx.joint v w
  exact ⟨p,q.point m,r.point n⟩

variable (rows : GraphRows_d D θ)
include rows

theoremₛ point_lt (p : Piece D U V H θ) (ia : Le_d i p.x) (ix : Level_d p.code i x)
    (u' : Label_d D i u) (v' : Label_d D i v)
    (ua : Point_d p.code i u a) (vb : Point_d p.code i v b) : M.mem u v ↔ M.mem a b := by
  have m := p.emb.2.1.2.2.1
  refine ⟨fun uv => m _ _ _ _ _ ia u' v' uv ua vb,?_⟩
  intro ab
  have it := ctx.earlier p ia
  obtain ⟨_,_,c⟩ := ctx.old.cell it
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases (ctx.old.row it c).1.compare_eq_l Z.1
      (ctx.old.point it c u') (ctx.old.point it c v') with rfl|uv|vu
  · exact (ir _ (p.emb.point_eq ia u' ua vb ▸ ab)).elim
  · exact uv
  have xt := (p.emb.le ia ix).inside ctx.target p.piece.1
  obtain ⟨_,_,cx⟩ := rows.1.cell xt
  have oa := ((rows.2 _ xt _ _ cx).1).mem (rows.lab xt cx (p.emb.label ia ix u' ua))
  exact (ir _ (oa.transitive _ (m _ _ _ _ _ ia v' u' vu vb ua) _ ab)).elim

theoremₛ transfer (p : Piece D U V H θ) (ja : Le_d j p.x)
    (ix : Level_d p.code i x) (jy : Level_d p.code j y)
    (e' : Leg_d D i j e) (ef : Image_d p.code i j e f)
    (t : Rd_entry_d a b f) (l : Label_d D i u) (h : Point_d p.code i u a) :
    ∃ z, Label_d D j z ∧ Rd_entry_d u z e ∧ Point_d p.code j z b := by
  have jn := ctx.earlier p ja
  obtain ⟨z,v⟩ := ctx.old.get jn e' l
  have lab := (ctx.old.bounds jn e' v).2
  obtain ⟨w,_,pw,_⟩ := p.emb.fn.point ja jy lab
  have aw := p.emb.2.2.2 _ _ _ _ _ _ _ _ ja e' v ef h pw
  have yt := (p.emb.le ja jy).inside ctx.target p.piece.1
  exact ⟨z,lab,v,rows.value ctx.target yt (p.emb.leg ja ix jy e' ef) aw t ▸ pw⟩

theoremₛ strict (yt : M.mem y θ) (l : Leg_d D x y f)
    (ab : Rd_entry_d a b f) (cd : Rd_entry_d c d f) : M.mem a c ↔ M.mem b d := by
  have xt := ctx.target.transitive _ yt _ l.1
  obtain ⟨_,_,cx⟩ := rows.1.cell xt
  obtain ⟨_,_,cy⟩ := rows.1.cell yt
  have fn := rows.fn yt cx cy l
  obtain ⟨q,aq,cq⟩ := ctx.joint_points xt xt
    ⟨_,_,cx,(fn.bound_l ab).1⟩ ⟨_,_,cx,(fn.bound_l cd).1⟩
  obtain ⟨p,m,i,j,e,_,ja,ix,jy,r,_,s,_⟩ := ctx.two_over q yt l l
  have ia : Le_d i p.x := .inr (ja.below (ctx.ord_src p) r.1)
  obtain ⟨u,u',ua⟩ := ctx.point_at p ia ix (m.point aq)
  obtain ⟨v,v',vc⟩ := ctx.point_at p ia ix (m.point cq)
  obtain ⟨z,z',uz,zb⟩ := ctx.transfer rows p ja ix jy r s ab u' ua
  obtain ⟨w,w',vw,wd⟩ := ctx.transfer rows p ja ix jy r s cd v' vc
  exact (ctx.point_lt rows p ia ix u' v' ua vc).symm.trans
    ((ctx.old.strict (ctx.earlier p ja) r uz vw).trans (ctx.point_lt rows p ja jy z' w' zb wd))

theoremₛ arrow_order (yt : M.mem y θ) (cx : Cell_d D x u A) (cy : Cell_d D y w B)
    (l : Leg_d D x y f) : Arrow_d u w f :=
  ⟨rows.fn yt cx cy l,fun _ _ _ _ => ctx.strict rows yt l⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
