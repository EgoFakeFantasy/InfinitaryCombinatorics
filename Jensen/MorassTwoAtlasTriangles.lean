import MorassTwoAtlasJoin

/-! # Composition, factorization and coverage in an atlas

Represent the two data in one piece. Reflect equality of levels
before composing, and reflect order before factoring. These
operations require no diagram laws at the target.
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


namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ before (p : Piece D U V H θ) (ia : Le_d i p.x) (ja : Le_d j p.x)
    (ix : Level_d p.code i x) (jy : Level_d p.code j y) (xy : M.mem x y) :
    M.mem i j :=
  p.emb.reflect_lt Z (ctx.ord_src p) (ctx.target.mem p.piece.1) ia ja ix jy xy

theoremₛ point_at (p : Piece D U V H θ) (ia : Le_d i p.x)
    (ix : Level_d p.code i x) (h : p.seesPoint x u) :
    ∃ v, Label_d D i v ∧ Point_d p.code i v u := by
  obtain ⟨j,v,ja,jx,l,s⟩ := h
  obtain rfl := p.emb.reflect_eq Z (ctx.ord_src p) ia ja ix jx
  exact ⟨v,l,s⟩

theoremₛ compose (zt : M.mem z θ) (l : Leg_d D x y f) (n : Leg_d D y z g) :
    ∃ r, Leg_d D x z r ∧ Product_d f g r := by
  obtain ⟨p,u⟩ := ctx.arrow (ctx.target.transitive _ zt _ n.1) l
  obtain ⟨q,v⟩ := ctx.arrow zt n
  obtain ⟨r,s,t,_⟩ := ctx.joint p q
  obtain ⟨i,j,e,ja,ix,jy,b',w⟩ := s.arrow u
  obtain ⟨k,m,d,ma,ky,mz,c',a'⟩ := t.arrow v
  obtain rfl := r.emb.reflect_eq Z (ctx.ord_src r) ja
    (.inr (ma.below (ctx.ord_src r) c'.1)) jy ky
  obtain ⟨_,d',prod⟩ := ctx.old.compose (ctx.earlier r ma) b' c'
  obtain ⟨_,h,im,_⟩ := r.emb.fn.image ma ix mz d'
  exact ⟨_,h,r.emb.2.2.1 _ _ _ _ _ _ _ _ _ ma b' c' d' prod w a' im⟩

theoremₛ factor (zt : M.mem z θ) (xy : M.mem x y) (yz : M.mem y z)
    (l : Leg_d D x z f) : ∃ g h, Leg_d D x y g ∧ Leg_d D y z h ∧ Product_d g h f := by
  obtain ⟨p,u⟩ := ctx.arrow zt l
  obtain ⟨q,v⟩ := ctx.level (ctx.target.transitive _ zt _ yz)
  obtain ⟨r,s,t,_⟩ := ctx.joint p q
  obtain ⟨i,k,e,ka,ix,kz,b',w⟩ := s.arrow u
  obtain ⟨j,ja,jy⟩ := t.level v
  have ia : Le_d i r.x := .inr (ka.below (ctx.ord_src r) b'.1)
  obtain ⟨_,_,d,n,prod⟩ := ctx.old.factor (ctx.earlier r ka)
    (ctx.before r ia ja ix jy xy) (ctx.before r ja ka jy kz yz) b'
  obtain ⟨_,d',m,_⟩ := r.emb.fn.image ja ix jy d
  obtain ⟨_,n',o,_⟩ := r.emb.fn.image ka jy kz n
  exact ⟨_,_,d',n',r.emb.2.2.1 _ _ _ _ _ _ _ _ _ ka d n b' prod m o w⟩

theoremₛ reaches (yt : M.mem y θ) (xy : M.mem x y) (lab : Label_d D y b) :
    ∃ a f, Leg_d D x y f ∧ Rd_entry_d a b f := by
  obtain ⟨p,u⟩ := ctx.level (ctx.target.transitive _ yt _ xy)
  obtain ⟨q,v⟩ := ctx.point yt lab
  obtain ⟨r,s,t,_⟩ := ctx.joint p q
  obtain ⟨i,ia,ix⟩ := s.level u
  obtain ⟨j,z,ja,jy,l,w⟩ := t.point v
  have jn := ctx.earlier r ja
  obtain ⟨_,e,h,k⟩ := ctx.old.reaches jn _ (ctx.before r ia ja ix jy xy) _ l
  obtain ⟨f,g,m,_⟩ := r.emb.fn.image ja ix jy h
  obtain ⟨a,_,n,_⟩ := r.emb.fn.point ia ix (ctx.old.bounds jn h k).1
  exact ⟨a,f,g,r.emb.2.2.2 _ _ _ _ _ _ _ _ ja h k m n w⟩

theoremₛ nonempty (yt : M.mem y θ) : ∃ v, Label_d D y v := by
  obtain ⟨p,_,ja,jy⟩ := ctx.level yt
  have jn := ctx.earlier p ja
  obtain ⟨_,_,c⟩ := ctx.old.cell jn
  obtain ⟨_,m⟩ := (ctx.old.row jn c).2.1
  obtain ⟨_,l,_⟩ := p.emb.fn.point ja jy ⟨_,_,c,m⟩
  exact ⟨_,l⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
