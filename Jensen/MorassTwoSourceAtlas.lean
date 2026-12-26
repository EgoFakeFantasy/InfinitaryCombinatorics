import MorassTwoSuffixLaw
import MorassTwoPieces

/-! # An atlas over a lower initial segment

The target of the pieces need not yet be a lower diagram. Only
their sources use a certified lower stage. The same piece can
represent a prescribed pair of incoming arrows, on the very
same two source levels.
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


structure SourceAtlas (Z : M.Models ZF) (D N U H V θ : M.Domain) : Prop where
  old : Stage Z D N
  ord : M.IsOrdinal H
  target : M.IsOrdinal θ
  bound : NarrowLevels_d U H N
  data : Atlas_d D U V H θ

theoremₛ Embedding_d.reflect_eq (em : Embedding_d D a b f) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (xa : Le_d x a) (ya : Le_d y a)
    (xz : Level_d f x z) (yz : Level_d f y z) : x = y := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (xa.ord oa) (ya.ord oa) with eq|l|r
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (em.2.1.2.1 _ _ _ _ l ya xz yz)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (em.2.1.2.1 _ _ _ _ r xa yz xz)).elim

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ upper : UpperDiagram Z D N U H := ⟨ctx.old,ctx.ord,ctx.data.1,ctx.bound⟩

theoremₛ src (p : Piece D U V H θ) : M.mem p.x N := by
  obtain ⟨_,_,c,l⟩ := p.piece.2.1
  exact ctx.old.down (ctx.bound _ p.mem _ _ c) l

theoremₛ ord_src (p : Piece D U V H θ) : M.IsOrdinal p.x := ctx.old.ord.mem (ctx.src p)

theoremₛ earlier (p : Piece D U V H θ) (l : Le_d x p.x) : M.mem x N :=
  l.inside ctx.old.ord (ctx.src p)

theoremₛ joint (p q : Piece D U V H θ) : ∃ t : Piece D U V H θ,
    p.Included t ∧ q.Included t ∧
    ∃ f, Leg_d U p.i t.i f ∧ Fits_d D p.x t.x p.code t.code f := by
  obtain ⟨k,m,_,_,_,a,b,r,f,g,w,l,n,u,v⟩ :=
    ctx.data.2.1 _ p.mem _ q.mem _ p.mem _ _ _ _ _ _ p.piece q.piece
  let t : Piece D U V H θ := ⟨k,a,b,r,m,w⟩
  exact ⟨t,p.includes_of_stages t ctx.data.1 l u,
    q.includes_of_stages t ctx.data.1 n v,f,l,u⟩

theoremₛ level (yt : M.mem y θ) : ∃ p : Piece D U V H θ, p.sees y := by
  obtain ⟨i,m,x,q,e⟩ := ctx.data.2.2.1 _ yt
  let p : Piece D U V H θ := ⟨i,x,y,q,m,e⟩
  exact ⟨p,p.last⟩

theoremₛ point (yt : M.mem y θ) (lab : Label_d D y v) :
    ∃ p : Piece D U V H θ, p.seesPoint y v := by
  obtain ⟨i,m,x,q,u,e,n,h⟩ := ctx.data.2.2.2.1 _ yt _ lab
  let p : Piece D U V H θ := ⟨i,x,y,q,m,e⟩
  exact ⟨p,x,u,.inl rfl,p.emb.2.1.1,n,h⟩

theoremₛ arrow (yt : M.mem y θ) (leg : Leg_d D u y f) :
    ∃ p : Piece D U V H θ, p.seesArrow u y f := by
  obtain ⟨i,m,x,q,z,e,t,n,l,h⟩ := ctx.data.2.2.2.2 _ yt _ _ leg
  let p : Piece D U V H θ := ⟨i,x,y,q,m,t⟩
  exact ⟨p,z,x,e,.inl rfl,l,p.emb.2.1.1,n,h⟩

theoremₛ align (p : Piece D U V H θ) (ia : Le_d i p.x) (ja : Le_d j p.x)
    (iu : Level_d p.code i u) (jy : Level_d p.code j y) (h : p.seesArrow u y f) :
    ∃ e, Leg_d D i j e ∧ Image_d p.code i j e f := by
  obtain ⟨k,l,e,n,r,s,t,w⟩ := h
  have ok := ctx.ord_src p
  obtain rfl := p.emb.reflect_eq Z ok n ja s jy
  obtain rfl := p.emb.reflect_eq Z ok (.inr (n.below ok t.1)) ia r iu
  exact ⟨e,t,w⟩

theoremₛ two_over (q : Piece D U V H θ) (yt : M.mem y θ) (l : Leg_d D u y f) (n : Leg_d D u y g) :
    ∃ p : Piece D U V H θ, q.Included p ∧ ∃ i j e d, Le_d j p.x ∧ Level_d p.code i u ∧
      Level_d p.code j y ∧ Leg_d D i j e ∧ Leg_d D i j d ∧
      Image_d p.code i j e f ∧ Image_d p.code i j d g := by
  obtain ⟨v,a⟩ := ctx.arrow yt l
  obtain ⟨w,b⟩ := ctx.arrow yt n
  obtain ⟨p₀,h₁,h₂,_⟩ := ctx.joint v w
  obtain ⟨p,m,n,_⟩ := ctx.joint p₀ q
  obtain ⟨i,j,e,q,r,s,t,h⟩ := m.arrow (h₁.arrow a)
  obtain ⟨d,h',k⟩ := ctx.align p (.inr (q.below (ctx.ord_src p) t.1)) q r s (m.arrow (h₂.arrow b))
  exact ⟨p,n,i,j,e,d,q,r,s,t,h',h,k⟩

theoremₛ two (yt : M.mem y θ) (l : Leg_d D u y f) (n : Leg_d D u y g) :
    ∃ p : Piece D U V H θ, ∃ i j e d, Le_d j p.x ∧ Level_d p.code i u ∧
      Level_d p.code j y ∧ Leg_d D i j e ∧ Leg_d D i j d ∧
      Image_d p.code i j e f ∧ Image_d p.code i j d g := by
  obtain ⟨q,_⟩ := ctx.level yt
  obtain ⟨p,_,h⟩ := ctx.two_over q yt l n
  exact ⟨p,h⟩

theoremₛ transport (p q : Piece D U V H θ) (l : Leg_d U p.i q.i f)
    (fit : Fits_d D p.x q.x p.code q.code f)
    (xa : Le_d x p.x) (xy : Level_d p.code x y) :
    ∃ z, Le_d z q.x ∧ Level_d f x z ∧ Level_d q.code z y ∧
      Through D x z y p.code f q.code := by
  obtain ⟨_,_,ci,pa⟩ := p.piece.2.1
  obtain ⟨_,_,cj,_⟩ := q.piece.2.1
  have em := (ctx.data.1.row q.mem cj).map ci l
  have oa := ctx.data.1.ord p.mem ci
  have xp := xa.trans (.inr pa) oa
  obtain ⟨⟨w,wq,pw⟩,prod⟩ := fit
  obtain ⟨z,_,xz,_⟩ := em.fn.level xp
  have zq := (em.below (.inr pa) xa xz pw).trans wq (ctx.ord_src q)
  obtain ⟨_,_,zy,_⟩ := q.emb.fn.level zq
  obtain rfl := p.emb.level_eq xa (prod.1 _ _ _ xa xz zy) xy
  have ox := ctx.ord_src p
  exact ⟨z,zq,xz,zy,xa.ord ox,em.cut oa xp xz,q.emb.cut (ctx.ord_src q) zq zy,
    p.emb.cut ox xa xy,prod.cut ox xa⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
