import MorassTwoOperations
import MorassDescend

/-! # Refining bounded diagrams while carrying lower coordinates

A piece has an actual code in the model. An enlargement carries every
old level, point and arrow to one piece, even if it moves the old
endpoints. The last three definitions here concern images of a piece,
not membership in a particular set of upper maps.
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


set_predicate Panels_d / morassTwoPanels_m (D U V κ θ) in M :=
  ⟪Stages_d(D,U,κ) ∧ DirectedPieces_d(D,U,V,κ,θ) ∧
    ∀ y ∈ θ, ∃ i ∈ κ, ∃ x p, Piece_d(D,U,V,θ,i,x,y,p)⟫

structure Panels (Z : M.Models ZF) (D U V κ θ : M.Domain) : Prop where
  ord : M.IsOrdinal κ
  lim : M.IsLimitOrdinal θ
  sub : M.mem κ θ
  stage : Stage Z D θ
  low : Low_d κ U
  data : Panels_d D U V κ θ

structure Piece (D U V κ θ : M.Domain) where
  i : M.Domain
  x : M.Domain
  y : M.Domain
  code : M.Domain
  mem : M.mem i κ
  piece : Piece_d D U V θ i x y code

namespace Piece

variable (p : Piece D U V κ θ)

def sees (y : M.Domain) : Prop :=
  ∃ x, Le_d x p.x ∧ Level_d p.code x y

def seesPoint (y v : M.Domain) : Prop :=
  ∃ x u, Le_d x p.x ∧ Level_d p.code x y ∧ Label_d D x u ∧ Point_d p.code x u v

def seesArrow (y z t : M.Domain) : Prop :=
  ∃ x d e, Le_d d p.x ∧ Level_d p.code x y ∧ Level_d p.code d z ∧
    Leg_d D x d e ∧ Image_d p.code x d e t

structure Included (q : Piece D U V κ θ) : Prop where
  level : ∀ ⦃y⦄, p.sees y → q.sees y
  point : ∀ ⦃y v⦄, p.seesPoint y v → q.seesPoint y v
  arrow : ∀ ⦃y z t⦄, p.seesArrow y z t → q.seesArrow y z t

theoremₛ emb : Embedding_d D p.x p.y p.code := p.piece.2.2.2

theoremₛ last : p.sees p.y := ⟨_,.inl rfl,p.emb.2.1.1⟩

theoremₛ small (ctx : Panels Z D U V κ θ) : M.mem p.x θ := by
  obtain ⟨_,_,c,l⟩ := p.piece.2.1
  exact ctx.stage.down ctx.sub (ctx.ord.transitive _ (ctx.low _ p.mem _ _ c) _ l)

theoremₛ earlier (ctx : Panels Z D U V κ θ) (l : Le_d x p.x) : M.mem x θ := by
  rcases l with rfl|l
  · exact p.small ctx
  exact ctx.stage.down (p.small ctx) l

theoremₛ slice (ctx : Panels Z D U V κ θ) (l : Le_d x p.x)
    (e : Level_d p.code x y) (yt : M.mem y θ) : Piece_d D U V θ p.i x y p.code := by
  obtain ⟨_,_,c,m⟩ := p.piece.2.1
  refine ⟨yt,⟨_,_,c,?_⟩,p.piece.2.2.1,p.emb.cut (ctx.stage.ord.mem (p.small ctx)) l e⟩
  rcases l with rfl|l
  · exact m
  exact (ctx.data.1.ord p.mem c).transitive _ m _ l

theoremₛ includes_of_stages (q : Piece D U V κ θ) (st : Stages_d D U κ)
    (m : Leg_d U p.i q.i f) (u : Fits_d D p.x q.x p.code q.code f) : p.Included q := by
  obtain ⟨a,A,c,xa⟩ := p.piece.2.1
  obtain ⟨b,B,d,qb⟩ := q.piece.2.1
  have F := (st.row q.mem d).map c m
  have aord := st.ord p.mem c
  have xord := aord.mem xa
  have qord := (st.ord q.mem d).mem qb
  obtain ⟨⟨w,wq,xw⟩,v⟩ := u
  have send {x y} (l : Le_d x p.x) (e : Level_d p.code x y) :
      ∃ z, Le_d z q.x ∧ Level_d f x z ∧ Level_d q.code z y := by
    obtain ⟨z,_,s,_⟩ := F.fn.level (l.trans (.inr xa) aord)
    have h := (F.below (.inr xa) l s xw).trans wq qord
    obtain ⟨t,_,r,_⟩ := q.emb.fn.level h
    obtain rfl := p.emb.level_eq l (v.1 _ _ _ l s r) e
    exact ⟨z,h,s,r⟩
  constructor
  · rintro y ⟨x,l,e⟩
    obtain ⟨z,h,_,r⟩ := send l e
    exact ⟨z,h,r⟩
  · rintro y t ⟨x,b,l,e,m,s⟩
    obtain ⟨z,h,u,r⟩ := send l e
    obtain ⟨c,n,u',_⟩ := F.fn.point (l.trans (.inr xa) aord) u m
    obtain ⟨d,_,r',_⟩ := q.emb.fn.point h r n
    obtain rfl := p.emb.point_eq l m (v.2.1 _ _ _ _ _ l m u u' r') s
    exact ⟨z,c,h,r,n,r'⟩
  rintro y z t ⟨i,j,e,l,n,o,r,s⟩
  have h : Le_d i p.x := .inr (l.below xord r.1)
  obtain ⟨d,_,m,m'⟩ := send h n
  obtain ⟨b,le,u,u'⟩ := send l o
  obtain ⟨g,w,r',_⟩ := F.fn.image (l.trans (.inr xa) aord) m u r
  obtain ⟨k,_,z',_⟩ := q.emb.fn.image le m' u' w
  obtain rfl := p.emb.image_eq l r n o (v.2.2 _ _ _ _ _ _ _ l r m u r' z') s
  exact ⟨d,b,g,le,m',u',w,z'⟩

theoremₛ includes (q : Piece D U V κ θ) (ctx : Panels Z D U V κ θ)
    (m : Leg_d U p.i q.i f) (u : Fits_d D p.x q.x p.code q.code f) : p.Included q :=
  p.includes_of_stages q ctx.data.1 m u

end Piece

namespace Panels
variable (ctx : Panels Z D U V κ θ)
include ctx

theoremₛ level (l : M.mem y θ) : ∃ p : Piece D U V κ θ, p.sees y := by
  obtain ⟨i,m,x,q,e⟩ := ctx.data.2.2 _ l
  let p : Piece D U V κ θ := ⟨i,x,y,q,m,e⟩
  exact ⟨p,p.last⟩

theoremₛ joint (p q : Piece D U V κ θ) :
    ∃ r : Piece D U V κ θ, p.Included r ∧ q.Included r := by
  obtain ⟨k,m,_,_,_,a,b,t,_,_,w,f,g,u,v⟩ :=
    ctx.data.2.1 _ p.mem _ q.mem _ p.mem _ _ _ _ _ _ p.piece q.piece
  let r : Piece D U V κ θ := ⟨k,a,b,t,m,w⟩
  exact ⟨r,p.includes r ctx f u,q.includes r ctx g v⟩

end Panels
end InfinitaryCombinatorics.Jensen.MorassTwo
