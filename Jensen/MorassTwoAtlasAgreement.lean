import MorassTwoAtlasLaw

/-! # One closed prefix per source and target row

Directedness puts the two pieces over a single later stage. Their
intermediate levels agree by strictness, so ordinary agreement in the
upper diagram identifies the action on the whole closed prefix.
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


theoremₛ Through.same_last (v : Through D a b c h f g)
    (w : Vertical_d D a p g q) (e : Equal_d D a f p) : Equal_d D a h q := by
  refine ⟨?_,?_,?_⟩
  · intro i y ia l
    obtain ⟨_,_,s,t⟩ := v.eq.level v.first v.last v.full ia l
    exact w.1 _ _ _ ia (e.1 _ _ ia s) t
  · intro i x y ia lab l
    obtain ⟨_,jb,s,_⟩ := v.first.fn.level ia
    obtain ⟨_,_,t,r⟩ := v.eq.point v.first v.last v.full ia jb s lab l
    exact w.2.1 _ _ _ _ _ ia lab (e.1 _ _ ia s) (e.2.1 _ _ _ ia lab t) r
  intro i j m n ja leg l
  have ia : Le_d i a := .inr (ja.below v.ord leg.1)
  obtain ⟨_,ib,s,_⟩ := v.first.fn.level ia
  obtain ⟨_,jb,t,_⟩ := v.first.fn.level ja
  obtain ⟨_,_,r,d⟩ := v.eq.image v.first v.last v.full ja ib jb s t leg l v.ord
  exact w.2.2 _ _ _ _ _ _ _ ja leg (e.1 _ _ ia s) (e.1 _ _ ja t)
    (e.2.2 _ _ _ _ ja leg r) d

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ coincide (ih : M.mem i H) (m : Piece_d D U V θ i x y p)
    (n : Piece_d D U V θ i z y q) : x = z ∧ Equal_d D x p q := by
  obtain ⟨k,kh,ik,_,_,a,b,r,f,g,w,l,t,u,v⟩ :=
    ctx.data.2.1 _ ih _ ih _ ih _ _ _ _ _ _ m n
  let P : Piece D U V H θ := ⟨i,x,y,p,ih,m⟩
  let Q : Piece D U V H θ := ⟨i,z,y,q,ih,n⟩
  let R : Piece D U V H θ := ⟨k,a,b,r,kh,w⟩
  obtain ⟨j,ja,xj,jy,h⟩ := ctx.transport P R l u (.inl rfl) P.emb.2.1.1
  obtain ⟨d,da,zd,dy,h'⟩ := ctx.transport Q R t v (.inl rfl) Q.emb.2.1.1
  obtain rfl := R.emb.reflect_eq Z (ctx.ord_src R) ja da jy dy
  obtain ⟨_,_,cx,xa⟩ := m.2.1
  obtain ⟨_,_,cz,za⟩ := n.2.1
  obtain ⟨rfl,_⟩ := ctx.data.1.1.eq ih cx cz
  obtain ⟨eq,e⟩ := ctx.data.1.agreement Z ctx.ord kh _ ik _ _ _ _ _ _ _ cx l t xa za xj zd
  subst z
  exact ⟨rfl,h.same_last h'.eq e⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
