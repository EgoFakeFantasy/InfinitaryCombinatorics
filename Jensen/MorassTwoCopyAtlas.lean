import MorassTwoKeepUpper
import MorassTwoAtlas

/-! # Preserving upper pieces when the lower table is extended

No target at or above the old bound is used in the atlas. This
includes the arrow coverage clause, where both endpoints matter.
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


namespace LowerCopy
variable (cp : LowerCopy Z D E θ)
include cp

theoremₛ piece (xt : M.mem x θ) (w : Piece_d D U V θ i x y p) :
    Piece_d E U V θ i x y p :=
  ⟨w.1,w.2.1,w.2.2.1,cp.embedding xt w.1 w.2.2.2⟩

theoremₛ atlas (oh : M.IsOrdinal H) (n : NarrowLevels_d U H θ)
    (s : Atlas_d D U V H θ) : Atlas_d E U V H θ := by
  have bound {F i x y p} (ih : M.mem i H) (w : Piece_d F U V θ i x y p) :
      M.mem x θ := by
    obtain ⟨_,_,c,l⟩ := w.2.1
    exact cp.ord.transitive _ (n _ ih _ _ c) _ l
  refine ⟨cp.stages oh n s.1,?_,?_,?_,?_⟩
  · intro i ih j jh o' ot x y z d p q m l
    have xt := bound ih m
    have zt := bound jh l
    obtain ⟨k,kh,ik,jk,ok,a,b,r,f,g,w,t,u,v,h⟩ :=
      s.2.1 _ ih _ jh _ ot _ _ _ _ _ _ (cp.back.piece xt m) (cp.back.piece zt l)
    exact ⟨k,kh,ik,jk,ok,a,b,r,f,g,cp.piece (bound kh w) w,t,u,
      ⟨v.1,cp.vertical xt v.2⟩,h.1,cp.vertical zt h.2⟩
  · intro y yt
    obtain ⟨i,ih,x,p,w⟩ := s.2.2.1 _ yt
    exact ⟨i,ih,x,p,cp.piece (bound ih w) w⟩
  · intro y yt v l
    obtain ⟨i,ih,x,p,u,w,t,h⟩ := s.2.2.2.1 _ yt _ (cp.back.label yt l)
    exact ⟨i,ih,x,p,u,cp.piece (bound ih w) w,cp.label (bound ih w) t,h⟩
  intro y yt v e l
  obtain ⟨i,ih,x,p,u,f,w,t,r,h⟩ := s.2.2.2.2 _ yt _ _ (cp.back.leg yt l)
  exact ⟨i,ih,x,p,u,f,cp.piece (bound ih w) w,cp.leg (bound ih w) t,r,h⟩

theoremₛ proper (ok : M.IsOrdinal κ) (kt : M.mem κ θ)
    (p : Proper_d (pairs Z) D U V κ θ) : Proper_d (pairs Z) E U V κ θ :=
  ⟨cp.atlas ok (fun _ ik _ _ c => cp.ord.transitive _ kt _ (p.2.1 _ ik _ _ c)) p.1,p.2⟩

end LowerCopy

end InfinitaryCombinatorics.Jensen.MorassTwo
