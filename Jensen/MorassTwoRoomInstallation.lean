import MorassTwoRoomAccess

/-! # Installing the common marked entrance

The new right branch makes no changes to the earlier
rows. Read the table against the very arrow installed by
the step and the very upper diagram produced by it.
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

theoremₛ Tower_d.install_room (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (ia : Le_d i a) (ci : Cell_d D i u A)
    (hk : M.mem h k) (mid : Tower_d (pairs Z) κ E B T L k b)
    (p : Keeps_d D U h E T) (room : RowRoom_d E i b u w α X m) :
    ∃ F K W R c n, CommonBranch_d (pairs Z) κ D U h a i u α X F K W R k L b c w m n := by
  obtain ⟨F,K,W,R,c,n,s⟩ := mid.step base room.1
  have q := s.keeps mid
  have keep := p.compose q (mid.at_index base.ord) (.inr hk)
  have marks := room.marks (mid.upper base.ord).low mid.2.1.predecessor_mem
    (((p.copies src).1 _ ((Le_d.pred Z src.2.1).mpr ia) _ _).mpr ci)
  have it := room.copy (q.copies mid).1 mid.2.1.predecessor_mem
  obtain ⟨_,ch⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  have ch' := (keep.1 _ (.inl rfl) _ _).mpr ch
  have ck' := (q.1 _ (.inl rfl) _ _).mpr ck
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,rt,first⟩,rl,⟨_,up⟩,last⟩ := s
  have step := up.2.2.1
  have piv := (last.upper base.ord).room_pivot rl.predecessor_mem hk ch' ck' up.1.last
    ia it.1 step rt first
  exact ⟨F,K,W,R,c,n,hk,mid.2.2.2.2.2.1,last,keep,⟨_,ck'⟩,it,step,rt,first,piv,marks⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
