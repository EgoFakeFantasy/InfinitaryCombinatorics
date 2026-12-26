import MorassTwoCopyRank

/-! # The point map on a copied row

The vertical position of x uses the successor cut and the tag of its
unique ancestor. In that cut the chosen tag is the least possible.
This locates the first moved point of each translated split.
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


set_predicate Bar_d / morassTwoBar_m (D i t j R x q) in M :=
  ⟪∃ c y, Formula.satisfies_isSuccessor_iff(c,x) ∧ Tag_d(D,i,t,j,x,y) ∧ AtSlot_d(R,c,y,q)⟫

theoremₛ Le_d.succ_le (Z : M.Models ZF) (s : M.SuccessorOf c x)
    (oc : M.IsOrdinal c) (od : M.IsOrdinal d) (xd : M.mem x d) : Le_d c d :=
  Le_d.of_sub Z oc od fun _ m => ((Le_d.pred Z s).mp m).inside od xd

theoremₛ Le_d.succ_lt (Z : M.Models ZF) (s : M.SuccessorOf c x)
    (t : M.SuccessorOf d y) (oc : M.IsOrdinal c) (oy : M.IsOrdinal y)
    (xy : M.mem x y) : M.mem c d :=
  (Le_d.pred Z t).mpr (Le_d.succ_le Z s oc oy xy)

namespace Insertion
variable (ins : Insertion Z D H i a t V)
include ins

theoremₛ tag_source (jh : M.mem j H) (p : Tag_d D i t j x y) : Pt_d D j x := by
  obtain ⟨r,⟨rfl,rfl⟩|e,m⟩ := p
  · exact (ins.bounds ins.last ins.enter m).1
  exact (ins.toStage.pts jh e).2

theoremₛ bar (ij : Le_d i j) (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : Pt_d D j x) : ∃ q, Bar_d D i t j R x q := by
  obtain ⟨y,tag⟩ := ins.tag ij jh p
  obtain ⟨u,A,cj,xu⟩ := p
  obtain ⟨c,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ((ins.row jh cj).1.mem xu)
  obtain ⟨q,b⟩ := rank.get (ins.tag_point jh tag s)
  exact ⟨q,c,y,s,tag,b⟩

theoremₛ bar_unique (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : Bar_d D i t j R x q) (r : Bar_d D i t j R x z) : q = z := by
  obtain ⟨c,y,s,b,l⟩ := p
  obtain ⟨d,u,t',e,m⟩ := r
  obtain rfl := same_successor Z s t'
  obtain rfl := ins.tag_unique jh b e
  exact rank.unique Z l m

theoremₛ bar_strict (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : Bar_d D i t j R x q) (r : Bar_d D i t j R z u) (xz : M.mem x z) :
    M.mem q u := by
  obtain ⟨c,y,s,b,l⟩ := p
  obtain ⟨d,v,t',e,m⟩ := r
  obtain ⟨_,_,cj,h⟩ := ins.tag_source jh e
  have o := (ins.row jh cj).1
  exact (rank.lt l m).mp (.inl (Le_d.succ_lt Z s t' ((ins.bound jh cj (rank.read l)).ord o)
    (o.mem h) xz))

theoremₛ tag_first (jh : M.mem j H) (p : CopyPoint_d D i t V j c z)
    (s : M.SuccessorOf c x) (tag : Tag_d D i t j x y) : Le_d y z := by
  obtain ⟨_,b,pre,⟨rfl,rfl⟩|⟨f,m,cut⟩⟩ := p
  · obtain ⟨v,xv,vz⟩ := (pre x).mp s.predecessor_mem
    have tag' : Tag_d D i t i x v := ⟨x,.inl ⟨rfl,rfl⟩,xv⟩
    exact (ins.tag_unique jh tag tag').symm ▸ vz
  obtain ⟨r,rb,u,ru,xu⟩ := (cut x).mp s.predecessor_mem
  have ux := (Le_d.pred Z s).mp ((cut u).mpr ⟨r,rb,u,ru,.inl rfl⟩)
  obtain ⟨_,_,cj,h⟩ := (ins.bounds jh m ru).2
  obtain rfl := xu.antisymm Z ((ins.row jh cj).1.mem h) ux
  obtain ⟨v,rv,vz⟩ := (pre r).mp rb
  exact (ins.tag_unique jh tag ⟨r,.inr ⟨f,m,ru⟩,rv⟩).symm ▸ vz

theoremₛ before_bar (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : Bar_d D i t j R x q) (l : AtSlot_d R d z r) (rq : M.mem r q) :
    Le_d d x := by
  obtain ⟨c,y,s,tag,h⟩ := p
  rcases (rank.lt l h).mpr rq with m|⟨rfl,zy⟩
  · exact (Le_d.pred Z s).mp m
  exact ((ins.tag_first jh (rank.read l) s tag).not_lt Z (ins.final_ord.mem (rank.read l).1) zy).elim

end Insertion

theoremₛ Bar_d.mem (p : Bar_d D i t j R x q) (rank : CopyRank_d D i t V j R w) :
    M.mem q w := by
  obtain ⟨_,_,_,_,b⟩ := p
  exact rank.mem b

end InfinitaryCombinatorics.Jensen.MorassTwo
