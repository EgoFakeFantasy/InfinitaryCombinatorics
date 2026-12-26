import MorassTwoTailIndex
import MorassRoom
import MorassWidth

/-! # The arrows in a translated tail

An arrow has its old name f and its actual graph g on the copied
rows. Changing the rank witnesses does not change this graph.
The two sides of the triangle law are handled before any rows
are attached to the starting diagram.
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


set_predicate Placed_d / morassTwoPlaced_m (D i t V j k f g) in M :=
  ⟪Map_d(D,j,k,f) ∧ ∃ R S v w, CopyRank_d(D,i,t,V,j,R,v) ∧
    CopyRank_d(D,i,t,V,k,S,w) ∧ CopyMap_d(R,S,v,w,f,g)⟫

set_predicate TailLeg_d / morassTwoTailLeg_m (D i t V j k g) in M :=
  ⟪∃ f, Placed_d(D,i,t,V,j,k,f,g)⟫

theoremₛ Placed_d.read (p : Placed_d D i t V j k f g) (Z : M.Models ZF)
    (r : CopyRank_d D i t V j R v) (s : CopyRank_d D i t V k S w) :
    CopyMap_d R S v w f g := by
  obtain ⟨_,_,_,_,_,r',s',m⟩ := p
  obtain rfl := r.width r' Z
  obtain rfl := s.width s' Z
  refine ⟨m.1,fun x y => (m.2 x y).trans ⟨?_,?_⟩⟩
  · rintro ⟨c,d,z,l,h,n⟩
    exact ⟨c,d,z,r'.agree r Z l,h,s'.agree s Z n⟩
  rintro ⟨c,d,z,l,h,n⟩
  exact ⟨c,d,z,r.agree r' Z l,h,s.agree s' Z n⟩

theoremₛ Placed_d.unique (p : Placed_d D i t V j k f g) (Z : M.Models ZF)
    (q : Placed_d D i t V j k f h) : g = h := by
  obtain ⟨_,_,_,_,_,r,s,m⟩ := p
  exact m.unique Z (q.read Z r s)

theoremₛ TailLeg_d.arrow (p : TailLeg_d D i t V j k g) (Z : M.Models ZF)
    (r : CopyRank_d D i t V j R v) (s : CopyRank_d D i t V k S w) : Arrow_d v w g := by
  obtain ⟨_,h⟩ := p
  exact (h.read Z r s).1

structure TailPlan (Z : M.Models ZF) (κ D H K i a t V b τ : M.Domain) : Prop where
  ins : Insertion Z D H i a t V
  idx : TailIndex Z H K i a b τ
  ok : M.IsOrdinal κ
  bk : M.mem b κ
  narrow : NarrowLevels_d D H κ
  ranks : ∀ {j}, M.mem j H → ∃ R w, CopyRank_d D i t V j R w ∧ M.mem w κ

theoremₛ Insertion.plan (ins : Insertion Z D H i a t V) (base : Base Z ω κ)
    (ak : M.mem a κ) (ha : M.SuccessorOf H a) (n : NarrowLevels_d D H κ) :
    ∃ b K τ, TailPlan Z κ D H K i a t V b τ := by
  obtain ⟨b,K,τ,bk,idx⟩ := tail_index base ak ins.enter.1 ha
  refine ⟨b,K,τ,ins,idx,base.ord,bk,n,?_⟩
  intro j jh
  obtain ⟨_,_,cj⟩ := ins.cell jh
  obtain ⟨_,ca⟩ := ins.width
  exact ins.enumerate base jh cj (n _ jh _ _ cj) (n _ ins.last _ _ ca)

namespace TailPlan
variable (ctx : TailPlan Z κ D H K i a t V b τ)
include ctx

theoremₛ rank (jh : M.mem j H) : ∃ R w, CopyRank_d D i t V j R w := by
  obtain ⟨_,_,r,_⟩ := ctx.ranks jh
  exact ⟨_,_,r⟩

theoremₛ width (jh : M.mem j H) (r : CopyRank_d D i t V j R v) : M.mem v κ := by
  obtain ⟨_,_,s,m⟩ := ctx.ranks jh
  exact (s.width r Z) ▸ m

theoremₛ start : ∃ R, CopyRank_d D i t V i R V := by
  obtain ⟨R,_,r⟩ := ctx.rank ctx.ins.first
  exact ⟨R,ctx.ins.start_width r ▸ r⟩

theoremₛ place (kh : M.mem k H) (leg : Map_d D j k f) : ∃ g, Placed_d D i t V j k f g := by
  obtain ⟨R,v,r⟩ := ctx.rank (ctx.ins.down kh leg.1)
  obtain ⟨S,w,s⟩ := ctx.rank kh
  obtain ⟨g,q⟩ := RankStep.make ⟨ctx.ins,kh,r,s,leg⟩
  exact ⟨g,leg,R,S,v,w,r,s,q⟩

theoremₛ product (lh : M.mem l H) (p : Placed_d D i t V j k f x)
    (q : Placed_d D i t V k l g y) (o : Placed_d D i t V j l h z)
    (pr : Product_d f g h) : Product_d x y z := by
  obtain ⟨_,_,s⟩ := ctx.rank (ctx.ins.down lh q.1.1)
  obtain ⟨_,_,r⟩ := ctx.rank (ctx.ins.down lh o.1.1)
  obtain ⟨_,_,r'⟩ := ctx.rank lh
  exact ctx.ins.copy_product lh s p.1 q.1 o.1 pr (p.read Z r s) (q.read Z s r') (o.read Z r r')

theoremₛ compose (lh : M.mem l H) (p : TailLeg_d D i t V j k x)
    (q : TailLeg_d D i t V k l y) : ∃ z, TailLeg_d D i t V j l z ∧ Product_d x y z := by
  obtain ⟨f,n⟩ := p
  obtain ⟨g,m⟩ := q
  obtain ⟨h,leg,pr⟩ := ctx.ins.compose lh n.1 m.1
  obtain ⟨z,l'⟩ := ctx.place lh leg
  exact ⟨z,⟨h,l'⟩,ctx.product lh n m l' pr⟩

theoremₛ factor (lh : M.mem l H) (jk : M.mem j k) (kl : M.mem k l)
    (p : TailLeg_d D i t V j l z) :
    ∃ x y, TailLeg_d D i t V j k x ∧ TailLeg_d D i t V k l y ∧ Product_d x y z := by
  obtain ⟨h,o⟩ := p
  obtain ⟨f,g,ef,eg,pr⟩ := ctx.ins.factor lh jk kl o.1
  obtain ⟨x,n⟩ := ctx.place (ctx.ins.down lh kl) ef
  obtain ⟨y,m⟩ := ctx.place lh eg
  exact ⟨x,y,⟨f,n⟩,⟨g,m⟩,ctx.product lh n m o pr⟩

theoremₛ directed (lh : M.mem l H) (lim : M.IsLimitOrdinal l) (jl : M.mem j l)
    (p : TailLeg_d D i t V j l x) (q : TailLeg_d D i t V j l y) :
    ∃ k, M.mem j k ∧ M.mem k l ∧ ∃ h f g, TailLeg_d D i t V k l h ∧
      TailLeg_d D i t V j k f ∧ TailLeg_d D i t V j k g ∧
      Product_d f h x ∧ Product_d g h y := by
  obtain ⟨_,n⟩ := p
  obtain ⟨_,m⟩ := q
  obtain ⟨_,_,cl⟩ := ctx.ins.cell lh
  obtain ⟨k,kl,jk,_,_,h,f,g,ck,r,e,s,u,v⟩ := (ctx.ins.row lh cl).directed lim jl
    (ctx.ins.entry lh cl n.1) (ctx.ins.entry lh cl m.1)
  have kh := ctx.ins.down lh kl
  obtain ⟨h',r'⟩ := ctx.place lh (show Map_d D k l h from ⟨kl,_,_,cl,r⟩)
  obtain ⟨f',e'⟩ := ctx.place kh (show Map_d D j k f from ⟨jk,_,_,ck,e⟩)
  obtain ⟨g',s'⟩ := ctx.place kh (show Map_d D j k g from ⟨jk,_,_,ck,s⟩)
  exact ⟨k,jk,kl,h',f',g',⟨h,r'⟩,⟨f,e'⟩,⟨g,s'⟩,ctx.product lh e' r' n u,ctx.product lh s' r' m v⟩

end TailPlan

end InfinitaryCombinatorics.Jensen.MorassTwo
