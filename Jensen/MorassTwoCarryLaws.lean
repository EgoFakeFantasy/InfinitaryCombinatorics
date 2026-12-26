import MorassTwoCarryImages

/-! # Composition and the critical points of the right embedding

The naturality square tests the entire domain of an arrow starting
below i. Above it, the product law on cuts is needed on the rest of
the row. Use the old moving branch itself to witness the new critical
point.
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


namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ horizontal (lh : M.mem l H) (p : Map_d E j k f) (q : Map_d E k l g)
    (pr : Product_d f g h) (u' : CarryImage_d D E i t V τ j k f u)
    (v' : CarryImage_d D E i t V τ k l g v) (w' : CarryImage_d D E i t V τ j l h w) :
    Product_d u v w := by
  have kh := ctx.ins.down lh q.1
  have jh := ctx.ins.down kh p.1
  rcases ctx.side jh with ji|ij
  · obtain ⟨⟨_,e,m⟩,s⟩ := (ctx.early ji).mp u'
    have yk := (ctx.idx.map.fn.bound_l e).2
    obtain ⟨r,r'⟩ := ctx.idx.map.get lh
    have n := ctx.image_leg e r' v'
    intro x y z xy yz
    obtain ⟨d,xd⟩ := ctx.stage.get (ctx.old_index kh) p (ctx.stage.bounds yk m xy).1
    have lab := (ctx.stage.bounds (ctx.old_index kh) p xd).2
    obtain ⟨c,dc⟩ := ctx.stage.get (ctx.old_index lh) q lab
    obtain ⟨y',d'⟩ := ctx.carry kh lab
    obtain ⟨z',c'⟩ := ctx.carry lh (ctx.stage.bounds (ctx.old_index lh) q dc).2
    obtain rfl := ctx.stage.value yk m xy (s _ _ _ xd d')
    obtain rfl := ctx.stage.value (ctx.idx.map.fn.bound_l r').2 n yz (ctx.natural lh v' dc d' c')
    exact ((ctx.early ji).mp w').2 _ _ _ (pr _ _ _ xd dc) c'
  have ik : Le_d i k := .inr (ij.inside (ctx.ins.ord.mem kh) p.1)
  exact ctx.product lh ((ctx.late jh ij).mp u') ((ctx.late kh ik).mp v')
    ((ctx.late jh ij).mp w') pr

theoremₛ succ_bound (ja : M.mem j a) (s : M.SuccessorOf k j) : M.mem k H :=
  (Le_d.pred Z ctx.idx.left).mpr (Le_d.succ_le Z s
    (KP.successor_isOrdinal (ZF.modelsKP Z) (ctx.idx.oa.mem ja) s) ctx.idx.oa ja)

theoremₛ critical (ja : M.mem j a) (p : Rd_entry_d j u τ) (crit : Critical_d E j x)
    (pt : CarryPoint_d D i t V j x z) : Critical_d E u z := by
  have jh := ctx.old ja
  rcases ctx.side jh with ji|ij
  · exact ctx.idx.map.eq (ctx.idx.fixed _ ji) p ▸ (ctx.low_point ji).mp pt ▸ crit
  obtain ⟨k,w,A,f,y,s,cj,xw,m,fix,e,o⟩ := crit
  have kh := ctx.succ_bound ja s
  have leg := ctx.copy.back.leg kh m
  have old := (ctx.copy _ jh _ _).mp cj
  obtain ⟨v,q⟩ := ctx.idx.map.get kh
  obtain ⟨R,w',r⟩ := ctx.rank jh
  obtain ⟨S,v',n⟩ := ctx.rank kh
  have cp : CopyFork Z D H i a t V j k w A R S w' v' :=
    ⟨ctx.ins,ij,kh,s,old,r,n⟩
  obtain ⟨g,place⟩ := ctx.place kh leg
  have b' := (ctx.high_point jh ij r).mp pt
  obtain ⟨_,c⟩ := ctx.encode ij p r
  obtain ⟨l,z',d,h⟩ := cp.split leg (place.read Z r n) fix e o b'
  exact ⟨v,w',_,g,z',ctx.idx.succ p q ij s,c,b'.mem r,
    (ctx.full ij s.predecessor_mem p q).mpr ⟨f,place⟩,l,d,h⟩

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
