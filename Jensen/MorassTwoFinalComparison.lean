import MorassTwoMarkedGapUnion

/-! # Comparison with a completed limit

A single later mark bounds the image in the limit. The other two
requirements, agreement below the first missing label and no omissions
above the remaining requests, follow by testing all proper factors.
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

namespace Assembled
variable (ctx : Assembled Z D θ i X Q S R F J U)
include ctx

theoremₛ final_bound (p : Rd_entry_d a s Q) (u : Rd_entry_d a f U) :
    RangeBound_d F θ f := by
  obtain ⟨_,_,ab,q⟩ := ctx.high _ (ctx.at_mark p).1
  obtain ⟨_,v⟩ := ctx.at_row q
  obtain ⟨_,h,k⟩ := ctx.factor p q ab u v
  obtain ⟨z,⟨_,_,c,zc⟩,bd⟩ := h.bounded
  have bt := (ctx.at_mark q).1
  have m := ctx.out.last v
  have st := ctx.out.front
  obtain ⟨d,zd⟩ := st.get ctx.out.tj m ⟨_,_,(ctx.out.keep _ bt _ _).mpr c,zc⟩
  refine ⟨d,(st.bounds ctx.out.tj m zd).2,?_⟩
  intro x y xy
  obtain ⟨_,xz,zy⟩ := st.mid ctx.out.tj (ctx.out.keep.leg bt h.leg) m (ctx.out.last u) k xy
  rcases bd _ _ xz with rfl|e
  · exact .inl (st.value ctx.out.tj m zy zd)
  exact .inr ((st.strict ctx.out.tj m zy zd).mp e)

theoremₛ final_comparison (leg : Map_d F i θ t) (all : CommonProduct_d Q U t)
    (p : Rd_entry_d a s Q) (u : Rd_entry_d a f U) : GrowingMap F i X a θ s t f := by
  have at' := (ctx.at_mark p).1
  have m := (ctx.at_mark p).2.1
  have n := ctx.out.keep.leg at' m
  have union := ctx.union_iff leg all
  refine ⟨n,leg,ctx.out.last u,all _ _ _ p u,?_,ctx.final_bound p u,?_,?_⟩
  · obtain ⟨_,_,ab,q⟩ := ctx.high _ at'
    obtain ⟨_,h⟩ := ctx.pair ab p q
    exact (growingMap_iff.mp h).gain.then_gain fun x g => (union x).mpr ⟨_,_,q,g⟩
  · intro q d first qd x xd
    obtain ⟨_,_,c,dc⟩ := (ctx.bounds at' m qd).2
    apply ctx.out.fixed u ⟨_,_,c,((ctx.row at' c).1.transitive _ dc _ xd)⟩
    intro b mb g h
    obtain ⟨_,r⟩ := (ctx.marks b).mp mb
    exact ((ctx.read p r).mp h).fixed first qd _ xd
  intro x y pend xy
  obtain ⟨_,xz,zy⟩ := ctx.out.front.mid ctx.out.tj n (ctx.out.last u) leg (all _ _ _ p u) xy
  apply ctx.out.straight u zy
  intro b mb g d h zd
  obtain ⟨_,r⟩ := (ctx.marks b).mp mb
  have v := (ctx.read p r).mp h
  exact v.clear ⟨pend.1,fun e => pend.2 ((union x).mpr ⟨_,_,r,e⟩)⟩ (v.mul _ _ _ xz zd)

end Assembled

end InfinitaryCombinatorics.Jensen.MorassTwo
