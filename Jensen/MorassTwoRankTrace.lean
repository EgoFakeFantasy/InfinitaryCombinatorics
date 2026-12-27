import MorassTwoRankLaw
import MorassStraightGate
import MorassTraceGap
import MorassTwoReflection
import MorassTwoInitialMaps

/-! # Reading a path rank along a horizontal row

At coordinate i the closed prefix up to the value of p has a canonical
map into the closed prefix up to the global rank of p. Each point is
sent to the rank of its unique continuation below p. These local traces
increase by inclusion, are continuous at limits and cover the rank.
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

set_predicate RankPoint_d / morassTwoRankPoint_m (D T p i x α) in M :=
  ⟪∃ r, Shadow_d(D,r,p,i,x) ∧ rd_entry0_sat_l(r,α,T)⟫

set_predicate RankSeen_d / morassTwoRankSeen_m (D T p i α) in M :=
  ⟪∃ x, RankPoint_d(D,T,p,i,x,α)⟫

namespace RankPoint_d
variable (ctx : Numbered Z D θ P T w) (mp : M.mem p P)

theoremₛ last (u : Rd_entry_d p β T) (v : Rd_entry_d i x p) :
    RankPoint_d D T p i x β := ⟨p,self_shadow _ v,u⟩

theoremₛ bound (h : RankPoint_d D T p i x α) (hp : Path_d D θ p)
    (v : Rd_entry_d i a p) : Le_d x a := by
  obtain ⟨_,s,_⟩ := h
  exact s.le hp v

include ctx

theoremₛ rank (h : RankPoint_d D T p i x α) (u : Rd_entry_d p β T) : Le_d α β := by
  obtain ⟨r,s,v⟩ := h
  rcases s.under with rfl|l
  · exact .inl (ctx.eq v u)
  exact .inr ((ctx.order v u).mp l)

include mp

theoremₛ get (v : Rd_entry_d i a p) (l : Le_d x a) :
    ∃ α, RankPoint_d D T p i x α := by
  obtain ⟨r,m,s⟩ := ctx.trace mp v l
  obtain ⟨α,u⟩ := ctx.image m
  exact ⟨α,r,s,u⟩

theoremₛ unique (h : RankPoint_d D T p i x α) (k : RankPoint_d D T p i x β) :
    α = β := by
  obtain ⟨r,s,u⟩ := h
  obtain ⟨t,b,v⟩ := k
  obtain rfl := ctx.shadow_unique (ctx.path (ctx.member u)) (ctx.path (ctx.member v)) (ctx.path mp) s b
  exact ctx.eq u v

theoremₛ strict (h : RankPoint_d D T p i x α) (k : RankPoint_d D T p i y β) :
    M.mem x y ↔ M.mem α β := by
  obtain ⟨r,s,u⟩ := h
  obtain ⟨t,b,v⟩ := k
  have hr := ctx.path (ctx.member u)
  have ht := ctx.path (ctx.member v)
  exact ⟨fun m => (ctx.order u v).mp (ctx.shadow_order hr ht (ctx.path mp) s b m).below,
    fun l => ctx.shadow_lt hr ht (ctx.path mp) s b ((ctx.order u v).mpr l)⟩

theoremₛ later (h : RankPoint_d D T p i x α) (ij : M.mem i j) (jt : M.mem j θ) :
    RankSeen_d D T p j α := by
  obtain ⟨r,s,u⟩ := h
  have hr := ctx.path (ctx.member u)
  obtain ⟨y,e⟩ := hr.get jt
  exact ⟨y,r,s.later ctx.toStage hr (ctx.path mp) ij e,u⟩

theoremₛ earlier (h : RankPoint_d D T p i x α) (lim : M.IsLimitOrdinal i) :
    ∃ j, M.mem j i ∧ RankSeen_d D T p j α := by
  obtain ⟨r,⟨a,s|⟨rfl,e⟩⟩,u⟩ := h
  · have hr := ctx.path (ctx.member u)
    have hp := ctx.path mp
    have it := hr.idx s.1
    obtain ⟨k,ki⟩ := lim.2.1
    obtain ⟨j,_,y,b,f,m,yx,ba⟩ := Ancestors_d.common ctx.toStage it lim ki
      (hr.point s.1) (hp.point s.2.1)
    obtain ⟨b',v⟩ := hp.get (ctx.down it m.1)
    obtain rfl := ctx.uniq it ⟨f,m,ba⟩ (hp.edge m.1 v s.2.1)
    exact ⟨j,m.1,y,r,(ctx.pull_ray hr hp s v m ba yx).shadow,u⟩
  obtain ⟨j,ji⟩ := lim.2.1
  obtain ⟨y,v⟩ := (ctx.path mp).get (ctx.down ((ctx.path mp).idx e) ji)
  exact ⟨j,ji,y,last u v⟩

end RankPoint_d

theoremₛ rank_seen (ctx : Numbered Z D θ P T w) (u : Rd_entry_d p β T) (l : Le_d α β) :
    ∃ j, M.mem j θ ∧ RankSeen_d D T p j α := by
  have hp := ctx.path (ctx.member u)
  rcases l with rfl|m
  · obtain ⟨j,jt⟩ := ctx.lim.2.1
    obtain ⟨y,v⟩ := hp.get jt
    exact ⟨j,jt,y,RankPoint_d.last u v⟩
  obtain ⟨r,mr,v⟩ := ctx.preimage (ctx.wo.transitive _ (ctx.level u) _ m)
  obtain ⟨j,y,_,s⟩ := (ctx.order v u).mpr m
  exact ⟨j,(ctx.path mr).idx s.1,y,r,s.shadow,v⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
