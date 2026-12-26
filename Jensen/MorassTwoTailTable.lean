import MorassTwoIncoming
import MorassTwoScheduledStep

/-! # One internal table for all the new rows

The old cells are retained literally up to and including a.
New registries contain exactly the canonical pairs of indices and
arrows. Separation on one bounded set builds the graph, without
choosing an external sequence of ranks for the internal interval.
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


set_predicate Registry_d / morassTwoRegistry_m (D i a t V τ k B) in M :=
  ⟪∀ p, p ∈ B ↔ ∃ x g, kpair_sat_l(p,x,g) ∧ Incoming_d(D,i,a,t,V,τ,k,x,g)⟫

set_predicate FreshRow_d / morassTwoFreshRow_m (D i a t V τ k w B) in M :=
  ⟪(∃ S, CopyRank_d(D,i,t,V,k,S,w)) ∧ Registry_d(D,i,a,t,V,τ,k,B)⟫

set_predicate NewCell_d / morassTwoNewCell_m (D H i a t V τ y w B) in M :=
  ⟪(y ∈ H ∧ Cell_d(D,y,w,B)) ∨
    ∃ k, i ∈ k ∧ rd_entry0_sat_l(k,y,τ) ∧ FreshRow_d(D,i,a,t,V,τ,k,w,B)⟫

set_predicate NewTable_d / morassTwoNewTable_m (D H i a t V τ E) in M :=
  ⟪∀ y w B, Cell_d(E,y,w,B) ↔ NewCell_d(D,H,i,a,t,V,τ,y,w,B)⟫

theoremₛ Registry_d.read (r : Registry_d D i a t V τ k B) (Z : M.Models ZF) :
    Rd_entry_d x g B ↔ Incoming_d D i a t V τ k x g := by
  constructor
  · rintro ⟨p,e,m⟩
    obtain ⟨_,_,h,l⟩ := (r p).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e h
    exact l
  intro l
  obtain ⟨p,h⟩ := (pairs Z).total x g
  exact ⟨p,h,(r p).mpr ⟨x,g,h,l⟩⟩

theoremₛ FreshRow_d.unique (m : FreshRow_d D i a t V τ k v A) (Z : M.Models ZF)
    (n : FreshRow_d D i a t V τ k w B) : v = w ∧ A = B := by
  obtain ⟨⟨_,r⟩,u⟩ := m
  obtain ⟨⟨_,s⟩,q⟩ := n
  exact ⟨r.width s Z,Z.1.eq_of_same_members _ _ fun p => (u p).trans (q p).symm⟩

namespace TailPlan
variable (ctx : TailPlan Z κ D H K i a t V b τ)
include ctx

theoremₛ registry_pool : ∃ W, ∀ k y, M.mem i k → Rd_entry_d k y τ →
    ∀ p x g, KPair_d M p x g → Incoming_d D i a t V τ k x g → M.mem p W := by
  let I := pairs Z
  obtainₛ C, cart := ⟪κ × κ⟫ using I
  obtainₛ P, maps := ⟪𝒫(C)⟫
  obtainₛ W, entries := ⟪κ × P⟫ using I
  refine ⟨W,?_⟩
  intro k y ik q p x g h l
  obtain ⟨xk,sub⟩ := ctx.graph_bound q ik l
  exact (entries p).mpr ⟨x,xk,g,(maps g).mpr fun r m => (cart r).mpr (sub _ m),h⟩

theoremₛ fresh (q : Rd_entry_d k y τ) (ik : M.mem i k) :
    ∃ w B, FreshRow_d D i a t V τ k w B := by
  obtain ⟨W,r⟩ := ctx.registry_pool
  obtainₛ B, read := ⟪p ∈ W |
    ∃ x g, kpair_sat_l(p,x,g) ∧ Incoming_d(D,i,a,t,V,τ,k,x,g)⟫
  obtain ⟨S,w,s⟩ := ctx.rank (ctx.idx.map.fn.bound_l q).1
  refine ⟨w,B,⟨S,s⟩,fun p => (read p).trans ⟨And.right,fun l => ⟨?_,l⟩⟩⟩
  obtain ⟨x,g,h,e⟩ := l
  exact r _ _ ik q _ _ _ h e

theoremₛ build : ∃ E, NewTable_d D H i a t V τ E := by
  let I := pairs Z
  obtain ⟨W,pool⟩ := ctx.registry_pool
  obtainₛ T, regs := ⟪𝒫(W)⟫
  obtainₛ U, codes := ⟪κ × T⟫ using I
  obtainₛ G, entries := ⟪K × U⟫ using I
  obtainₛ Y, add := ⟪D ∪ G⟫
  obtainₛ E, read := ⟪p ∈ Y | ∃ y z w B, kpair_sat_l(p,y,z) ∧ kpair_sat_l(z,w,B) ∧
    NewCell_d(D,H,i,a,t,V,τ,y,w,B)⟫
  refine ⟨E,?_⟩
  intro y w B
  constructor
  · rintro ⟨z,⟨p,a',m⟩,b'⟩
    obtain ⟨_,_,_,_,_,l,r,h⟩ := (read p).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M a' l
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M b' r
    exact h
  intro cell
  obtain ⟨z,b'⟩ := I.total w B
  obtain ⟨p,a'⟩ := I.total y z
  refine ⟨z,⟨p,a',(read p).mpr ⟨(add p).mpr ?_,y,z,w,B,a',b',cell⟩⟩,b'⟩
  rcases cell with ⟨_,z',⟨p',l,m⟩,h⟩|⟨k,ik,q,⟨S,s⟩,r⟩
  · obtain rfl := kpair_unique_l M Z.1 b' h
    obtain rfl := kpair_unique_l M Z.1 a' l
    exact .inl m
  obtain ⟨kh,yk⟩ := ctx.idx.map.fn.bound_l q
  refine .inr ((entries p).mpr ⟨y,yk,z,(codes z).mpr
    ⟨w,ctx.width kh s,B,(regs B).mpr ?_,b'⟩,a'⟩)
  intro v vb
  obtain ⟨x,g,h,e⟩ := (r v).mp vb
  exact pool _ _ ik q _ _ _ h e

end TailPlan

end InfinitaryCombinatorics.Jensen.MorassTwo
