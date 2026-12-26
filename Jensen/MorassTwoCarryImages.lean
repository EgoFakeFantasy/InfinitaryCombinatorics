import MorassTwoCarryPoints

/-! # The arrow component on both sides of the cut

For sources before the cut the entire source row is fixed.
Naturality determines the image arrow uniquely. Existence follows
by factoring at i and using the prescribed entrance t. For later
sources use the lifted graphs even off the image of the point map.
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


set_predicate EarlyImage_d / morassTwoEarlyImage_m (D E i t V τ j k f g) in M :=
  ⟪(∃ v, rd_entry0_sat_l(k,v,τ) ∧ Map_d(E,j,v,g)) ∧
    ∀ x y z, rd_entry0_sat_l(x,y,f) → CarryPoint_d(D,i,t,V,k,y,z) → rd_entry0_sat_l(x,z,g)⟫

set_predicate CarryImage_d / morassTwoCarryImage_m (D E i t V τ j k f g) in M :=
  ⟪(j ∈ i ∧ EarlyImage_d(D,E,i,t,V,τ,j,k,f,g)) ∨
    (Le_d(i,j) ∧ Placed_d(D,i,t,V,j,k,f,g))⟫

namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ early (ji : M.mem j i) :
    CarryImage_d D E i t V τ j k f g ↔ EarlyImage_d D E i t V τ j k f g := by
  refine ⟨?_,fun p => .inl ⟨ji,p⟩⟩
  rintro (⟨_,p⟩|⟨ij,_⟩)
  · exact p
  exact (ij.not_lt Z (ctx.ins.ord.mem (ctx.ins.down ctx.ins.first ji)) ji).elim

theoremₛ late (jh : M.mem j H) (ij : Le_d i j) :
    CarryImage_d D E i t V τ j k f g ↔ Placed_d D i t V j k f g := by
  refine ⟨?_,fun p => .inr ⟨ij,p⟩⟩
  rintro (⟨ji,_⟩|⟨_,p⟩)
  · exact (ij.not_lt Z (ctx.ins.ord.mem jh) ji).elim
  exact p

theoremₛ fixed_image (ki : M.mem k i) (p : Map_d E j k f) :
    CarryImage_d D E i t V τ j k f f := by
  have ji := (ctx.ins.ord.mem ctx.ins.first).transitive _ ki _ p.1
  refine .inl ⟨ji,⟨k,ctx.idx.fixed _ ki,p⟩,?_⟩
  intro _ _ _ xy l
  exact (ctx.low_point ki).mp l ▸ xy

theoremₛ entry_image (p : Map_d E j i f) :
    ∃ g, EarlyImage_d D E i t V τ j i f g := by
  have e := ctx.copy.leg ctx.ins.last ctx.ins.enter
  obtain ⟨g,m,r⟩ := ctx.stage.compose ctx.ab_mem p e
  refine ⟨g,⟨a,ctx.idx.start,m⟩,?_⟩
  intro x y z xy l
  obtain ⟨u,h⟩ := ctx.stage.get ctx.ab_mem e
    (ctx.stage.bounds (ctx.old_index ctx.ins.first) p xy).2
  exact ctx.carry_eq ctx.ins.first (ctx.carry_first h) l ▸ r _ _ _ xy h

theoremₛ early_step (kh : M.mem k H) (ik : M.mem i k) (ji : M.mem j i)
    (p : Map_d E j k f) : ∃ g, EarlyImage_d D E i t V τ j k f g := by
  have kk := ctx.old_index kh
  obtain ⟨l,n,u,v,r⟩ := ctx.stage.factor kk ji ik p
  obtain ⟨h,⟨_,e,q⟩,s⟩ := ctx.entry_image u
  have qa : Map_d E j a h := ctx.idx.map.eq e ctx.idx.start ▸ q
  obtain ⟨z,kz⟩ := ctx.idx.map.get kh
  obtain ⟨n',m⟩ := ctx.place kh (ctx.copy.back.leg kh v)
  have t' : Map_d E a z n' := (ctx.full (.inl rfl) ik ctx.idx.start kz).mpr ⟨n,m⟩
  obtain ⟨g,e',o⟩ := ctx.stage.compose (ctx.idx.map.fn.bound_l kz).2 qa t'
  refine ⟨g,⟨z,kz,e'⟩,?_⟩
  intro x y y' xy b'
  obtain ⟨d,xd,dy⟩ := ctx.stage.mid kk u v p r xy
  obtain ⟨d',pd⟩ := ctx.carry ctx.ins.first (ctx.stage.bounds kk v dy).1
  exact o _ _ _ (s _ _ _ xd pd) (ctx.commute kh (.inl rfl) m dy pd b')

theoremₛ image (kh : M.mem k H) (p : Map_d E j k f) :
    ∃ g, CarryImage_d D E i t V τ j k f g := by
  rcases ctx.side (ctx.ins.down kh p.1) with ji|ij
  · rcases ctx.side kh with ki|rfl|ik
    · exact ⟨f,ctx.fixed_image ki p⟩
    · obtain ⟨g,m⟩ := ctx.entry_image p
      exact ⟨g,.inl ⟨ji,m⟩⟩
    obtain ⟨g,m⟩ := ctx.early_step kh ik ji p
    exact ⟨g,.inl ⟨ji,m⟩⟩
  obtain ⟨g,m⟩ := ctx.place kh (ctx.copy.back.leg kh p)
  exact ⟨g,.inr ⟨ij,m⟩⟩

theoremₛ image_leg (l : Rd_entry_d j u τ) (r : Rd_entry_d k v τ)
    (h : CarryImage_d D E i t V τ j k f g) : Map_d E u v g := by
  rcases h with ⟨ji,⟨_,e,m⟩,_⟩|⟨ij,m⟩
  · have uj := ctx.idx.map.eq l (ctx.idx.fixed _ ji)
    have ve := ctx.idx.map.eq r e
    exact uj.symm ▸ ve.symm ▸ m
  exact (ctx.full ij m.1.1 l r).mpr ⟨f,m⟩

theoremₛ image_eq (kh : M.mem k H) (p : Map_d E j k f)
    (l : CarryImage_d D E i t V τ j k f g)
    (r : CarryImage_d D E i t V τ j k f h) : g = h := by
  have jh := ctx.ins.down kh p.1
  rcases ctx.side jh with ji|ij
  · obtain ⟨⟨v,q,e⟩,m⟩ := (ctx.early ji).mp l
    obtain ⟨⟨v',q',e'⟩,n⟩ := (ctx.early ji).mp r
    obtain rfl := ctx.idx.map.eq q q'
    have vk := (ctx.idx.map.fn.bound_l q).2
    obtain ⟨_,_,cj⟩ := ctx.table.cell (ctx.old_index jh)
    obtain ⟨_,_,cv⟩ := ctx.table.cell vk
    have ag := ctx.arrow vk cj cv e
    have ah := ctx.arrow vk cj cv e'
    apply ag.ext Z ah
    intro x y z xy xz
    obtain ⟨b',xb⟩ := ctx.stage.get (ctx.old_index kh) p (ctx.stage.bounds vk e xy).1
    obtain ⟨w,d⟩ := ctx.carry kh (ctx.stage.bounds (ctx.old_index kh) p xb).2
    exact (ag.eq xy (m _ _ _ xb d)).trans (ah.eq (n _ _ _ xb d) xz)
  exact ((ctx.late jh ij).mp l).unique Z ((ctx.late jh ij).mp r)

theoremₛ natural (kh : M.mem k H) (m : CarryImage_d D E i t V τ j k f g)
    (xy : Rd_entry_d x y f) (p : CarryPoint_d D i t V j x u)
    (q : CarryPoint_d D i t V k y v) : Rd_entry_d u v g := by
  rcases m with ⟨ji,_,m⟩|⟨ij,m⟩
  · obtain rfl := (ctx.low_point ji).mp p
    exact m _ _ _ xy q
  exact ctx.commute kh ij m xy p q

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
