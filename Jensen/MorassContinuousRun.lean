import MorassCompanionCrossing

/-! # The common lower comparisons at a continuous endpoint

The hypothesis only asks for cofinally many earlier labels in the
image that are visited from the new height. Each visitor contains
the old slice and lies inside the enlarged hull.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FrequentBelow_d / frequentBelow_m (ω A κ β X a) in M using I :=
  ⟪∀ z ∈ β, ∃ α ∈ β, α ∈ X ∧ z ∈ α ∧ SmallLimit_d(ω,κ,α) ∧
    ∃ H, Crossing_d(ω,A,κ,α,a,H)⟫

theoremₛ FrequentBelow_d.cofinal (d : FrequentBelow_d (pairs Z) ω A κ β X a) :
    CofinalTrace_d β X := by
  intro z m
  obtain ⟨b,bb,bx,zb,_⟩ := d _ m
  exact ⟨b,bb,bx,zb⟩

structure ContinuousRun (Z : M.Models ZF) (ω T A κ β U L B W E s p i X a Y : M.Domain) : Prop
    extends Enlargement Z ω T A κ β U L B W E s p i X s a Y where
  lt : M.mem a κ
  dense : FrequentBelow_d (pairs Z) ω A κ β X a

structure VisitedLayer (Z : M.Models ZF)
    (ω A κ β X a Y α V N D R F t H : M.Domain) : Prop where
  ab : M.mem α β
  ax : M.mem α X
  sm : SmallLimit_d (pairs Z) ω κ α
  loc : FirstSpan_d (pairs Z) ω A κ α V N D R F t
  vx : M.mem V X
  visit : Crossing_d (pairs Z) ω A κ α a H
  contains : ∀ z, M.mem z V → M.mem z X → M.mem z H
  sub : M.MemberSubset H Y
  closed : Shut_d D H

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ layer (ab : M.mem α β) (ax : M.mem α X) (sm' : SmallLimit_d (pairs Z) ω κ α)
    (hit : Crossing_d (pairs Z) ω A κ α a H) :
    ∃ V N D R F t, VisitedLayer Z ω A κ β X a Y α V N D R F t H := by
  have arc := run.arc
  obtain ⟨K,V,N,D,R,F,t,l,vx,cut,k⟩ := run.visit.slice arc run.sm.2.1 ab ax sm'
  obtain ⟨_,_,_,_,_,_,m,l',d,cmp⟩ := hit.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := l.unique arc.hierarchy l'
  have small := ((crossing_iff arc.hierarchy l d).mp k).2.1
  have vu := run.hull.1 _ (run.toEnlargement.sub _ vx)
  obtain ⟨cd,cf⟩ := arc.hierarchy.down l.1 run.loc.1 vu run.hull.1
    run.hull.2.1.2.2.2.1 (run.toEnlargement.sub _ vx)
  have my := sub_comp (sub_comp small.2.1.2.1 cut.left) run.toEnlargement.sub
  exact ⟨_,_,_,_,_,_,ab,ax,sm',l,vx,hit,
    fun _ zv zx => hit.mono arc.hierarchy k run.ia _ ((cut _).mpr ⟨zx,zv⟩),
    cmp.1.2.2 _ ⟨run.hull.2.1.1,my,my,cd,cf.mono l.2.2.2.1.1⟩,
    cmp.1.2.1.2.2.2.1⟩

theoremₛ above (zb : M.mem z β) :
    ∃ α V N D R F t H, M.mem z α ∧ VisitedLayer Z ω A κ β X a Y α V N D R F t H := by
  obtain ⟨α,ab,ax,za,d,H,h⟩ := run.dense _ zb
  obtain ⟨_,_,_,_,_,_,m⟩ := run.layer ab ax d h
  exact ⟨_,_,_,_,_,_,_,_,za,m⟩

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass
