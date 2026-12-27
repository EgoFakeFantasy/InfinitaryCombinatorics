import MorassTwoPairTracks
import MorassTwoWidthProfile

/-! # Two site schedules on the shared towers

All clock and width information is inherited by the two projections.
The common upper comparisons stay on the original pair sequence.
In particular, no single-split comparison is asserted for either
projection.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

structure PairSchedule (Z : M.Models ZF) (κ B C P Γ R S X Y : M.Domain) : Prop
    extends PairTracks Z κ B C P Γ R S where
  firstWidth : WidthProfile B X Γ
  secondWidth : WidthProfile C Y Γ

theoremₛ PairRun.schedule (ctx : PairRun Z κ B C P Γ)
    (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C) (sub : M.MemberSubset Γ Λ) :
    ∃ R S X Y, PairSchedule Z κ B C P Γ R S X Y := by
  have rows {D} (t : Morass.Table_d (M := M) D Λ) : Morass.Table_d D Γ :=
    ⟨fun _ l => t.cell (sub _ l),fun _ l _ _ _ _ => t.eq (sub _ l)⟩
  obtain ⟨R,S,r⟩ := ctx.tracks
  obtain ⟨X,f⟩ := width_profile Z (rows one.rows)
  obtain ⟨Y,s⟩ := width_profile Z (rows two.rows)
  exact ⟨R,S,X,Y,r,f,s⟩

namespace PairSchedule
variable (ctx : PairSchedule Z κ B C P Γ R S X Y)
include ctx

theoremₛ firstRun : SiteRun Z κ X R Γ := by
  refine ⟨ctx.fst,?_⟩
  intro h hg
  obtain ⟨_,_,_,_,_,_,_,d,p,r⟩ := ctx.atPair _ hg
  refine ⟨_,_,_,_,_,ctx.lower d,p.1.profile ctx.firstWidth hg,?_,?_⟩
  · intro l lh D U i x f a
    obtain ⟨_,_,u⟩ := (ctx.left _ _ _ _ _ _).mp a
    have e := ctx.link u d lh
    exact ⟨e.1,e.2.1,e.2.2.1,fun s => (e.2.2.2.1 s).1,
      fun _ t => (ctx.firstWidth.discrete _ _ _ hg t).elim⟩
  intro lim k kj
  obtain ⟨_,lh,_,_,_,_,_,_,_,a,l⟩ := r.2 lim _ kj
  exact ⟨_,lh,_,_,_,_,_,ctx.lower a,l⟩

theoremₛ secondRun : SiteRun Z κ Y S Γ := by
  refine ⟨ctx.snd,?_⟩
  intro h hg
  obtain ⟨_,_,_,_,_,_,_,d,p,r⟩ := ctx.atPair _ hg
  refine ⟨_,_,_,_,_,ctx.upper d,p.second.profile ctx.secondWidth hg,?_,?_⟩
  · intro l lh D U i x f a
    obtain ⟨_,_,u⟩ := (ctx.right _ _ _ _ _ _).mp a
    have e := ctx.link u d lh
    refine ⟨e.1,e.2.1,?_,fun s => (e.2.2.2.1 s).1,
      fun _ t => (ctx.secondWidth.discrete _ _ _ hg t).elim⟩
    intro b A c
    obtain ⟨_,_,w,l⟩ := p.2.2.1
    obtain ⟨_,_,t,_⟩ := p.1.1.top w
    have ord := t.2.2.2.2.2.2.1.ord t.2.2.2.2.2.1.predecessor_mem w
    exact (ord.mem l).transitive _ p.2.1 _ (e.2.2.1 _ _ c)
  intro lim k kj
  obtain ⟨_,lh,_,_,_,_,_,_,_,a,l⟩ := r.2 lim _ kj
  exact ⟨_,lh,_,_,_,_,_,ctx.upper a,l⟩

end PairSchedule

end InfinitaryCombinatorics.Jensen.MorassTwo
