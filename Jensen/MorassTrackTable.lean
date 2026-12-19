import MorassTrackPrefix

/-! # Collecting all comparisons into one set in the model

First separate each graph inside θ × θ. Then use the power set to
bound the last coordinate of the triple that records a graph.
Neither step selects an external family of maps.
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
set_predicate TrackTable_d / trackTableMorass_m (ω A D G) in M using I :=
  ⟪(∀ i h f, Recorded_d(G,i,h,f) →
    ∃ δ x β y X, Track_d(ω,A,D,i,δ,x,h,β,y,X) ∧ Traces_d(D,i,h,β,X,f)) ∧
    ∀ i δ x h β y X, Track_d(ω,A,D,i,δ,x,h,β,y,X) →
      ∃ f, Recorded_d(G,i,h,f) ∧ Traces_d(D,i,h,β,X,f)⟫

theoremₛ Selection.trace_graph (ctx : Selection Z ω κ θ d T A D)
    (cart : M.IsCartesianProduct (pairs Z) C θ θ) (i h β X : M.Domain) :
    ∃ f, M.MemberSubset f C ∧ Traces_d D i h β X f := by
  obtainₛ f, cut := ⟪p ∈ C | ∃ a b, kpair_sat_l(p,a,b) ∧ TracePair_d(D,i,h,β,X,a,b)⟫
  refine ⟨f,fun _ m => ((cut _).mp m).1,?_⟩
  intro a b
  constructor
  · rintro ⟨p,k,m⟩
    obtain ⟨_,_,_,l,v⟩ := (cut _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
    exact v
  intro v
  obtain ⟨p,k⟩ := (pairs Z).total a b
  refine ⟨p,k,(cut _).mpr ⟨?_,a,b,k,v⟩⟩
  obtain ⟨_,_,r,s,_⟩ := v
  exact (cart _).mpr ⟨a,ctx.below_top s,b,ctx.below_top r,k⟩

theoremₛ Selection.height_bound (ctx : Selection Z ω κ θ d T A D)
    (r : RankAt_d D h β y) : M.mem h θ :=
  ctx.ht.1.transitive _ (ctx.raw r.selected).2.1 _ (ctx.raw r.selected).sm.1

theoremₛ Selection.table (ctx : Selection Z ω κ θ d T A D) :
    ∃ G, TrackTable_d (pairs Z) ω A D G := by
  let I := pairs Z
  obtainₛ C, cart := ⟪θ × θ⟫ using I
  obtainₛ V, pow := ⟪𝒫(C)⟫
  obtainₛ P, inner := ⟪θ × V⟫ using I
  obtainₛ W, outer := ⟪θ × P⟫ using I
  obtainₛ G, read := ⟪r ∈ W | ∃ i h f, Rd_triple_d(r,i,h,f) ∧
    ∃ δ x β y X, Track_d(ω,A,D,i,δ,x,h,β,y,X) ∧ Traces_d(D,i,h,β,X,f)⟫ using I
  refine ⟨G,?_,?_⟩
  · rintro i h f ⟨r,m,t⟩
    obtain ⟨_,_,_,_,l,a⟩ := (read _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t l
    exact a
  intro i δ x h β y X tr
  obtain ⟨f,sub,g⟩ := ctx.trace_graph cart i h β X
  obtain ⟨r,t⟩ := triple_ex Z i h f
  refine ⟨f,⟨r,(read _).mpr ⟨?_,i,h,f,t,δ,x,β,y,X,tr,g⟩,t⟩,g⟩
  obtain ⟨z,k,l⟩ := t
  exact (outer _).mpr ⟨i,ctx.height_bound tr.source,z,
    (inner _).mpr ⟨h,ctx.height_bound tr.target,f,(pow _).mpr sub,k⟩,l⟩

end InfinitaryCombinatorics.Jensen.Morass
