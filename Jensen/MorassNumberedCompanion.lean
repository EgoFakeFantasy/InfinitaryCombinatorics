import MorassLimitRanks

/-! # The companion of a discontinuous numbered endpoint

Use the raw companion at the supremum of the strict trace. Its
source has exactly the old order type. The earlier comparison
therefore occurs in the same table with the same source rank.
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

theoremₛ Network.companion (net : Network Z ω κ θ d T A D G)
    (tr : Track_d (pairs Z) ω A D i δ x h β y X) (lim : M.IsLimitOrdinal x)
    (read : ∀ t, M.mem t x → ∀ b, Rd_entry_d t b f ↔ TracePair_d D i h β X t b)
    (no : ¬ ContinuousEnd_d f x y) : Companion_d G h i f x y := by
  have r := net.raw tr.target.selected
  have bounded : ¬ CofinalTrace_d β X := fun co =>
    no (tr.continuous net.toSelection lim read co)
  obtain ⟨ν,nb,sm,_,Q,k,eq⟩ := tr.crossing.companion net.arc r.sm (net.wh r)
    r.1.2.1 tr.visit.1 tr.visit.2.1 bounded
  obtain ⟨z,w⟩ := net.rank (net.down tr.target.selected nb sm)
  have ty : TraceType_d ν Q δ := tr.2.2.2.2.2.change fun a =>
    and_comm.trans ((eq a).symm.trans and_comm)
  have g : Track_d (pairs Z) ω A D i δ x h ν z Q :=
    ⟨tr.source,w,tr.visit.1,tr.visit.2.1,k,ty⟩
  obtain ⟨p,m,e,u⟩ := net.record g
  refine ⟨z,(w.lt Z tr.target).mp nb,p,m,e,?_⟩
  intro t tx b v
  have pair := (read _ tx _).mp v
  obtain ⟨_,α,a,ab,ax⟩ := tr.strict net.toSelection pair tx
  obtain ⟨l,γ,a',s,j,_⟩ := pair
  have eq' := a.injective Z a'
  subst l
  obtain ⟨an,aq⟩ := (eq _).mpr ⟨ab,ax⟩
  have same l (la : M.mem l α) : M.mem l X ↔ M.mem l Q :=
    ⟨fun b => ((eq _).mpr ⟨r.sm.2.1.transitive _ ab _ la,b⟩).2,
      fun b => ((eq _).mp ⟨sm.2.1.transitive _ an _ la,b⟩).2⟩
  exact (u _ _).mpr ⟨_,γ,a,s,j.change fun l =>
    ⟨fun b => ⟨(same l b.2).mp b.1,b.2⟩,fun b => ⟨(same l b.2).mpr b.1,b.2⟩⟩,
    .inr ⟨an,aq⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
