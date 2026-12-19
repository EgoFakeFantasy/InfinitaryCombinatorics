import MorassTrackTable

/-! # Reading a recorded comparison at any of its edges

The prefix below the chosen edge is determined by its own endpoint
and seed, even when the recording came from a longer comparison.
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

structure Network (Z : M.Models ZF) (ω κ θ d T A D G : M.Domain) : Prop
    extends Selection Z ω κ θ d T A D where
  records : TrackTable_d (pairs Z) ω A D G

namespace Network
variable (net : Network Z ω κ θ d T A D G)
include net

theoremₛ record (tr : Track_d (pairs Z) ω A D i δ x h β y X) :
    ∃ f, Recorded_d G i h f ∧ Rd_entry_d x y f ∧ Traces_d D i h β X f := by
  obtain ⟨f,m,g⟩ := net.records.2 _ _ _ _ _ _ _ tr
  exact ⟨f,m,(g _ _).mpr tr.end_pair,g⟩

theoremₛ single (m : Recorded_d G i h f) : SingleValued_d f := by
  obtain ⟨_,_,_,_,_,tr,r⟩ := net.records.1 _ _ _ m
  exact fun _ _ _ p q => tr.single net.toSelection ((r _ _).mp p) ((r _ _).mp q)

theoremₛ at_edge (m : Recorded_d G i h f) (e : Rd_entry_d x y f) :
    ∃ δ β X, Track_d (pairs Z) ω A D i δ x h β y X ∧
      ∀ t, M.mem t x → ∀ z, Rd_entry_d t z f ↔ TracePair_d D i h β X t z := by
  obtain ⟨_,_,_,_,_,tr,r⟩ := net.records.1 _ _ _ m
  obtain ⟨δ,β,X,g,sub⟩ := tr.restrict net.toSelection ((r _ _).mp e)
  refine ⟨δ,β,X,g,?_⟩
  intro t tx z
  refine ⟨?_,fun p => (r _ _).mpr (sub _ _ p)⟩
  intro p
  obtain ⟨b,k,_⟩ := g.back net.toSelection tx
  obtain rfl := tr.single net.toSelection (sub _ _ k) ((r _ _).mp p)
  exact k

theoremₛ incoming (a : RankAt_d D i δ x) (b : RankAt_d D h β y)
    (v : Descends_d (pairs Z) ω A i δ h β) : Incoming_d G i x h y := by
  obtain ⟨ih,il,X,k,u⟩ := v
  obtain ⟨f,m,e,_⟩ := net.record ⟨a,b,ih,il,k,u⟩
  exact ⟨f,m,e⟩

theoremₛ visit_iff (b : RankAt_d D h β y) :
    VisitsAt_d G h y i ↔ HitFrom_d (pairs Z) ω A D i h β := by
  constructor
  · rintro ⟨x,f,m,e⟩
    obtain ⟨δ,_,_,tr,_⟩ := net.at_edge m e
    obtain rfl := tr.target.injective Z b
    exact ⟨δ,tr.source.selected,tr.visit⟩
  rintro ⟨δ,n,v⟩
  obtain ⟨x,a⟩ := net.rank n
  exact ⟨x,net.incoming a b v⟩

theoremₛ cofinal_iff (b : RankAt_d D h β y) :
    CofinalNode_d G h y ↔ Often_d (pairs Z) ω A D h β := by
  constructor
  · intro u l lh
    obtain ⟨i,ih,li,g⟩ := u _ lh
    exact ⟨i,ih,li,(net.visit_iff b).mp g⟩
  intro u l lh
  obtain ⟨i,ih,li,g⟩ := u _ lh
  exact ⟨i,ih,li,(net.visit_iff b).mpr g⟩

theoremₛ closed (h : M.Domain) : ClosedVisits_d G h := by
  rintro y s sh i ih le ⟨x,f,m,e⟩
  obtain ⟨δ,β,_,tr,_⟩ := net.at_edge m e
  obtain ⟨j,jh,js,v,last⟩ := net.last_hit (net.raw tr.target.selected) sh ih le
    ⟨δ,tr.source.selected,tr.visit⟩
  refine ⟨j,jh,js,(net.visit_iff tr.target).mpr v,?_⟩
  exact fun _ lh ls g => last _ lh ls ((net.visit_iff tr.target).mp g)

end Network

end InfinitaryCombinatorics.Jensen.Morass
