import MorassTwoStationaryMark

/-! # One stationary lower bound suffices

Reconstruct the induced limit by regularity at κ. A fixed lower mark
with coherent readings traces out a full path. The lower bound for its
rank follows from stationary comparison, with no narrowness assumption
on the reference diagram in this direction.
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

theoremₛ LocalTest_d.reach (test : LocalTest_d (pairs Z) κ θ S q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d G θ) (pos : Position_d G θ q β) : Reachable_d (pairs Z) κ θ β := by
  obtain ⟨D,U,V,L,i,a,u,X,b,_,stat,branch,tall⟩ := test
  have s := (openProjection_iff Z).mp b
  obtain ⟨R,E,A,g⟩ := s.induce_regular base
  have ctx : PanelLimit Z D κ U V κ L θ R E := ⟨⟨s.toLimitProjection,g.1⟩,g.2.1⟩
  have t := (base.next ht).2
  obtain ⟨p,hp,r⟩ := ctx.marked_path branch
  have often : OftenLE_d θ q p := by
    intro C c
    obtain ⟨x,m,n⟩ := stat.2 _ c
    obtain ⟨z,xz⟩ := pos.path.get (stat.1 _ m)
    obtain ⟨y,v,xy⟩ := r _ m
    have oz := path_value_ord (Z := Z) ⟨ht.1,d⟩ pos.path xz
    exact ⟨x,n,z,y,xz,xy,(ctx.tall_iff (stat.1 _ m) v oz).mp (tall x m z xz)⟩
  obtain ⟨P,T,w,book⟩ := path_book t ctx.diagram hp
  obtain ⟨γ,e⟩ := (book.listing Z).get hp
  have k : Position_d E θ p γ := ⟨P,T,w,book,e⟩
  have le := pos.le_of_often k t d ctx.diagram (s.panel_bounds base ht g).2.2 often
  exact Reachable_d.down (Z := Z) ⟨D,U,V,L,R,E,A,p,b,g,k⟩ le

theoremₛ localTest_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (stat : Oc_stationary_d θ S) (d : Diagram_d G θ) (n : NarrowLevels_d G θ θ)
    (pos : Position_d G θ q β) :
    LocalTest_d (pairs Z) κ θ S q ↔ Reachable_d (pairs Z) κ θ β :=
  ⟨fun h => h.reach base ht d pos,fun h => h.test base ht stat d n pos⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ReferenceTests_d / morassTwoReferenceTests_m (κ θ μ S G) in M using I :=
  ⟪∀ β ∈ μ, ∃ q, Ancestors_d(G,θ,β,q) ∧ LocalTest_d(κ,θ,S,q)⟫

end

theoremₛ referenceTest_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (stat : Oc_stationary_d θ S) (g : Simplified_d (pairs Z) θ μ G) (m : M.mem β μ) :
    (∃ q, Ancestors_d G θ β q ∧ LocalTest_d (pairs Z) κ θ S q) ↔
      Reachable_d (pairs Z) κ θ β := by
  obtain ⟨q,a,p⟩ := reference_rank g (base.next ht).2 m
  obtain ⟨d,n⟩ := reference_levels g ht.1
  rw [← localTest_iff base ht stat d n p]
  refine ⟨?_,fun t => ⟨q,a,t⟩⟩
  rintro ⟨r,b,t⟩
  obtain ⟨H,h,e⟩ := g.1
  have st : Stage Z G H := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 h,e⟩
  exact b.eq a st h.predecessor_mem ▸ t

theoremₛ referenceTests_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (stat : Oc_stationary_d θ S) (g : Simplified_d (pairs Z) θ μ G) :
    ReferenceTests_d (pairs Z) κ θ μ S G ↔ UnboundedRanks_d (pairs Z) κ θ μ := by
  rw [unbounded_iff Z]
  exact forall_congr' fun _ => forall_congr' fun m => referenceTest_iff base ht stat g m

end InfinitaryCombinatorics.Jensen.MorassTwo
