import MorassOrdinalRank
import MorassComposeImage

/-! # The order type of a strict trace

The trace rank depends only on the ordinals below the endpoint.
Computing it in an intermediate chart gives the same result.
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

set_predicate TraceType_d / traceType_m (β X δ) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(δ) ∧
    ∃ Y j, Slice_d(X,β,Y) ∧ Transitions.iso_sat(Y,δ,j)⟫

theoremₛ trace_type (Z : M.Models ZF) (bo : M.IsOrdinal β) (X : M.Domain) :
    ∃ δ, TraceType_d β X δ := by
  obtain ⟨Y,s⟩ := slice_ex Z X β
  obtain ⟨δ,j,o,g⟩ := number_subset Z bo s.right
  exact ⟨δ,o,Y,j,s,g⟩

theoremₛ TraceType_d.unique (h : TraceType_d β X δ) (Z : M.Models ZF)
    (k : TraceType_d β X ξ) : δ = ξ := by
  obtain ⟨o,_,_,s,f⟩ := h
  obtain ⟨p,_,_,t,g⟩ := k
  obtain rfl := s.unique Z t
  exact (mc_map_unique_l (ZF.models_kpi_l Z) f.toMc_map_d g.toMc_map_d
    o.transitive p.transitive).1

theoremₛ TraceType_d.change (h : TraceType_d β X δ)
    (eq : ∀ a, (M.mem a X ∧ M.mem a β) ↔ (M.mem a Y ∧ M.mem a α)) :
    TraceType_d α Y δ := by
  obtain ⟨o,H,j,s,g⟩ := h
  exact ⟨o,H,j,fun a => (s a).trans (eq a),g⟩

theoremₛ OrdinalTrace_d.to_type (tr : OrdinalTrace_d j P β δ)
    (Z : M.Models ZF) (iso : Mc_iso_d X P j) (od : M.IsOrdinal δ) :
    TraceType_d β X δ := by
  obtain ⟨Y,s⟩ := slice_ex Z X β
  have cp : Copies_d j Y δ := by
    refine ⟨fun x m => tr.forward iso (s.right _ m) (s.left _ m),?_⟩
    intro y yd
    obtain ⟨x,xb,xm,e⟩ := tr.back iso yd
    exact ⟨x,(s x).mpr ⟨xm,xb⟩,e⟩
  obtain ⟨k,g,_⟩ := restrict_copy Z iso cp
  exact ⟨od,Y,k,s,g⟩

theoremₛ TraceType_d.pull (h : TraceType_d δ Q ξ) (Z : M.Models ZF)
    (iso : Mc_iso_d X P j) (tr : OrdinalTrace_d j P β δ) (cp : Copies_d j Y Q) :
    TraceType_d β Y ξ := by
  obtain ⟨o,V,f,t,g⟩ := h
  obtain ⟨U,s⟩ := slice_ex Z Y β
  have sub : Copies_d j U V := by
    constructor
    · intro x m
      obtain ⟨y,n,e⟩ := cp.1 _ (s.left _ m)
      exact ⟨y,(t y).mpr ⟨n,(tr.2 _ _ e).mp (s.right _ m)⟩,e⟩
    intro y n
    obtain ⟨x,m,e⟩ := cp.2 _ (t.left _ n)
    exact ⟨x,(s x).mpr ⟨m,(tr.2 _ _ e).mpr (t.right _ n)⟩,e⟩
  obtain ⟨k,a,_⟩ := compose_copy Z iso sub g
  exact ⟨o,U,k,s,a⟩

end InfinitaryCombinatorics.Jensen.Morass
