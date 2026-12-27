import MorassTwoStraightComparison

/-! # Cofinal progress on a fixed set of requests

Q remembers one entrance at each marked endpoint. The hypothesis
only asks for a witness for each pair. A pending request at the
later endpoint forces uniqueness of the witness.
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

set_predicate PendingRows_d / morassTwoPendingRows_m (D θ i X Q) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(θ) ∧ Diagram_d(D,θ) ∧ EntranceLabels_d(D,i,X) ∧
    (∀ l ∈ θ, ∃ a s, l ∈ a ∧ rd_entry0_sat_l(a,s,Q)) ∧
    (∀ a s, rd_entry0_sat_l(a,s,Q) → a ∈ θ ∧ Map_d(D,i,a,s) ∧
      Within_d(X,s) ∧ ∃ x, Pending_d(X,s,x)) ∧
    (∀ a s t, rd_entry0_sat_l(a,s,Q) → rd_entry0_sat_l(a,t,Q) → Same_d(s,t)) ∧
    ∀ a b s t, a ∈ b → rd_entry0_sat_l(a,s,Q) → rd_entry0_sat_l(b,t,Q) →
      ∃ f, GrowingMap_d(D,i,X,a,b,s,t,f)⟫

structure ProgressChain (Z : M.Models ZF) (D θ i X Q : M.Domain) : Prop extends Limit Z D θ where
  labels : EntranceLabels_d D i X
  high : ∀ l, M.mem l θ → ∃ a s, M.mem l a ∧ Rd_entry_d a s Q
  at_mark : ∀ {a s}, Rd_entry_d a s Q → M.mem a θ ∧ Map_d D i a s ∧
    Within_d X s ∧ ∃ x, Pending_d X s x
  single : ∀ {a s t}, Rd_entry_d a s Q → Rd_entry_d a t Q → s = t
  pair : ∀ {a b s t}, M.mem a b → Rd_entry_d a s Q → Rd_entry_d b t Q →
    ∃ f, GrowingMap_d D i X a b s t f

theoremₛ progressChain_iff (Z : M.Models ZF) :
    PendingRows_d D θ i X Q ↔ ProgressChain Z D θ i X Q := by
  constructor
  · rintro ⟨o,d,l,h,r,t,u⟩
    exact ⟨⟨⟨o.1,d⟩,o⟩,l,h,fun {_ _} => r _ _,fun {_ _ _} => t _ _ _,
      fun {_ _ _ _} => u _ _ _ _⟩
  intro p
  exact ⟨p.lim,p.diag,p.labels,p.high,fun _ _ => p.at_mark,fun _ _ _ => p.single,
    fun _ _ _ _ => p.pair⟩

structure Comparisons (Z : M.Models ZF) (D θ i X Q S R : M.Domain) : Prop
    extends ProgressChain Z D θ i X Q where
  marks : ∀ a, M.mem a S ↔ ∃ s, Rd_entry_d a s Q
  maps : ∀ a b f, M.mem b θ → (Map_d R a b f ↔ Comparing_d D i X Q a b f)

theoremₛ ProgressChain.comparisons (ctx : ProgressChain Z D θ i X Q) :
    ∃ S R, Comparisons Z D θ i X Q S R := by
  obtainₛ S, r := ⟪a ∈ θ | ∃ s, rd_entry0_sat_l(a,s,Q)⟫
  obtain ⟨R,d⟩ := comparison_table ctx.toStage i X Q
  refine ⟨S,R,ctx,fun a => (r a).trans ⟨And.right,?_⟩,d⟩
  rintro ⟨s,e⟩
  exact ⟨(ctx.at_mark e).1,s,e⟩

namespace Comparisons
variable (ctx : Comparisons Z D θ i X Q S R)
include ctx

theoremₛ mark (u : Rd_entry_d a s Q) : M.mem a S := (ctx.marks a).mpr ⟨s,u⟩

theoremₛ read (u : Rd_entry_d a s Q) (v : Rd_entry_d b t Q) :
    Map_d R a b f ↔ GrowingMap D i X a b s t f := by
  rw [ctx.maps _ _ _ (ctx.at_mark v).1]
  refine ⟨?_,fun h => ⟨s,t,u,v,growingMap_iff.mpr h⟩⟩
  rintro ⟨_,_,p,q,h⟩
  obtain rfl := ctx.single p u
  obtain rfl := ctx.single q v
  exact growingMap_iff.mp h

theoremₛ comparison (u : Rd_entry_d a s Q) (v : Rd_entry_d b t Q) (ab : M.mem a b) :
    ∃ f, Map_d R a b f := by
  obtain ⟨_,r⟩ := ctx.pair ab u v
  exact ⟨_,(ctx.read u v).mpr (growingMap_iff.mp r)⟩

end Comparisons

end InfinitaryCombinatorics.Jensen.MorassTwo
