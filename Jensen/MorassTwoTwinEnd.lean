import MorassTwoTwinArrival
import MorassTwoShiftTrace

/-! # Completing two moving coordinates on a narrow projection

Both ancestor functions are recovered inside the model. Width control
uses the regular cardinal bound and resets from the open diagram.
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

set_predicate TwinEnd_d / morassTwoTwinEnd_m (F H N P Q K θ ξ p q) in M :=
  ⟪(∃ B, Cell_d(F,H,θ,B)) ∧ N ∈ ξ ∧ ξ ∈ θ ∧
    Ancestors_d(F,H,N,p) ∧ Ancestors_d(F,H,ξ,q) ∧ Traces_d(P,p) ∧ Traces_d(Q,q) ∧
    ∀ i f, rd_entry0_sat_l(i,f,K) → ∃ x z, rd_entry0_sat_l(i,x,P) ∧
      rd_entry0_sat_l(i,z,Q) ∧ TwinGap_d(f,x,N,z,ξ)⟫

theoremₛ TwinTrack.finish (h : TwinTrack Z V H N J P Q R G a b)
    (out : CompletedTransport Z V H J R F L K) (n : M.IsOrdinal N) :
    ∃ θ ξ p q, TwinEnd_d F H N P Q K θ ξ p q := by
  have st := out.front
  have hl := out.tj
  obtain ⟨ξ,m,pt,read⟩ := h.higher out n
  obtain ⟨q,aq⟩ := Ancestors_d.make st hl pt
  obtain ⟨θ,B,c,l⟩ := pt
  have ns := (st.row hl c).1.transitive _ l _ m
  obtain ⟨p,ap⟩ := Ancestors_d.make st hl (show Pt_d F H N from ⟨θ,B,c,ns⟩)
  refine ⟨θ,ξ,p,q,⟨B,c⟩,m,l,ap,aq,?_,?_,?_⟩
  · intro i x ix
    obtain ⟨_,d⟩ := out.arrows.1 _ (h.motion.1.1.fn.bound_l ix).1
    exact ap.hit st hl ⟨_,out.last d,h.lower.terminal out n d ix⟩
  · intro i z iz
    obtain ⟨_,d⟩ := out.arrows.1 _ (h.motion.2.1.fn.bound_l iz).1
    exact aq.hit st hl ⟨_,out.last d,read _ _ _ d iz⟩
  intro i f d
  obtain ⟨_,ix⟩ := h.motion.1.1.get (out.marked d)
  obtain ⟨_,iz⟩ := h.motion.2.1.get (out.marked d)
  exact ⟨_,_,ix,iz,h.terminal out n d ix iz (read _ _ _ d iz)⟩

theoremₛ TwinMotion_d.complete (h : TwinMotion_d V H N J P Q)
    (st : Limit Z V H) (base : Base Z ω κ) (hk : M.mem H κ)
    (n : M.IsOrdinal N) (width : NarrowLevels_d V H κ)
    (resets : ResetsAt_d V H) (suc : M.SuccessorOf L H) :
    ∃ R F K θ ξ p q, TwinSteps_d P Q R ∧ MarkedEnd_d κ V H J R L F K ∧
      M.mem θ κ ∧ TwinEnd_d F H N P Q K θ ξ p q := by
  obtain ⟨R,G,_,_,t⟩ := h.select st
  have ht := t.toTransport
  obtain ⟨F,K,e⟩ := (ht.marked_iff base hk width (t.lower.bounds ht resets) suc).mp ⟨H,G,t.guide⟩
  obtain ⟨θ,ξ,p,q,m⟩ := t.finish (e.1.completed ht) n
  obtain ⟨_,c⟩ := m.1
  exact ⟨R,F,K,θ,ξ,p,q,t.steps,e,e.1.1.2.2.2 _ suc.predecessor_mem _ _ c,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
