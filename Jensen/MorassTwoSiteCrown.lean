import MorassTwoSiteGrowth
import MorassTwoSliceEndpoint

/-! # Closing the marked sequence at height κ

The upper height and the distinguished lower coordinate are both κ.
All proper rows still satisfy the old κ bounds. Only the new rows use θ.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Crown_d / morassTwoCrown_m (κ θ δ B P E T J Y L F W g) in M using I :=
  ⟪(∃ D U i x f, SiteSequence_d(κ,B,D,U,i,x,f,κ,P)) ∧
    SiteTable_d(κ,B,P,E,T,J,Y) ∧ SiteGraph_d(P,B,κ,Y,L) ∧
    ChangeLimit_d(θ,E,κ,T,κ,Y,L,δ,F,W,g)⟫

set_predicate MarkAtKappa_d / morassTwoMarkAtKappa_m (κ θ δ F W g) in M using I :=
  ⟪TowerAt_d(θ,F,W,κ) ∧ Pt_d(W,κ,κ) ∧ RowMark_d(F,κ,δ,g)⟫

end

theoremₛ TerminalPlan_d.small (plan : TerminalPlan_d κ θ δ Γ B) : M.mem δ θ := by
  obtain ⟨_,c⟩ := plan.2.2.2
  exact plan.2.2.1.small plan.1.predecessor_mem c

theoremₛ Crown_d.mark (v : Crown_d (pairs Z) κ θ δ B P E T J Y L F W g) :
    MarkAtKappa_d (pairs Z) κ θ δ F W g :=
  ⟨v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.2.2.1⟩

theoremₛ MarkAtKappa_d.width (v : MarkAtKappa_d (pairs Z) κ θ δ F W g) (ot : M.IsOrdinal θ) :
    ∃ w A, M.mem w θ ∧ Cell_d F κ w A ∧ Arrow_d δ w g := by
  obtain ⟨top,⟨_,_,c,ka⟩,w,A,e,b⟩ := v
  obtain ⟨_,_,u,_⟩ := top.top c
  have kn := (u.upper ot).low.down u.2.1.predecessor_mem ka
  exact ⟨w,A,u.2.2.2.1 _ kn _ _ e,e,b⟩

theoremₛ MarkAtKappa_d.small (v : MarkAtKappa_d (pairs Z) κ θ δ F W g)
    (base : Base Z ω θ) (od : M.IsOrdinal δ) : M.mem δ θ := by
  obtain ⟨w,_,wt,_,a⟩ := v.width base.ord
  have s : Few_d (pairs Z) θ δ :=
    ⟨w,wt,g,fn0_function_l (ZF.modelsKP Z) a.1,fun _ _ _ => a.inj Z od⟩
  exact s.below base.reg.isCardinal od

end InfinitaryCombinatorics.Jensen.MorassTwo
