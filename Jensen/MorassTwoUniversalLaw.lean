import MorassTwoUniversalLeg

/-! # The order of choice for a universal terminal row

The diagram C, tower, horizontal map and the unused slots are fixed
first. Each embedding m has a view of C ending in m and a unique pair
of terminal marks displaying m on that same map.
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

set_predicate UniversalLegLaw_d / morassTwoUniversalLegLaw_m () in M :=
  ⟪∀ γ u w g q d, Formula.satisfies_isOrdinal_iff(γ) → Formula.satisfies_isOrdinal_iff(u) →
    Formula.satisfies_isOrdinal_iff(w) → Arrow_d(γ,u,g) → Arrow_d(γ,w,q) → Arrow_d(u,w,d) →
    Product_d(g,d,q) → MarkGaps_d(g,d) → ∃ v, EveryEmbedding_d(γ,u,w,g,q,d,v)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate UniversalRow_d / morassTwoUniversalRow_m (κ θ γ Γ C F V ξ g q d v) in M using I :=
  ⟪FullPlan_d(κ,θ,γ,Γ,C) ∧ AnchoredDiagram_d(κ,θ,C,F,V,ξ,g,q,d) ∧
    ∃ u A w B, Cell_d(F,κ,u,A) ∧ Cell_d(F,ξ,w,B) ∧ EveryEmbedding_d(γ,u,w,g,q,d,v)⟫

set_predicate UniversalLaw_d / morassTwoUniversalLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
      (γ ∈ θ ↔ ∃ Γ C F V ξ g q d v, UniversalRow_d(κ,θ,γ,Γ,C,F,V,ξ,g,q,d,v))⟫

end

def universalLegLaw : Sentence :=
  ⟨morassTwoUniversalLegLaw_m,morassTwoUniversalLegLaw_m_freeClosed⟩

def universalLaw : Sentence := ⟨morassTwoUniversalLaw_m,morassTwoUniversalLaw_m_freeClosed⟩

theoremₛ universalLegLaw_models (Z : M.Models ZF) : M.SatisfiesSentence universalLegLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoUniversalLegLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro _ _ _ _ _ _ og ou ow ag aq ad mul gaps
  exact gaps.every Z og ou ow ag aq ad mul

theoremₛ universalLegLaw_derives : Derives ZF universalLegLaw :=
  of_models .extensionality fun _ => universalLegLaw_models

theoremₛ UniversalRow_d.view (h : UniversalRow_d (pairs Z) κ θ γ Γ C F V ξ g q d v)
    (od : M.IsOrdinal δ) (am : Arrow_d δ γ m) :
    M.mem δ θ ∧ ∃ B J p t, TerminalPlan_d κ θ δ Γ B ∧ PlanView_d B C Γ J ∧
      Rd_entry_d κ m J ∧ Product_d m g p ∧ SwitchMark_d m q v t ∧ MarkPullback_d m p t d ∧
      PairTop_d (pairs Z) κ θ δ γ F V ξ p t := by
  obtain ⟨full,anchor,_,_,_,_,a,b,all⟩ := h
  obtain ⟨dt,_,_,plan,view,e⟩ := full.2 _ _ od am
  obtain ⟨_,_,ap,mul,at',sw,sq⟩ := all.2.2 _ _ od am
  obtain ⟨⟨⟨top,k,_⟩,l,pt,_⟩,_⟩ := anchor.top full.1
  exact ⟨dt,_,_,_,_,plan,view,e,mul,sw,sq,⟨top,k,_,_,a,ap⟩,l,pt,_,_,b,at'⟩

theoremₛ AnchorTop_d.universal (h : AnchorTop_d (pairs Z) κ θ γ F V ξ g q d)
    (ot : M.IsOrdinal θ) (og : M.IsOrdinal γ) :
    ∃ v u A w B, Cell_d F κ u A ∧ Cell_d F ξ w B ∧ EveryEmbedding_d γ u w g q d v := by
  obtain ⟨⟨⟨top,_,_,_,a,ag⟩,_,⟨_,_,c,l⟩,_,_,b,aq⟩,leg,mul,gaps⟩ := h
  obtain ⟨_,_,tower,_⟩ := top.top c
  have low := (tower.upper ot).low
  have xn := low.down tower.2.1.predecessor_mem l
  obtain ⟨_,all⟩ := gaps.every Z og (low.row (low.down xn leg.1) a).1
    (low.row xn b).1 ag aq (low.arrow xn a b leg) mul
  exact ⟨_,_,_,_,_,a,b,all⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
